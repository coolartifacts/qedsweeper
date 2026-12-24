//! Layer L2 on hypotheses from layer L1: interrupts of three VMs on one core (qed8s OP1).
//!
//! Pods A and B and the driver VM D share one core. The scheduler switches between them
//! on a fixed plan. Each VM has a virtual timer, the kernel's mask for the timer interrupt
//! (set after a timer event until the VMM acknowledges it), and list registers holding
//! virtual interrupts for the guest. D also owns a device interrupt.
//!
//! Hypotheses from the kernel layer, each checked against seL4 (commit 6afa59f):
//! * H-timer: on a switch, the running VM's timer is switched off and saved, the next
//!   one's restored (`vcpu_save` -> `disable_virt_timer`, `vcpu_enable` -> `restore_virt_timer`).
//! * H-mask: the timer interrupt mask is saved per VM and restored on a switch
//!   (`vppi_masked`, restored in `restore_virt_timer`).
//! * H-lr: the list registers are saved and restored per VM (`vcpu_save`, `vcpu_restore`).
//! * The timer event goes to the VMM of the running VM (`VPPIEvent`).
//!
//! The design rule under test, "only interrupts of the running VM": a device interrupt
//! is held while D does not run and delivered at D's next turn. Without it, the kernel
//! takes the interrupt at once, in the middle of whoever runs.
//!
//! What a VM sees includes whether the kernel interrupted it during its own turn: a VM
//! can notice this by reading its clock. Timing beyond that is not modelled.

use crate::{Domains, Model};

pub const A: usize = 0;
pub const B: usize = 1;
pub const D: usize = 2;
const NAMES: [&str; 3] = ["A", "B", "D"];

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Vcpu {
    /// Timer set by the guest, with its compare value (0 = off).
    pub timer: u8,
    /// The kernel masked the timer interrupt until the VMM acknowledges.
    pub masked: bool,
    /// A virtual timer interrupt waits in the list registers for the guest.
    pub lr: bool,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct State {
    pub running: usize,
    /// What the hardware holds now.
    pub hw: Vcpu,
    /// Saved copies, one per VM.
    pub saved: [Vcpu; 3],
    /// The VMM of each VM has a timer event to handle.
    pub vmm_event: [bool; 3],
    /// A device interrupt waits for D's turn.
    pub dev_pending: bool,
    /// D's driver has been told about a device interrupt.
    pub dev_note: bool,
    /// The kernel ran during this VM's turn because of an interrupt.
    pub interrupted: [bool; 3],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cmd {
    /// The scheduler switches to this VM.
    Switch(usize),
    /// The guest sets its timer to this value (1 or 2).
    SetTimer(usize, u8),
    /// The guest switches its timer off.
    StopTimer(usize),
    /// The timer in the hardware expires (time passes; the clock is not a domain of a VM).
    Fire,
    /// The VMM acknowledges the timer event and puts a virtual interrupt into the guest.
    Ack(usize),
    /// The guest handles the virtual interrupt.
    Eoi(usize),
    /// The device of D raises its interrupt.
    DeviceIrq,
    /// D's driver handles the device interrupt.
    DriverAck,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Dom {
    Vm(usize),
    Scheduler,
    Clock,
}

pub struct Irq {
    /// H-timer.
    pub timer_switch: bool,
    /// H-mask.
    pub mask_switch: bool,
    /// H-lr.
    pub lr_switch: bool,
    /// Design rule: device interrupts only while D runs.
    pub only_running: bool,
}

impl Irq {
    pub fn all_rules() -> Irq {
        Irq { timer_switch: true, mask_switch: true, lr_switch: true, only_running: true }
    }

    fn switch(&self, s: &mut State, next: usize) {
        let cur = s.running;
        if self.timer_switch {
            s.saved[cur].timer = s.hw.timer;
            s.hw.timer = s.saved[next].timer;
        }
        if self.mask_switch {
            s.saved[cur].masked = s.hw.masked;
            s.hw.masked = s.saved[next].masked;
        }
        if self.lr_switch {
            s.saved[cur].lr = s.hw.lr;
            s.hw.lr = s.saved[next].lr;
        }
        s.running = next;
        if next == D && s.dev_pending {
            s.dev_pending = false;
            s.dev_note = true;
            s.interrupted[D] = true;
        }
    }

    /// What VM `v` can read: the hardware while it runs, otherwise what it gets back next turn.
    fn own(&self, s: &State, v: usize) -> (u8, bool) {
        if s.running == v {
            (s.hw.timer, s.hw.lr)
        } else {
            (s.saved[v].timer, s.saved[v].lr)
        }
    }
}

impl Model for Irq {
    type State = State;
    type Cmd = Cmd;

    fn init(&self) -> Vec<State> {
        vec![State {
            running: A,
            hw: Vcpu::default(),
            saved: [Vcpu::default(); 3],
            vmm_event: [false; 3],
            dev_pending: false,
            dev_note: false,
            interrupted: [false; 3],
        }]
    }

    fn commands(&self) -> Vec<Cmd> {
        let mut out = vec![Cmd::Fire, Cmd::DeviceIrq, Cmd::DriverAck];
        for v in [A, B, D] {
            out.extend([Cmd::Switch(v), Cmd::SetTimer(v, 1), Cmd::SetTimer(v, 2), Cmd::StopTimer(v), Cmd::Ack(v), Cmd::Eoi(v)]);
        }
        out
    }

    fn step(&self, s: &State, c: &Cmd) -> Option<State> {
        let mut t = s.clone();
        match *c {
            Cmd::Switch(v) => {
                if s.running == v {
                    return None;
                }
                self.switch(&mut t, v);
            }
            Cmd::SetTimer(v, x) => {
                // Setting the value the timer already has leaves the state as it is.
                if s.running != v {
                    return None;
                }
                t.hw.timer = x;
            }
            Cmd::StopTimer(v) => {
                if s.running != v || s.hw.timer == 0 {
                    return None;
                }
                t.hw.timer = 0;
            }
            Cmd::Fire => {
                // VPPIEvent: mask the interrupt, give the event to the running VM's VMM.
                if s.hw.timer == 0 || s.hw.masked {
                    return None;
                }
                t.hw.masked = true;
                t.vmm_event[s.running] = true;
                t.interrupted[s.running] = true;
            }
            Cmd::Ack(v) => {
                if s.running != v || !s.vmm_event[v] {
                    return None;
                }
                t.vmm_event[v] = false;
                t.hw.masked = false;
                t.hw.lr = true;
            }
            Cmd::Eoi(v) => {
                if s.running != v || !s.hw.lr {
                    return None;
                }
                t.hw.lr = false;
            }
            Cmd::DeviceIrq => {
                if s.dev_pending || s.dev_note {
                    return None;
                }
                if self.only_running && s.running != D {
                    t.dev_pending = true;
                } else {
                    t.dev_note = true;
                    t.interrupted[s.running] = true;
                }
            }
            Cmd::DriverAck => {
                if s.running != D || !s.dev_note {
                    return None;
                }
                t.dev_note = false;
            }
        }
        Some(t)
    }
}

impl Domains for Irq {
    type Dom = Dom;
    /// (runs now, own timer, own virtual interrupt, own VMM event, interrupted, device note for D).
    type View = (bool, u8, bool, bool, bool, bool);

    fn domains(&self) -> Vec<Dom> {
        vec![Dom::Vm(A), Dom::Vm(B), Dom::Vm(D), Dom::Scheduler, Dom::Clock]
    }

    fn actor(&self, c: &Cmd) -> Dom {
        match *c {
            Cmd::Switch(_) => Dom::Scheduler,
            Cmd::Fire => Dom::Clock,
            Cmd::SetTimer(v, _) | Cmd::StopTimer(v) | Cmd::Ack(v) | Cmd::Eoi(v) => Dom::Vm(v),
            Cmd::DeviceIrq | Cmd::DriverAck => Dom::Vm(D),
        }
    }

    fn view(&self, s: &State, d: Dom) -> Self::View {
        match d {
            Dom::Vm(v) => {
                let (timer, lr) = self.own(s, v);
                (s.running == v, timer, lr, s.vmm_event[v], s.interrupted[v], v == D && s.dev_note)
            }
            Dom::Scheduler => (s.running == A, s.running as u8, false, false, false, false),
            Dom::Clock => (false, 0, false, false, false, false),
        }
    }

    /// The scheduler and the clock reach everyone; the VMs, D included, must not reach each other.
    fn may_flow(&self, from: Dom, to: Dom) -> bool {
        from == to || from == Dom::Scheduler || from == Dom::Clock
    }
}

impl std::fmt::Display for Cmd {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match *self {
            Cmd::Switch(v) => write!(f, "Switch({})", NAMES[v]),
            Cmd::SetTimer(v, x) => write!(f, "SetTimer({},{x})", NAMES[v]),
            Cmd::StopTimer(v) => write!(f, "StopTimer({})", NAMES[v]),
            Cmd::Fire => write!(f, "Fire"),
            Cmd::Ack(v) => write!(f, "Ack({})", NAMES[v]),
            Cmd::Eoi(v) => write!(f, "Eoi({})", NAMES[v]),
            Cmd::DeviceIrq => write!(f, "DeviceIrq"),
            Cmd::DriverAck => write!(f, "DriverAck"),
        }
    }
}
