//! Layer L2 on a hypothesis from layer L1: virtual timer interrupts of two VMs on one core.
//!
//! Hypothesis H-timer (from the kernel layer): when the kernel switches away from a VM,
//! it switches that VM's timer off and loads the timer of the next VM. As in seL4, a
//! timer interrupt is delivered to the VMM of the VM that is running.

use crate::{Domains, Model};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Vm {
    A,
    B,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Dom {
    A,
    B,
    Scheduler,
}

fn dom(v: Vm) -> Dom {
    match v {
        Vm::A => Dom::A,
        Vm::B => Dom::B,
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct State {
    pub running: Vm,
    /// The VM has set its timer.
    pub armed: [bool; 2],
    /// Whose timer is loaded in the hardware.
    pub loaded: Vm,
    /// The VMM of each VM has received a timer interrupt and not yet acknowledged it.
    pub fault: [bool; 2],
}

// ---- The code under test: the kernel's handling. ----

pub fn arm(s: &mut State, v: Vm) -> bool {
    if s.running != v {
        return false;
    }
    s.armed[v as usize] = true;
    s.loaded = v;
    true
}

pub fn switch(s: &mut State, timer_off_on_switch: bool) {
    s.running = match s.running {
        Vm::A => Vm::B,
        Vm::B => Vm::A,
    };
    if timer_off_on_switch {
        s.loaded = s.running;
    }
}

/// The hardware timer of `v` fires; the kernel delivers it to the running VM's VMM.
pub fn fire(s: &mut State, v: Vm) -> bool {
    if s.loaded != v || !s.armed[v as usize] {
        return false;
    }
    s.armed[v as usize] = false;
    s.fault[s.running as usize] = true;
    true
}

pub fn ack(s: &mut State, v: Vm) -> bool {
    std::mem::replace(&mut s.fault[v as usize], false)
}

// ---- The model. ----

pub struct VTimer {
    /// Hypothesis H-timer, from the kernel layer.
    pub timer_off_on_switch: bool,
}

#[derive(Clone, Debug)]
pub enum Cmd {
    Arm(Vm),
    Fire(Vm),
    Ack(Vm),
    Switch,
}

impl Model for VTimer {
    type State = State;
    type Cmd = Cmd;
    fn init(&self) -> Vec<State> {
        vec![State { running: Vm::A, armed: [false; 2], loaded: Vm::A, fault: [false; 2] }]
    }
    fn commands(&self) -> Vec<Cmd> {
        let mut out = vec![Cmd::Switch];
        for v in [Vm::A, Vm::B] {
            out.extend([Cmd::Arm(v), Cmd::Fire(v), Cmd::Ack(v)]);
        }
        out
    }
    fn step(&self, s: &State, c: &Cmd) -> Option<State> {
        let mut t = s.clone();
        let ok = match *c {
            Cmd::Arm(v) => arm(&mut t, v),
            Cmd::Fire(v) => fire(&mut t, v),
            Cmd::Ack(v) => ack(&mut t, v),
            Cmd::Switch => {
                switch(&mut t, self.timer_off_on_switch);
                true
            }
        };
        ok.then_some(t)
    }
}

impl Domains for VTimer {
    type Dom = Dom;
    /// (is it running, has it set its timer, has its VMM an interrupt). The scheduler sees only who runs.
    type View = (bool, bool, bool);
    fn domains(&self) -> Vec<Dom> {
        vec![Dom::A, Dom::B, Dom::Scheduler]
    }
    fn actor(&self, c: &Cmd) -> Dom {
        match *c {
            Cmd::Arm(v) | Cmd::Fire(v) | Cmd::Ack(v) => dom(v),
            Cmd::Switch => Dom::Scheduler,
        }
    }
    fn view(&self, s: &State, d: Dom) -> Self::View {
        match d {
            Dom::A => (s.running == Vm::A, s.armed[0], s.fault[0]),
            Dom::B => (s.running == Vm::B, s.armed[1], s.fault[1]),
            Dom::Scheduler => (s.running == Vm::A, false, false),
        }
    }
    /// The scheduler may influence everyone (who runs when); the VMs may not influence each other.
    fn may_flow(&self, from: Dom, to: Dom) -> bool {
        from == to || from == Dom::Scheduler
    }
}
