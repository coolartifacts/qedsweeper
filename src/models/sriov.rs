//! Pod I/O through SR-IOV virtual functions (qed8s `SPEC.md` D11, P4, P8, X11, X12). Each pod
//! gets its own virtual function of a shared disk device, so the node VM is not on the I/O path.
//! Which conditions keep the owners apart, and keep the node VM out?
//!
//! Domains: two owners X and Y, the node VM N, and the control plane C (VM manager, node agent and
//! crypto component). Two pod slots host pods of either owner over time. The device has two
//! virtual functions and two namespaces; namespace o is owner o's volume and outlives its pods.
//!
//! The VM manager assigns a free function to a new pod and takes it back when the pod is destroyed.
//! N runs the driver of the physical function, so it computes the configuration commands: bind a
//! namespace to a function (the crypto component then loads that volume's key into it), map a
//! function's DMA to a frame, or attach a namespace to the physical function itself. A checker
//! (P8) accepts a command only if it matches the binding table. A pod writes its memory frame,
//! stores it to its namespace through its function, or loads from there into the frame. The device
//! encrypts with the function's key (X12): data stored under another key reads back as garbage
//! (3). Each function has internal state (the last data it moved), and the device a counter of
//! operations.
//!
//! Views: a pod sees its frame and its function's internal state (and the counter, if the device
//! shows it to functions, against X11); N sees the configuration, what it read through the
//! physical function (and the counter, if the physical function shows statistics); C sees which
//! owner runs in which slot. Policy, transitive: C may influence everyone and N the pods; no owner
//! may influence the other owner or N. Not modelled: timing and shared bandwidth (accepted leaks),
//! the medium outside the device (stolen disks), interrupts (see `irq.rs`).

use crate::{Domains, Model};

pub const NSLOT: usize = 2;
pub const NVF: usize = 2;
pub const NNS: usize = 2;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct St {
    pub owner: [Option<u8>; NSLOT],
    /// The memory frame of the pod in each slot (its DMA buffer).
    pub frame: [u8; NSLOT],
    pub vf_slot: [Option<u8>; NVF],
    pub vf_ns: [Option<u8>; NVF],
    pub vf_dma: [Option<u8>; NVF],
    /// The key loaded into each function: the owner whose volume key it is.
    pub vf_key: [Option<u8>; NVF],
    /// Internal state of each function: the last data it moved.
    pub vf_buf: [u8; NVF],
    /// Each namespace: the value stored and the key it was stored under (None: plain).
    pub ns: [(u8, Option<u8>); NNS],
    /// Operations of the device, modulo 2.
    pub counter: u8,
    /// The namespace attached to the physical function, and what N last read through it.
    pub pf_ns: Option<u8>,
    pub n_read: u8,
}

#[derive(Clone, Copy, Debug)]
pub enum Cmd {
    /// C creates a pod of owner o in slot k, and destroys it.
    Create(u8, u8),
    Destroy(u8),
    /// N proposes: bind namespace n to function v; map v's DMA to frame f; attach namespace n
    /// to the physical function; read through the physical function.
    Bind(u8, u8),
    Dma(u8, u8),
    PfAttach(u8),
    PfRead,
    /// Owner o writes a value (1 or 2) to its frame, stores the frame to its namespace, or
    /// loads from its namespace into the frame.
    Write(u8, u8),
    Store(u8),
    Load(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Dom {
    X,
    Y,
    N,
    C,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum View {
    /// Frame, function state, counter (if shown to functions); or not running.
    Pod(Option<(u8, Option<u8>, Option<u8>)>),
    /// Function assignments, bindings, DMA mappings, what N read, counter (if shown to N).
    Node([Option<u8>; NVF], [Option<u8>; NVF], [Option<u8>; NVF], Option<u8>, u8, Option<u8>),
    Ctl([Option<u8>; NSLOT]),
}

/// The conditions, each a switch.
#[derive(Clone, Copy, Debug)]
pub struct Sriov {
    /// P8a: a namespace is bound only to a function of a pod whose owner may use it.
    pub check_bind: bool,
    /// P4a: a function's DMA is mapped only to the frame of the pod it is assigned to.
    pub check_dma: bool,
    /// P8c: no pod's namespace is attached to the physical function.
    pub check_pf: bool,
    /// P8e: destroy removes the function's binding, key and DMA mapping.
    pub unbind_on_destroy: bool,
    /// P4c, P8e, X11: a function is reset before it is assigned to a new pod.
    pub reset_on_assign: bool,
    /// X12: the device encrypts with the function's key.
    pub inline_crypto: bool,
    /// The crypto component takes the key from the binding table (the volume of the pod's
    /// owner), not from the binding N proposed. Then a wrong binding yields only garbage.
    pub key_from_table: bool,
    /// Against X11: the device shows its operation counter to every function.
    pub counter_to_functions: bool,
    /// The physical function shows statistics (the counter) to N.
    pub counter_to_pf: bool,
}

impl Sriov {
    pub fn correct() -> Self {
        Sriov {
            check_bind: true,
            check_dma: true,
            check_pf: true,
            unbind_on_destroy: true,
            reset_on_assign: true,
            inline_crypto: true,
            key_from_table: true,
            counter_to_functions: false,
            counter_to_pf: false,
        }
    }

    /// P8 and P4 as an invariant: every function's binding, key and DMA mapping belong to the
    /// pod it is assigned to, and an unassigned function has none; the physical function has no
    /// namespace.
    pub fn structure(s: &St) -> bool {
        (0..NVF).all(|v| match s.vf_slot[v] {
            Some(k) => {
                let o = s.owner[k as usize];
                s.vf_ns[v].map_or(true, |n| Some(n) == o)
                    && s.vf_key[v].map_or(true, |key| Some(key) == o)
                    && s.vf_dma[v].map_or(true, |f| f == k)
            }
            None => s.vf_ns[v].is_none() && s.vf_key[v].is_none() && s.vf_dma[v].is_none(),
        }) && s.pf_ns.is_none()
    }

    /// For the secrecy check: the second run gives X's writes the other value.
    pub fn vary_x(c: &Cmd) -> Cmd {
        match *c {
            Cmd::Write(0, x) => Cmd::Write(0, crate::models::dynvm::swap12(x)),
            c => c,
        }
    }

    fn slot_of(s: &St, o: u8) -> Option<usize> {
        (0..NSLOT).find(|&k| s.owner[k] == Some(o))
    }

    fn vf_of(s: &St, k: usize) -> Option<usize> {
        (0..NVF).find(|&v| s.vf_slot[v] == Some(k as u8))
    }

    /// The function of owner o's pod, with its namespace and DMA frame, if all are set.
    fn io(s: &St, o: u8) -> Option<(usize, usize, usize)> {
        let k = Self::slot_of(s, o)?;
        let v = Self::vf_of(s, k)?;
        Some((v, s.vf_ns[v]? as usize, s.vf_dma[v]? as usize))
    }
}

impl Model for Sriov {
    type State = St;
    type Cmd = Cmd;

    fn init(&self) -> Vec<St> {
        vec![St {
            owner: [None; NSLOT],
            frame: [0; NSLOT],
            vf_slot: [None; NVF],
            vf_ns: [None; NVF],
            vf_dma: [None; NVF],
            vf_key: [None; NVF],
            vf_buf: [0; NVF],
            ns: [(0, None); NNS],
            counter: 0,
            pf_ns: None,
            n_read: 0,
        }]
    }

    fn commands(&self) -> Vec<Cmd> {
        let mut v = vec![Cmd::PfRead];
        for k in 0..NSLOT as u8 {
            for o in 0..2 {
                v.push(Cmd::Create(k, o));
            }
            v.push(Cmd::Destroy(k));
        }
        for f in 0..NVF as u8 {
            for n in 0..NNS as u8 {
                v.push(Cmd::Bind(f, n));
            }
            for fr in 0..NSLOT as u8 {
                v.push(Cmd::Dma(f, fr));
            }
        }
        for n in 0..NNS as u8 {
            v.push(Cmd::PfAttach(n));
        }
        for o in 0..2 {
            // Any value but 3: 0, 1 and 2 stand for all (isabelle/models/SrIov.thy, sep_any_sound).
            for x in 0..=2 {
                v.push(Cmd::Write(o, x));
            }
            v.push(Cmd::Store(o));
            v.push(Cmd::Load(o));
        }
        v
    }

    fn step(&self, s0: &St, c: &Cmd) -> Option<St> {
        let mut s = s0.clone();
        match *c {
            Cmd::Create(k, o) => {
                let k = k as usize;
                if s.owner[k].is_some() || Self::slot_of(&s, o).is_some() {
                    return None;
                }
                let v = (0..NVF).find(|&v| s.vf_slot[v].is_none())?;
                s.owner[k] = Some(o);
                s.frame[k] = 0;
                s.vf_slot[v] = Some(k as u8);
                if self.reset_on_assign {
                    s.vf_buf[v] = 0;
                }
            }
            Cmd::Destroy(k) => {
                let k = k as usize;
                s.owner[k]?;
                s.owner[k] = None;
                if let Some(v) = Self::vf_of(&s, k) {
                    s.vf_slot[v] = None;
                    if self.unbind_on_destroy {
                        s.vf_ns[v] = None;
                        s.vf_key[v] = None;
                        s.vf_dma[v] = None;
                    }
                }
            }
            Cmd::Bind(v, n) => {
                let k = s.vf_slot[v as usize]?;
                if self.check_bind && s.owner[k as usize] != Some(n) {
                    return None;
                }
                s.vf_ns[v as usize] = Some(n);
                // The crypto component loads a volume key: the one the table allows the pod's
                // owner, or (in the weaker variant) the one of the namespace N bound.
                s.vf_key[v as usize] = Some(if self.key_from_table { s.owner[k as usize]? } else { n });
            }
            Cmd::Dma(v, f) => {
                let k = s.vf_slot[v as usize]?;
                if self.check_dma && f != k {
                    return None;
                }
                s.vf_dma[v as usize] = Some(f);
            }
            Cmd::PfAttach(n) => {
                if self.check_pf {
                    return None;
                }
                s.pf_ns = Some(n);
            }
            Cmd::PfRead => {
                let n = s.pf_ns? as usize;
                // Through the physical function, encrypted data is only seen to be there.
                let (x, key) = s.ns[n];
                s.n_read = if key.is_some() { 3 } else { x };
            }
            Cmd::Write(o, x) => {
                let k = Self::slot_of(&s, o)?;
                s.frame[k] = x;
            }
            Cmd::Store(o) => {
                let (v, n, f) = Self::io(&s, o)?;
                let x = s.frame[f];
                s.ns[n] = (x, if self.inline_crypto { s.vf_key[v] } else { None });
                s.vf_buf[v] = x;
                s.counter ^= 1;
            }
            Cmd::Load(o) => {
                let (v, n, f) = Self::io(&s, o)?;
                let (x, key) = s.ns[n];
                let x = if key.is_none() || key == s.vf_key[v] { x } else { 3 };
                s.frame[f] = x;
                s.vf_buf[v] = x;
                s.counter ^= 1;
            }
        }
        Some(s)
    }
}

impl Domains for Sriov {
    type Dom = Dom;
    type View = View;

    fn domains(&self) -> Vec<Dom> {
        vec![Dom::X, Dom::Y, Dom::N, Dom::C]
    }

    fn actor(&self, c: &Cmd) -> Dom {
        match *c {
            Cmd::Create(..) | Cmd::Destroy(_) => Dom::C,
            Cmd::Bind(..) | Cmd::Dma(..) | Cmd::PfAttach(_) | Cmd::PfRead => Dom::N,
            Cmd::Write(o, _) | Cmd::Store(o) | Cmd::Load(o) => {
                if o == 0 {
                    Dom::X
                } else {
                    Dom::Y
                }
            }
        }
    }

    fn view(&self, s: &St, d: Dom) -> View {
        match d {
            Dom::X | Dom::Y => {
                let o = if d == Dom::X { 0 } else { 1 };
                View::Pod(Self::slot_of(s, o).map(|k| {
                    let buf = Self::vf_of(s, k).map(|v| s.vf_buf[v]);
                    (s.frame[k], buf, self.counter_to_functions.then_some(s.counter))
                }))
            }
            Dom::N => View::Node(
                s.vf_slot,
                s.vf_ns,
                s.vf_dma,
                s.pf_ns,
                s.n_read,
                self.counter_to_pf.then_some(s.counter),
            ),
            Dom::C => View::Ctl(s.owner),
        }
    }

    fn may_flow(&self, from: Dom, to: Dom) -> bool {
        from == to || from == Dom::C || (from == Dom::N && matches!(to, Dom::X | Dom::Y))
    }
}
