//! Dynamic VMs on seL4, at the level of seL4's abstract specification: which conditions must
//! replace the assumptions of seL4's confidentiality theorem that qed8s breaks (a policy fixed
//! from boot, and transitive policy rules with a shared node VM). See `docs/plans/dynamic-vms.md`.
//!
//! Domains: two owners X and Y, the node VM N, and the control plane C (the VM manager acting
//! on signed requests). There are two pod slots; C creates a pod of either owner in either
//! slot and destroys it, so one slot hosts different owners over time.
//!
//! Memory is a set of physical frames. A frame is free or allocated to a slot (seL4: retyped
//! from the untyped memory the VM manager holds for it), and holds a content: 0 (zeroed), 1 or
//! 2 (values an owner wrote, which stand for any value: isabelle/models/DynVm.thy) or 3
//! (garbage N wrote through the crypto component). A pod has a
//! base frame, a virtio page shared with N, and may ask for one more frame (grow) and give it
//! back (shrink). What each domain observes comes from its mappings: a pod sees the frames it
//! maps and whether its last growth request failed; N sees the frames it maps, but of a virtio
//! page only whether a message is there when the crypto component is on, and nothing when it
//! also pads (fixed-size messages on a fixed schedule, dummies when the pod is idle); C sees
//! which owner runs in which slot.
//!
//! Policy, transitive: each domain may influence itself, C may influence everyone, and N may
//! influence the pods (that only hurts their availability). No owner may influence the other
//! owner by any chain, and none may influence N either: N is untrusted and shared, so it may
//! work with the other owner and counts as the other side. Even whether a pod sends a message
//! is information that N could pass on.
//!
//! Hypotheses come from seL4's functional correctness: a domain changes only frames it maps,
//! retype gives fresh objects, revoke removes the mappings derived from a capability. Each
//! condition the VM manager or the kernel must meet is a switch; turning it off must give an
//! attack. Interrupts are in the interrupt model (`irq.rs`), not here.
//!
//! With `n_per_group`, each owner forms a security group with a node VM of its own (N for X's
//! group, NY for Y's): the pod's virtio page goes to the N of its owner's group, and each N may
//! influence and be influenced by its own group only. Then nothing a pod sends reaches the other
//! group through a node VM, and padding is not needed.

use crate::{Domains, Model};

/// Exchanges the values 1 and 2 and keeps the others (the second run of the secrecy checks).
pub fn swap12(x: u8) -> u8 {
    match x {
        1 => 2,
        2 => 1,
        x => x,
    }
}

pub const NSLOT: usize = 2;
pub const NFRAME: usize = 6;
/// Frames per slot with a region per slot; with one shared pool, all but the last frame.
const REGION: usize = 3;
const SHARED: usize = 5;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Area {
    Base,
    Grow,
    Virtio,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct St {
    /// 0 free, 1 + s allocated to slot s.
    pub frame_slot: [u8; NFRAME],
    pub content: [u8; NFRAME],
    /// The owner (0 = X, 1 = Y) of the pod in each slot.
    pub owner: [Option<u8>; NSLOT],
    /// Frames allocated to the pod in each slot.
    pub base: [Option<u8>; NSLOT],
    pub virtio: [Option<u8>; NSLOT],
    pub grow: [Option<u8>; NSLOT],
    /// The pod's mapping of its growth frame (differs from `grow` only without revoke).
    pub map_grow: [Option<u8>; NSLOT],
    /// N's mapping for each slot (with `n_per_group`: the N of X's group).
    pub n_map: [Option<u8>; NSLOT],
    /// With `n_per_group`: the mappings of the N of Y's group; otherwise always None.
    pub n_map_y: [Option<u8>; NSLOT],
    pub grow_fail: [bool; NSLOT],
}

#[derive(Clone, Copy, Debug)]
pub enum Cmd {
    /// C creates a pod of owner o in slot s.
    Create(u8, u8),
    /// C destroys the pod in slot s.
    Destroy(u8),
    /// Owner o asks for one more frame, or gives it back.
    Grow(u8),
    Shrink(u8),
    /// Owner o writes a value (1 or 2) to one of its frames.
    Write(u8, Area, u8),
    /// The N of group g (always 0 with one shared N) writes a value to the frame it maps for
    /// slot s.
    NWrite(u8, u8, u8),
    /// A pod takes a frame from untyped memory itself, through a capability it should not
    /// hold (only in the variant that breaks rule 8 (b) of qed8s `SPEC.md` 8.3).
    Grab(u8),
    /// The N of group g forwards a message: copies what is in its frame for slot a into its
    /// frame for slot b. With one shared N this is the relay from one owner to the other.
    NCopy(u8, u8, u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Dom {
    X,
    Y,
    /// The shared node VM, or with `n_per_group` the node VM of X's group.
    N,
    /// With `n_per_group`: the node VM of Y's group.
    NY,
    C,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum View {
    /// A pod: base content, growth frame content, virtio content, growth refused; or not running.
    Pod(Option<(u8, Option<u8>, u8, bool)>),
    /// N: which owner runs in each slot (it serves their virtio queues) and what it sees in the
    /// frame it maps for each slot.
    /// A frame is (true, 0) when N sees only that a message is there, else (false, content).
    Node([Option<u8>; NSLOT], [Option<(bool, u8)>; NSLOT]),
    Ctl([Option<u8>; NSLOT]),
}

/// The conditions, each a switch.
#[derive(Clone, Copy, Debug)]
pub struct DynVm {
    /// Retype gives zeroed frames (seL4 zeroes memory on retype).
    pub zero_on_retype: bool,
    /// Each slot's memory comes from its own untyped region; otherwise from one shared pool.
    pub region_per_slot: bool,
    /// Shrink removes the pod's mapping of the frame it gives back.
    pub revoke_on_shrink: bool,
    /// Destroy removes N's mapping of the pod's virtio page.
    pub revoke_n_on_destroy: bool,
    /// N is given only the virtio page; otherwise the VM manager gives it the pod's base frame.
    pub n_gets_virtio_only: bool,
    /// Pod I/O goes through the crypto component: N sees only that a message is there.
    pub crypto: bool,
    /// The crypto component pads: a fixed-size message on a fixed schedule, a dummy when the
    /// pod has nothing to send. N then sees the same whatever the pod does.
    pub pad: bool,
    /// Pods hold only the capabilities of their interface (qed8s `SPEC.md` 8.3, rule 8 (b));
    /// otherwise a pod holds a capability to the untyped memory of the whole node.
    pub interface_caps_only: bool,
    /// A node VM per security group (here: per owner) instead of one shared N.
    pub n_per_group: bool,
}

impl DynVm {
    pub fn correct() -> Self {
        DynVm {
            zero_on_retype: true,
            region_per_slot: true,
            revoke_on_shrink: true,
            revoke_n_on_destroy: true,
            n_gets_virtio_only: true,
            crypto: true,
            pad: true,
            interface_caps_only: true,
            n_per_group: false,
        }
    }

    /// One node VM per group, without padding.
    pub fn per_group() -> Self {
        DynVm { n_per_group: true, pad: false, ..Self::correct() }
    }

    fn groups(&self) -> u8 {
        if self.n_per_group {
            2
        } else {
            1
        }
    }

    fn nmap<'a>(st: &'a St, g: u8) -> &'a [Option<u8>; NSLOT] {
        if g == 0 {
            &st.n_map
        } else {
            &st.n_map_y
        }
    }

    fn nmap_mut<'a>(st: &'a mut St, g: u8) -> &'a mut [Option<u8>; NSLOT] {
        if g == 0 {
            &mut st.n_map
        } else {
            &mut st.n_map_y
        }
    }

    /// Memory structure (P2): a pod maps only frames allocated to its slot, from the slot's
    /// own region if there is one; no frame is mapped for two slots; and N maps only the virtio
    /// page of a running pod.
    pub fn structure(&self, s: &St) -> bool {
        let mut used = [false; NFRAME];
        for k in 0..NSLOT {
            let own = |f: Option<u8>| f.map_or(true, |f| s.frame_slot[f as usize] == k as u8 + 1);
            if !(own(s.base[k]) && own(s.virtio[k]) && own(s.map_grow[k])) {
                return false;
            }
            let pool = self.pool(k);
            let inside = |f: Option<u8>| f.map_or(true, |f| pool.contains(&(f as usize)));
            if self.region_per_slot && !(inside(s.base[k]) && inside(s.virtio[k]) && inside(s.map_grow[k])) {
                return false;
            }
            for g in 0..self.groups() {
                let m = Self::nmap(s, g)[k];
                let right_group = !self.n_per_group || s.owner[k] == Some(g);
                if m.is_some() && (s.owner[k].is_none() || !right_group || m != s.virtio[k]) {
                    return false;
                }
            }
            for f in [s.base[k], s.virtio[k], s.map_grow[k]].into_iter().flatten() {
                if used[f as usize] {
                    return false;
                }
                used[f as usize] = true;
            }
        }
        true
    }

    /// For the secrecy check: the second run gives Y's writes the other value.
    pub fn vary_y(c: &Cmd) -> Cmd {
        match *c {
            Cmd::Write(1, a, v) => Cmd::Write(1, a, swap12(v)),
            c => c,
        }
    }

    fn pool(&self, s: usize) -> std::ops::Range<usize> {
        if self.region_per_slot {
            s * REGION..(s + 1) * REGION
        } else {
            0..SHARED
        }
    }

    fn free(&self, st: &St, s: usize) -> usize {
        self.pool(s).filter(|&f| st.frame_slot[f] == 0).count()
    }

    /// Retype: the lowest free frame of the slot's pool.
    fn alloc(&self, st: &mut St, s: usize) -> Option<u8> {
        let f = self.pool(s).find(|&f| st.frame_slot[f] == 0)?;
        st.frame_slot[f] = s as u8 + 1;
        if self.zero_on_retype {
            st.content[f] = 0;
        }
        Some(f as u8)
    }

    /// What lands in frame f when N writes x there. Through the crypto component, a message
    /// N writes or forwards into a virtio page cannot be opened by the pod: garbage (3), but its
    /// presence is seen. With padding a message is always there, so what N forwards is always a
    /// message. Into any other frame it is a plain write.
    fn n_value(&self, st: &St, f: u8, x: u8) -> u8 {
        if self.crypto && st.virtio.contains(&Some(f)) && (x != 0 || self.pad) {
            3
        } else {
            x
        }
    }

    fn slot_of(st: &St, o: u8) -> Option<usize> {
        (0..NSLOT).find(|&k| st.owner[k] == Some(o))
    }
}

impl Model for DynVm {
    type State = St;
    type Cmd = Cmd;

    fn init(&self) -> Vec<St> {
        vec![St {
            frame_slot: [0; NFRAME],
            content: [0; NFRAME],
            owner: [None; NSLOT],
            base: [None; NSLOT],
            virtio: [None; NSLOT],
            grow: [None; NSLOT],
            map_grow: [None; NSLOT],
            n_map: [None; NSLOT],
            n_map_y: [None; NSLOT],
            grow_fail: [false; NSLOT],
        }]
    }

    fn commands(&self) -> Vec<Cmd> {
        let mut v = Vec::new();
        for s in 0..NSLOT as u8 {
            for o in 0..2 {
                v.push(Cmd::Create(s, o));
            }
            v.push(Cmd::Destroy(s));
            // Any value but 3: 0, 1 and 2 stand for all (isabelle/models/DynVm.thy, sep_any_sound).
            for g in 0..self.groups() {
                for x in 0..=2 {
                    v.push(Cmd::NWrite(g, s, x));
                }
                v.push(Cmd::NCopy(g, s, 1 - s));
            }
        }
        for o in 0..2 {
            v.push(Cmd::Grow(o));
            v.push(Cmd::Shrink(o));
            if !self.interface_caps_only {
                v.push(Cmd::Grab(o));
            }
            for a in [Area::Base, Area::Grow, Area::Virtio] {
                for x in 0..=2 {
                    v.push(Cmd::Write(o, a, x));
                }
            }
        }
        v
    }

    fn step(&self, s0: &St, c: &Cmd) -> Option<St> {
        let mut s = s0.clone();
        match *c {
            Cmd::Create(k, o) => {
                let k = k as usize;
                if s.owner[k].is_some() || Self::slot_of(&s, o).is_some() || self.free(&s, k) < 2 {
                    return None;
                }
                let b = self.alloc(&mut s, k)?;
                let v = self.alloc(&mut s, k)?;
                s.owner[k] = Some(o);
                s.base[k] = Some(b);
                s.virtio[k] = Some(v);
                s.grow[k] = None;
                s.map_grow[k] = None;
                s.grow_fail[k] = false;
                let g = if self.n_per_group { o } else { 0 };
                Self::nmap_mut(&mut s, g)[k] = Some(if self.n_gets_virtio_only { v } else { b });
            }
            Cmd::Destroy(k) => {
                let k = k as usize;
                s.owner[k]?;
                for f in [s.base[k], s.virtio[k], s.grow[k]].into_iter().flatten() {
                    s.frame_slot[f as usize] = 0;
                }
                s.owner[k] = None;
                s.base[k] = None;
                s.virtio[k] = None;
                s.grow[k] = None;
                s.map_grow[k] = None;
                s.grow_fail[k] = false;
                if self.revoke_n_on_destroy {
                    s.n_map[k] = None;
                    s.n_map_y[k] = None;
                }
            }
            Cmd::Grow(o) => {
                let k = Self::slot_of(&s, o)?;
                if s.grow[k].is_some() {
                    return None;
                }
                match self.alloc(&mut s, k) {
                    Some(f) => {
                        s.grow[k] = Some(f);
                        s.map_grow[k] = Some(f);
                        s.grow_fail[k] = false;
                    }
                    None => s.grow_fail[k] = true,
                }
            }
            Cmd::Grab(o) => {
                if self.interface_caps_only {
                    return None;
                }
                let k = Self::slot_of(&s, o)?;
                if s.grow[k].is_some() {
                    return None;
                }
                // The untyped capability covers all memory: the lowest free frame anywhere.
                let f = (0..NFRAME).find(|&f| s.frame_slot[f] == 0)?;
                s.frame_slot[f] = k as u8 + 1;
                if self.zero_on_retype {
                    s.content[f] = 0;
                }
                s.grow[k] = Some(f as u8);
                s.map_grow[k] = Some(f as u8);
                s.grow_fail[k] = false;
            }
            Cmd::Shrink(o) => {
                let k = Self::slot_of(&s, o)?;
                let f = s.grow[k]?;
                s.frame_slot[f as usize] = 0;
                s.grow[k] = None;
                if self.revoke_on_shrink {
                    s.map_grow[k] = None;
                }
            }
            Cmd::Write(o, a, x) => {
                let k = Self::slot_of(&s, o)?;
                let f = match a {
                    Area::Base => s.base[k],
                    Area::Grow => s.map_grow[k],
                    Area::Virtio => s.virtio[k],
                }?;
                s.content[f as usize] = x;
            }
            Cmd::NWrite(g, k, x) => {
                let f = Self::nmap(&s, g)[k as usize]?;
                s.content[f as usize] = self.n_value(&s, f, x);
            }
            Cmd::NCopy(g, a, b) => {
                let from = Self::nmap(&s, g)[a as usize]?;
                let to = Self::nmap(&s, g)[b as usize]?;
                let x = s.content[from as usize];
                s.content[to as usize] = self.n_value(&s, to, x);
            }
        }
        Some(s)
    }
}

impl Domains for DynVm {
    type Dom = Dom;
    type View = View;

    fn domains(&self) -> Vec<Dom> {
        if self.n_per_group {
            vec![Dom::X, Dom::Y, Dom::N, Dom::NY, Dom::C]
        } else {
            vec![Dom::X, Dom::Y, Dom::N, Dom::C]
        }
    }

    fn actor(&self, c: &Cmd) -> Dom {
        match *c {
            Cmd::Create(..) | Cmd::Destroy(_) => Dom::C,
            Cmd::Grow(o) | Cmd::Shrink(o) | Cmd::Grab(o) | Cmd::Write(o, ..) => {
                if o == 0 {
                    Dom::X
                } else {
                    Dom::Y
                }
            }
            Cmd::NWrite(g, ..) | Cmd::NCopy(g, ..) => {
                if g == 0 {
                    Dom::N
                } else {
                    Dom::NY
                }
            }
        }
    }

    fn view(&self, s: &St, d: Dom) -> View {
        let content = |f: Option<u8>| f.map(|f| s.content[f as usize]);
        match d {
            Dom::X | Dom::Y => {
                let o = if d == Dom::X { 0 } else { 1 };
                View::Pod(Self::slot_of(s, o).map(|k| {
                    (content(s.base[k]).unwrap(), content(s.map_grow[k]), content(s.virtio[k]).unwrap(), s.grow_fail[k])
                }))
            }
            Dom::N | Dom::NY => {
                let nm = Self::nmap(s, if d == Dom::N { 0 } else { 1 });
                let mut v = [None; NSLOT];
                for k in 0..NSLOT {
                    v[k] = nm[k].map(|f| {
                        let x = s.content[f as usize];
                        let is_virtio = s.virtio.contains(&Some(f));
                        // Through the crypto component N sees only that a message is there;
                        // with padding there always is one.
                        if self.crypto && is_virtio && (self.pad || (x != 0 && x != 3)) {
                            (true, 0)
                        } else {
                            (false, x)
                        }
                    });
                }
                View::Node(s.owner, v)
            }
            Dom::C => View::Ctl(s.owner),
        }
    }

    fn may_flow(&self, from: Dom, to: Dom) -> bool {
        if self.n_per_group {
            // Two groups, {X, N} and {Y, NY}: free flow inside a group, C reaches everyone.
            let grp = |d: Dom| match d {
                Dom::X | Dom::N => 0,
                Dom::Y | Dom::NY => 1,
                Dom::C => 2,
            };
            from == Dom::C || grp(from) == grp(to)
        } else {
            from == to || from == Dom::C || (from == Dom::N && matches!(to, Dom::X | Dom::Y))
        }
    }
}
