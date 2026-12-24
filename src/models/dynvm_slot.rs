//! One slot of the dynamic-VM model (`dynvm.rs`) with the other slots as its environment, for
//! the result with any number of slots and owners (`isabelle/models/DynVmSlot.thy`,
//! `DynVmMany.thy`). A state is the slot in the run with all commands and in the purged run,
//! and whether it has the same owner in both. The owner is seen only as none, the observing
//! owner (Me) or another owner; frames are numbered within the slot's region. Other slots act
//! only through N, which copies a message of any content into this slot's virtio page (Inj).
//! All conditions of `DynVm::correct()` hold. This file is not trusted: the checker generated
//! from Isabelle checks the list of states it writes.
//!
//! With `group`, the slot is seen from a security group G with a node VM of its own
//! (`DynVm::per_group()`, `isabelle/models/DynVmGroupSlot.thy`): own 1 means an owner of G, 2 an
//! owner of another group, and the slot's N mapping belongs to the N of the owner's group. The
//! N commands then carry whose N acts (G's or another's), the crypto component does not pad,
//! and N of G copies only from G's own slots, whose content is the same in both runs.

use crate::Model;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Ls {
    /// 0 none, 1 Me, 2 another owner.
    pub own: u8,
    /// Per frame of the region: 0 free, 1 allocated to this slot.
    pub fs: [u8; 3],
    pub cont: [u8; 3],
    pub bas: Option<u8>,
    pub vio: Option<u8>,
    pub grw: Option<u8>,
    pub mgr: Option<u8>,
    pub nmp: Option<u8>,
    pub gf: bool,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Lp {
    pub l1: Ls,
    pub l2: Ls,
    pub eq: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Area {
    Base,
    Grow,
    Virtio,
}

#[derive(Clone, Copy, Debug)]
pub enum LCmd {
    Create(bool, bool),
    Destroy,
    Grow(bool),
    Shrink(bool),
    Write(bool, Area, u8),
    NWrite(u8),
    SelfCopy,
    Inj(u8, u8),
    /// Group mode: N of G (true) or of another group writes, copies within the slot, or brings
    /// a message from another slot of its group.
    GNWrite(bool, u8),
    GSelf(bool),
    GInj(bool, u8, u8),
}

/// The observer: 0 an owner (Me), 1 N, 2 C; in group mode 0 the group G, 2 C.
pub struct Slot {
    pub obs: u8,
    pub group: bool,
}

/// Only for the test below: the crypto component without padding (an empty message stays 0).
static NO_PAD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// Only for the test below: in group mode, N of G may also copy from another group's slot.
static CROSS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

const EMPTY: Ls = Ls { own: 0, fs: [0; 3], cont: [0; 3], bas: None, vio: None, grw: None, mgr: None, nmp: None, gf: false };

fn free(l: &Ls) -> usize {
    l.fs.iter().filter(|v| **v == 0).count()
}

fn alloc(l: &Ls) -> Option<(Ls, u8)> {
    let i = (0..3).find(|i| l.fs[*i] == 0)?;
    let mut t = l.clone();
    t.fs[i] = 1;
    t.cont[i] = 0;
    Some((t, i as u8))
}

fn nval(l: &Ls, f: u8, x: u8) -> u8 {
    if l.vio == Some(f) && (x != 0 || !NO_PAD.load(std::sync::atomic::Ordering::Relaxed)) {
        3
    } else {
        x
    }
}

/// Without padding: an empty virtio page stays empty.
fn gnval(l: &Ls, f: u8, x: u8) -> u8 {
    if l.vio == Some(f) && x != 0 {
        3
    } else {
        x
    }
}

fn matches(me: bool, l: &Ls) -> bool {
    l.own == if me { 1 } else { 2 }
}

pub fn step1(r: u8, l: &Ls, c: &LCmd) -> Option<Ls> {
    match *c {
        LCmd::Create(me, _) => {
            if l.own != 0 || free(l) < 2 {
                return None;
            }
            let (l1, b) = alloc(l)?;
            let (mut t, v) = alloc(&l1)?;
            t.own = if me { 1 } else { 2 };
            t.bas = Some(b);
            t.vio = Some(v);
            t.grw = None;
            t.mgr = None;
            t.gf = false;
            t.nmp = Some(v);
            Some(t)
        }
        LCmd::Destroy => {
            if l.own == 0 {
                return None;
            }
            let mut t = l.clone();
            for f in [l.bas, l.vio, l.grw].into_iter().flatten() {
                t.fs[f as usize] = 0;
            }
            t.own = 0;
            t.bas = None;
            t.vio = None;
            t.grw = None;
            t.mgr = None;
            t.gf = false;
            t.nmp = None;
            Some(t)
        }
        LCmd::Grow(me) => {
            if !matches(me, l) || l.grw.is_some() {
                return None;
            }
            match alloc(l) {
                Some((mut t, f)) => {
                    t.grw = Some(f);
                    t.mgr = Some(f);
                    t.gf = false;
                    Some(t)
                }
                None => {
                    let mut t = l.clone();
                    t.gf = true;
                    Some(t)
                }
            }
        }
        LCmd::Shrink(me) => {
            if !matches(me, l) {
                return None;
            }
            let f = l.grw?;
            let mut t = l.clone();
            t.fs[f as usize] = 0;
            t.grw = None;
            t.mgr = None;
            Some(t)
        }
        LCmd::Write(me, a, x) => {
            if !matches(me, l) {
                return None;
            }
            let f = match a {
                Area::Base => l.bas,
                Area::Grow => l.mgr,
                Area::Virtio => l.vio,
            }?;
            let mut t = l.clone();
            t.cont[f as usize] = x;
            Some(t)
        }
        LCmd::NWrite(x) => {
            let f = l.nmp?;
            let mut t = l.clone();
            t.cont[f as usize] = nval(l, f, x);
            Some(t)
        }
        LCmd::SelfCopy => {
            let f = l.nmp?;
            let mut t = l.clone();
            t.cont[f as usize] = nval(l, f, l.cont[f as usize]);
            Some(t)
        }
        LCmd::Inj(x1, x2) => {
            let f = l.nmp?;
            let mut t = l.clone();
            t.cont[f as usize] = nval(l, f, if r == 1 { x1 } else { x2 });
            Some(t)
        }
        LCmd::GNWrite(me, x) => gput(me, l, x),
        LCmd::GInj(me, x1, x2) => gput(me, l, if r == 1 { x1 } else { x2 }),
        LCmd::GSelf(me) => {
            let f = l.nmp?;
            gput(me, l, l.cont[f as usize])
        }
    }
}

/// N of the owner's group puts x into the frame it maps for this slot.
fn gput(me: bool, l: &Ls, x: u8) -> Option<Ls> {
    if !matches(me, l) {
        return None;
    }
    let f = l.nmp?;
    let mut t = l.clone();
    t.cont[f as usize] = gnval(l, f, x);
    Some(t)
}

fn kept(obs: u8, c: &LCmd) -> bool {
    match *c {
        LCmd::Create(..) | LCmd::Destroy => true,
        LCmd::Grow(me) | LCmd::Shrink(me) | LCmd::Write(me, ..) => obs == 0 && me,
        LCmd::GNWrite(me, _) | LCmd::GSelf(me) | LCmd::GInj(me, ..) => obs == 0 && me,
        _ => obs != 2,
    }
}

impl Model for Slot {
    type State = Lp;
    type Cmd = LCmd;
    fn init(&self) -> Vec<Lp> {
        vec![Lp { l1: EMPTY, l2: EMPTY, eq: true }]
    }
    fn commands(&self) -> Vec<LCmd> {
        let mes: &[bool] = if self.obs == 0 { &[true, false] } else { &[false] };
        let mut out = Vec::new();
        for &me in mes {
            out.extend([LCmd::Create(me, true), LCmd::Create(me, false), LCmd::Grow(me), LCmd::Shrink(me)]);
            for a in [Area::Base, Area::Grow, Area::Virtio] {
                for x in 0..=2 {
                    out.push(LCmd::Write(me, a, x));
                }
            }
        }
        if self.group {
            out.push(LCmd::Destroy);
            for &me in mes {
                for x in 0..=2 {
                    out.push(LCmd::GNWrite(me, x));
                }
                out.push(LCmd::GSelf(me));
                // From another slot of the same group: N of G copies a value that is the same in
                // both runs; another group's N is dropped from the purged run anyway.
                for x in 0..=3 {
                    for y in 0..=3 {
                        if x == y || CROSS.load(std::sync::atomic::Ordering::Relaxed) {
                            out.push(LCmd::GInj(me, x, y));
                        }
                    }
                }
            }
            return out;
        }
        out.extend([LCmd::Destroy, LCmd::NWrite(0), LCmd::NWrite(1), LCmd::NWrite(2), LCmd::SelfCopy]);
        for x in 0..=3 {
            for y in 0..=3 {
                out.push(LCmd::Inj(x, y));
            }
        }
        out
    }
    fn step(&self, p: &Lp, c: &LCmd) -> Option<Lp> {
        let r1 = step1(1, &p.l1, c);
        let r2 = if kept(self.obs, c) { step1(2, &p.l2, c) } else { None };
        let eq = match *c {
            LCmd::Create(_, eqb) => match (&r1, &r2) {
                (Some(_), Some(_)) => true,
                (None, None) => p.eq,
                _ => eqb,
            },
            LCmd::Destroy => r1.is_some() || r2.is_some() || p.eq,
            _ => p.eq,
        };
        Some(Lp { l1: r1.unwrap_or_else(|| p.l1.clone()), l2: r2.unwrap_or_else(|| p.l2.clone()), eq })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{explore, Limits};

    fn podview(l: &Ls) -> (u8, Option<u8>, u8, bool) {
        let c = |f: Option<u8>| f.map(|f| l.cont[f as usize]);
        (c(l.bas).unwrap_or(0), c(l.mgr), c(l.vio).unwrap_or(0), l.gf)
    }

    /// With padding the observing owner sees the same in both runs; without it, the one-slot
    /// model finds the known attack (a message from another slot arrives or not).
    #[test]
    fn padding_needed() {
        let bad = |m: &Slot| explore(m, &Limits::default()).states.iter().any(|p| p.l1.own == 1 && podview(&p.l1) != podview(&p.l2));
        assert!(!bad(&Slot { obs: 0, group: false }));
        NO_PAD.store(true, std::sync::atomic::Ordering::Relaxed);
        let found = bad(&Slot { obs: 0, group: false });
        NO_PAD.store(false, std::sync::atomic::Ordering::Relaxed);
        assert!(found);
    }

    fn group_leak() -> bool {
        let r = explore(&Slot { obs: 0, group: true }, &Limits::default());
        assert!(r.complete);
        r.states.iter().any(|p| !p.eq || p.l1.own != p.l2.own || (p.l1.own == 1 && podview(&p.l1) != podview(&p.l2)))
    }

    /// Group mode, no padding: the group sees the same in both runs in every slot of its own.
    /// If N of G could copy from another group's slot (a shared N), the leak is found.
    #[test]
    fn group_no_padding() {
        assert!(!group_leak());
        CROSS.store(true, std::sync::atomic::Ordering::Relaxed);
        let found = group_leak();
        CROSS.store(false, std::sync::atomic::Ordering::Relaxed);
        assert!(found);
    }
}
