//! Layer L2, VM manager: memory pages for two pods (statement P4, wipe before reuse).
//!
//! Each pod sees its own guest pages (slots). The VM manager maps a slot to a free
//! physical page. A pod sees the content of its own slots, never physical addresses.

use crate::{Domains, Model};

pub const SLOTS: usize = 2;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Pod {
    A,
    B,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Mem {
    /// Content of each physical page.
    pub data: Vec<u8>,
    /// map[pod][slot] = physical page.
    pub map: [[Option<u8>; SLOTS]; 2],
}

// ---- The code under test: the VM manager's page handling. ----

/// Maps a free physical page into a pod's slot. With `wipe`, the page is cleared first.
pub fn map_page(mem: &mut Mem, pod: Pod, slot: usize, wipe: bool) -> bool {
    if mem.map[pod as usize][slot].is_some() {
        return false;
    }
    let used: Vec<u8> = mem.map.iter().flatten().flatten().copied().collect();
    match (0..mem.data.len() as u8).find(|p| !used.contains(p)) {
        None => false,
        Some(p) => {
            if wipe {
                mem.data[p as usize] = 0;
            }
            mem.map[pod as usize][slot] = Some(p);
            true
        }
    }
}

pub fn unmap_page(mem: &mut Mem, pod: Pod, slot: usize) -> bool {
    mem.map[pod as usize][slot].take().is_some()
}

pub fn guest_write(mem: &mut Mem, pod: Pod, slot: usize, v: u8) -> bool {
    match mem.map[pod as usize][slot] {
        Some(p) => {
            mem.data[p as usize] = v;
            true
        }
        None => false,
    }
}

/// What a pod sees: the content of each of its slots.
pub fn guest_view(mem: &Mem, pod: Pod) -> [Option<u8>; SLOTS] {
    let mut v = [None; SLOTS];
    for (slot, out) in v.iter_mut().enumerate() {
        *out = mem.map[pod as usize][slot].map(|p| mem.data[p as usize]);
    }
    v
}

// ---- The model. ----

/// `physical` pages in total. With 4 pages, each pod can always map both slots (fixed
/// memory per pod). With 3, the memory is shared and can run out.
pub struct Pages {
    pub physical: usize,
    pub wipe: bool,
}

#[derive(Clone, Debug)]
pub enum Cmd {
    Map(Pod, usize),
    Unmap(Pod, usize),
    Write(Pod, usize, u8),
}

impl Model for Pages {
    type State = Mem;
    type Cmd = Cmd;
    fn init(&self) -> Vec<Mem> {
        vec![Mem { data: vec![0; self.physical], map: [[None; SLOTS]; 2] }]
    }
    fn commands(&self) -> Vec<Cmd> {
        let mut out = Vec::new();
        for pod in [Pod::A, Pod::B] {
            for slot in 0..SLOTS {
                out.push(Cmd::Map(pod, slot));
                out.push(Cmd::Unmap(pod, slot));
                for v in 0..=1 {
                    out.push(Cmd::Write(pod, slot, v));
                }
            }
        }
        out
    }
    fn step(&self, s: &Mem, c: &Cmd) -> Option<Mem> {
        let mut m = s.clone();
        let ok = match *c {
            Cmd::Map(p, k) => map_page(&mut m, p, k, self.wipe),
            Cmd::Unmap(p, k) => unmap_page(&mut m, p, k),
            Cmd::Write(p, k, v) => guest_write(&mut m, p, k, v),
        };
        ok.then_some(m)
    }
}

impl Domains for Pages {
    type Dom = Pod;
    type View = [Option<u8>; SLOTS];
    fn domains(&self) -> Vec<Pod> {
        vec![Pod::A, Pod::B]
    }
    fn actor(&self, c: &Cmd) -> Pod {
        match *c {
            Cmd::Map(p, _) | Cmd::Unmap(p, _) | Cmd::Write(p, _, _) => p,
        }
    }
    fn view(&self, s: &Mem, d: Pod) -> Self::View {
        guest_view(s, d)
    }
    fn may_flow(&self, from: Pod, to: Pod) -> bool {
        from == to
    }
}
