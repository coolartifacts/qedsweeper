//! Layer L2 on a hypothesis from layer L1: device memory access (DMA) by the driver VM.
//!
//! Hypothesis H-smmu (from the kernel layer, once the SMMU is proven): a device used by
//! the driver VM can only reach the driver VM's own memory.

use crate::{Domains, Model};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Dom {
    Pod,
    Driver,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Page {
    PodPage,
    DriverPage,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct State {
    pub pod_page: u8,
    pub driver_page: u8,
}

// ---- The code under test: the device and the SMMU check. ----

pub fn smmu_allows(page: Page, smmu: bool) -> bool {
    !smmu || page == Page::DriverPage
}

fn cell(s: &mut State, p: Page) -> &mut u8 {
    match p {
        Page::PodPage => &mut s.pod_page,
        Page::DriverPage => &mut s.driver_page,
    }
}

/// The device copies a page into the driver VM's page.
pub fn dma_read(s: &mut State, from: Page, smmu: bool) -> bool {
    if !smmu_allows(from, smmu) {
        return false;
    }
    s.driver_page = *cell(s, from);
    true
}

/// The device copies the driver VM's page into a page.
pub fn dma_write(s: &mut State, to: Page, smmu: bool) -> bool {
    if !smmu_allows(to, smmu) {
        return false;
    }
    let v = s.driver_page;
    *cell(s, to) = v;
    true
}

// ---- The model. ----

pub struct Dma {
    /// Hypothesis H-smmu, from the kernel layer.
    pub smmu: bool,
}

#[derive(Clone, Debug)]
pub enum Cmd {
    PodWrite(u8),
    DriverWrite(u8),
    DmaRead(Page),
    DmaWrite(Page),
}

impl Model for Dma {
    type State = State;
    type Cmd = Cmd;
    fn init(&self) -> Vec<State> {
        vec![State { pod_page: 0, driver_page: 0 }]
    }
    fn commands(&self) -> Vec<Cmd> {
        let mut out = Vec::new();
        // Contents 0, 1 and 2 stand for all (isabelle/models/Dma.thy, sep_any_sound).
        for v in 0..=2 {
            out.push(Cmd::PodWrite(v));
            out.push(Cmd::DriverWrite(v));
        }
        for p in [Page::PodPage, Page::DriverPage] {
            out.push(Cmd::DmaRead(p));
            out.push(Cmd::DmaWrite(p));
        }
        out
    }
    fn step(&self, s: &State, c: &Cmd) -> Option<State> {
        let mut t = s.clone();
        let ok = match *c {
            Cmd::PodWrite(v) => {
                t.pod_page = v;
                true
            }
            Cmd::DriverWrite(v) => {
                t.driver_page = v;
                true
            }
            Cmd::DmaRead(p) => dma_read(&mut t, p, self.smmu),
            Cmd::DmaWrite(p) => dma_write(&mut t, p, self.smmu),
        };
        ok.then_some(t)
    }
}

impl Domains for Dma {
    type Dom = Dom;
    type View = u8;
    fn domains(&self) -> Vec<Dom> {
        vec![Dom::Pod, Dom::Driver]
    }
    fn actor(&self, c: &Cmd) -> Dom {
        match c {
            Cmd::PodWrite(_) => Dom::Pod,
            _ => Dom::Driver,
        }
    }
    fn view(&self, s: &State, d: Dom) -> u8 {
        match d {
            Dom::Pod => s.pod_page,
            Dom::Driver => s.driver_page,
        }
    }
    fn may_flow(&self, from: Dom, to: Dom) -> bool {
        from == to
    }
}
