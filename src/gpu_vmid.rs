//! Bindings to the CUDA search for the VMID model in `gpu/vmid.cu`. Built only with the
//! feature `gpu`. The GPU's states are checked on the CPU (see `gpubench --only vmid`).

use crate::models::vmid::{self, Cmd, St, Vmids};
use crate::{Model, Reach};
use std::sync::Mutex;
use std::time::{Duration, Instant};

#[repr(C)]
#[derive(Clone, Copy)]
struct VmParams {
    fixed: i32,
    check_old_nonzero: i32,
    tlbi: i32,
    keep_reserved: i32,
    prop: i32,
    sym: i32,
}

#[repr(C)]
#[derive(Default)]
struct VmResult {
    states: u64,
    breaks: u64,
    broken: u64,
    levels: u32,
    status: i32,
    violation: u32,
}

extern "C" {
    fn vm_gpu_explore(p: VmParams, cap: u32, res: *mut VmResult) -> i32;
    fn vm_gpu_fetch(all: *mut u64, parent: *mut u32, cmd: *mut u8) -> i32;
    fn vm_gpu_free();
    fn vm_gpu_step(p: VmParams, states: *const u64, n: u32, cmd: i32, out: *mut u64, en: *mut u8) -> i32;
}

static LOCK: Mutex<()> = Mutex::new(());

/// The property: 0 isolation, 1 unique VMIDs, 2 no index shared at the same time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prop {
    Isolated = 0,
    Unique = 1,
    NotShared = 2,
}

impl Prop {
    pub fn holds(self, s: &St) -> bool {
        match self {
            Prop::Isolated => Vmids::isolated(s),
            Prop::Unique => Vmids::unique(s),
            Prop::NotShared => Vmids::not_shared(s),
        }
    }
}

fn params(m: &Vmids, prop: Prop) -> VmParams {
    VmParams {
        fixed: m.fixed as i32,
        check_old_nonzero: m.check_old_nonzero as i32,
        tlbi: m.tlbi_on_rollover as i32,
        keep_reserved: m.keep_reserved as i32,
        prop: prop as i32,
        sym: m.sym as i32,
    }
}

fn check(code: i32, what: &str) -> Result<(), String> {
    if code < 0 {
        Err(format!("{what}: CUDA error {}", -code))
    } else {
        Ok(())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum VmStatus {
    Complete,
    Overflow,
    LabelTooLarge,
}

/// A GPU search: the states in search order, each with the state and command it came from.
pub struct VmRun {
    pub states: Vec<[u64; 4]>,
    pub parent: Vec<u32>,
    pub cmd: Vec<u8>,
    pub levels: u32,
    pub status: VmStatus,
    /// Steps into a broken state, and broken states.
    pub breaks: u64,
    pub broken: u64,
    /// The first broken state in search order (a shortest counterexample).
    pub violation: Option<u32>,
}

impl VmRun {
    /// The run as a CPU search result, for traces and for grouping the counterexamples.
    pub fn to_reach(&self, m: &Vmids) -> Reach<St, Cmd> {
        Reach {
            states: self.states.iter().map(vmid::unpack).collect(),
            parent: (0..self.states.len())
                .map(|i| if i == 0 { None } else { Some((self.parent[i] as usize, self.cmd[i] as usize)) })
                .collect(),
            cmds: m.commands(),
            complete: self.status == VmStatus::Complete,
            stop: None,
            batches: self.levels as usize,
        }
    }
}

/// Searches on the GPU, stopping where `prop` first breaks. Returns the run and the time of
/// the search alone (without copying back).
pub fn explore(m: &Vmids, prop: Prop, cap: u32) -> Result<(VmRun, Duration), String> {
    let _g = LOCK.lock().unwrap();
    let mut res = VmResult::default();
    let t0 = Instant::now();
    let code = unsafe { vm_gpu_explore(params(m, prop), cap, &mut res) };
    let took = t0.elapsed();
    if let Err(e) = check(code, "search") {
        unsafe { vm_gpu_free() };
        return Err(e);
    }
    let n = res.states as usize;
    let (mut all, mut parent, mut cmd) = (vec![0u64; n * 4], vec![0u32; n], vec![0u8; n]);
    let code = unsafe { vm_gpu_fetch(all.as_mut_ptr(), parent.as_mut_ptr(), cmd.as_mut_ptr()) };
    unsafe { vm_gpu_free() };
    check(code, "copy back")?;
    let states = all.chunks_exact(4).map(|c| [c[0], c[1], c[2], c[3]]).collect();
    let status = match res.status {
        0 => VmStatus::Complete,
        3 => VmStatus::LabelTooLarge,
        _ => VmStatus::Overflow,
    };
    let violation = (res.violation != u32::MAX).then_some(res.violation);
    Ok((VmRun { states, parent, cmd, levels: res.levels, status, breaks: res.breaks, broken: res.broken, violation }, took))
}

/// Applies command `cmd` (an index into `commands()`) to many states on the GPU; the results
/// are in the GPU's canonical form. For comparing with the Rust step.
pub fn step_batch(m: &Vmids, states: &[[u64; 4]], cmd: usize) -> Result<Vec<Option<[u64; 4]>>, String> {
    let _g = LOCK.lock().unwrap();
    let n = states.len();
    let flat: Vec<u64> = states.iter().flatten().copied().collect();
    let (mut out, mut en) = (vec![0u64; n * 4], vec![0u8; n]);
    let code = unsafe { vm_gpu_step(params(m, Prop::Isolated), flat.as_ptr(), n as u32, cmd as i32, out.as_mut_ptr(), en.as_mut_ptr()) };
    check(code, "step")?;
    if en.contains(&2) {
        return Err("a generation label does not fit in 4 bits".into());
    }
    Ok((0..n).map(|i| (en[i] == 1).then(|| [out[4 * i], out[4 * i + 1], out[4 * i + 2], out[4 * i + 3]])).collect())
}
