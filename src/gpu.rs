//! Bindings to the CUDA search in `gpu/pages.cu`. Built only with the feature `gpu`.
//!

use crate::packed::{PairRun, Params, Run, Status};
use std::sync::Mutex;
use std::time::{Duration, Instant};

#[repr(C)]
#[derive(Default)]
struct PcResult {
    states: u64,
    levels: u32,
    status: i32,
    violation: u32,
}

extern "C" {
    fn pc_gpu_info(name: *mut u8, len: i32) -> i32;
    fn pc_gpu_explore(p: Params, cap: u32, res: *mut PcResult) -> i32;
    fn pc_gpu_fetch(all: *mut u32, parent: *mut u32, cmd: *mut u16) -> i32;
    fn pc_gpu_free();
    fn pc_gpu_separation(p: Params, u: u32, cap: u32, res: *mut PcResult) -> i32;
    fn pc_gpu_fetch_pairs(pairs: *mut u64, parent: *mut u32, cmd: *mut u16) -> i32;
    fn pc_gpu_step(p: Params, states: *const u32, n: u32, cmd: u32, out: *mut u32, en: *mut u8) -> i32;
}

/// The CUDA side keeps one search at a time.
static LOCK: Mutex<()> = Mutex::new(());

fn check(code: i32, what: &str) -> Result<(), String> {
    if code < 0 {
        Err(format!("{what}: CUDA error {}", -code))
    } else {
        Ok(())
    }
}

/// Name and number of multiprocessors of the GPU.
pub fn device() -> Result<(String, i32), String> {
    let _g = LOCK.lock().unwrap();
    let mut buf = [0u8; 256];
    let sm = unsafe { pc_gpu_info(buf.as_mut_ptr(), buf.len() as i32) };
    check(sm, "device")?;
    let end = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
    Ok((String::from_utf8_lossy(&buf[..end]).into_owned(), sm))
}

/// Searches on the GPU. Returns the run, copied back to the host, and the time of the
/// search alone (without copying back).
pub fn explore(p: &Params, cap: u32) -> Result<(Run, Duration), String> {
    p.fits()?;
    let _g = LOCK.lock().unwrap();
    let mut res = PcResult::default();
    let t0 = Instant::now();
    let code = unsafe { pc_gpu_explore(*p, cap, &mut res) };
    let took = t0.elapsed();
    if let Err(e) = check(code, "search") {
        unsafe { pc_gpu_free() };
        return Err(e);
    }
    let n = res.states as usize;
    let (mut states, mut parent, mut cmd) = (vec![0u32; n], vec![0u32; n], vec![0u16; n]);
    let code = unsafe { pc_gpu_fetch(states.as_mut_ptr(), parent.as_mut_ptr(), cmd.as_mut_ptr()) };
    unsafe { pc_gpu_free() };
    check(code, "copy back")?;
    let status = match res.status {
        0 => Status::Complete,
        1 => Status::Violation(res.violation),
        _ => Status::Overflow,
    };
    Ok((Run { states, parent, cmd, levels: res.levels, status }, took))
}

/// Applies one command to many states on the GPU, for comparing with the Rust step function.
pub fn step_batch(p: &Params, states: &[u32], cmd: u32) -> Result<Vec<Option<u32>>, String> {
    let _g = LOCK.lock().unwrap();
    let n = states.len();
    let (mut out, mut en) = (vec![0u32; n], vec![0u8; n]);
    let code = unsafe { pc_gpu_step(*p, states.as_ptr(), n as u32, cmd, out.as_mut_ptr(), en.as_mut_ptr()) };
    check(code, "step")?;
    Ok(out.into_iter().zip(en).map(|(t, e)| (e == 1).then_some(t)).collect())
}

/// The separation check for observing pod `u` on the GPU: two runs side by side.
pub fn separation(p: &Params, u: u32, cap: u32) -> Result<(PairRun, Duration), String> {
    p.fits()?;
    if p.bits() > 31 {
        return Err(format!("a pair needs 2 x {} bits; at most 31 per state", p.bits()));
    }
    let _g = LOCK.lock().unwrap();
    let mut res = PcResult::default();
    let t0 = Instant::now();
    let code = unsafe { pc_gpu_separation(*p, u, cap, &mut res) };
    let took = t0.elapsed();
    if let Err(e) = check(code, "separation") {
        unsafe { pc_gpu_free() };
        return Err(e);
    }
    let n = res.states as usize;
    let (mut pairs, mut parent, mut cmd) = (vec![0u64; n], vec![0u32; n], vec![0u16; n]);
    let code = unsafe { pc_gpu_fetch_pairs(pairs.as_mut_ptr(), parent.as_mut_ptr(), cmd.as_mut_ptr()) };
    unsafe { pc_gpu_free() };
    check(code, "copy back")?;
    let status = match res.status {
        0 => Status::Complete,
        1 => Status::Violation(res.violation),
        _ => Status::Overflow,
    };
    Ok((PairRun { pairs, parent, cmd, levels: res.levels, status }, took))
}
