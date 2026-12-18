//! The page model packed into one 32-bit number, for the GPU.
//!
//! The same step function exists twice: here in Rust and in `gpu/pages.cu` in CUDA.
//! The GPU result is only accepted if the CPU finds exactly the same states and the
//! small checker below confirms them, so a difference between the two is caught.
//!
//! Layout of a state, from bit 0 upwards:
//! * one 3-bit field per pod slot: 0 = not mapped, k + 1 = physical page k;
//! * then `vbits` bits of content per physical page.
//!
//! Commands, per slot: Map, Unmap, and Write(v) for every value v.
//! Property: no physical page is mapped into two slots.

use crate::Model;
use std::sync::atomic::{AtomicBool, AtomicU16, AtomicU32, AtomicU64, AtomicUsize, Ordering::Relaxed};

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub pods: i32,
    pub slots: i32,
    pub pages: i32,
    pub vbits: i32,
    /// The VM manager clears a page before mapping it.
    pub wipe: i32,
    /// The allocator checks the pages of all pods (correct), or only those of the requesting pod (bug).
    pub check_all: i32,
    /// Symmetry: store only the standard form of each state (slots sorted within each pod,
    /// pods sorted). Sound only if the step function treats all pods and slots alike.
    pub sym: i32,
    /// The VM manager clears a page when it is unmapped.
    pub scrub: i32,
    /// The properties checked, as bits: 1 = no page mapped twice, 2 = every free page holds 0.
    /// With 0 bits per value there is only one class ("any value"), so "holds 0" is unknown.
    pub prop: i32,
    /// Pairs: rename the values of both runs in order of first appearance (0 stays 0).
    /// Then each stored pair stands for every pair with the same pattern of equal values.
    pub vcanon: i32,
}

impl Params {
    pub fn new(pods: i32, slots: i32, pages: i32, vbits: i32, wipe: bool, check_all: bool) -> Params {
        Params { pods, slots, pages, vbits, wipe: wipe as i32, check_all: check_all as i32, sym: 0, scrub: 0, prop: 1, vcanon: 0 }
    }
    /// Clear pages on unmap too.
    pub fn with_scrub(self) -> Params {
        Params { scrub: 1, ..self }
    }
    /// Check these properties (bits, see `prop`).
    pub fn with_prop(self, prop: i32) -> Params {
        Params { prop, ..self }
    }
    /// Pairs stored by their pattern of equal values (needs 2 x pages + 1 labels).
    pub fn with_vcanon(self) -> Params {
        Params { vcanon: 1, ..self }
    }
    /// The same model with symmetry reduction.
    pub fn with_sym(self) -> Params {
        Params { sym: 1, ..self }
    }
    pub fn fields(&self) -> u32 {
        (self.pods * self.slots) as u32
    }
    pub fn bits(&self) -> u32 {
        3 * self.fields() + (self.pages * self.vbits) as u32
    }
    pub fn commands(&self) -> u32 {
        self.fields() * (2 + (1u32 << self.vbits))
    }
    /// Can this model be packed into 32 bits?
    pub fn fits(&self) -> Result<(), String> {
        if !(1..=7).contains(&self.pages) || !(0..=4).contains(&self.vbits) || !(1..=3).contains(&self.pods) {
            return Err("1 to 3 pods, 1 to 7 pages and 0 to 4 bits per value".into());
        }
        if self.vcanon != 0 && (1 << self.vbits) - 1 < 2 * self.pages + 1 {
            return Err(format!("value patterns need {} labels", 2 * self.pages + 2));
        }
        if self.bits() > 32 {
            return Err(format!("a state needs {} bits, more than 32", self.bits()));
        }
        Ok(())
    }
}

#[inline]
fn getf(s: u32, off: u32, n: u32) -> u32 {
    (s >> off) & ((1u32 << n) - 1)
}

#[inline]
fn putf(s: u32, off: u32, n: u32, v: u32) -> u32 {
    let m = ((1u32 << n) - 1) << off;
    (s & !m) | ((v << off) & m)
}

/// The VM manager's page handling, packed. Must match `pc_step` in `gpu/pages.cu`.
pub fn step(p: &Params, s: u32, cmd: u32) -> Option<u32> {
    let per = 2 + (1u32 << p.vbits);
    let (f, r) = (cmd / per, cmd % per);
    let slots = p.slots as u32;
    let pod = f / slots;
    let nf = p.fields();
    let d = 3 * nf;
    let vb = p.vbits as u32;
    let cur = getf(s, 3 * f, 3);
    if r == 0 {
        if cur != 0 {
            return None;
        }
        for m in 0..p.pages as u32 {
            let used = (0..nf).any(|g| (p.check_all != 0 || g / slots == pod) && getf(s, 3 * g, 3) == m + 1);
            if !used {
                let mut t = putf(s, 3 * f, 3, m + 1);
                if p.wipe != 0 {
                    t = putf(t, d + m * vb, vb, 0);
                }
                return Some(t);
            }
        }
        return None;
    }
    if cur == 0 {
        return None;
    }
    if r == 1 {
        let t = putf(s, 3 * f, 3, 0);
        return Some(if p.scrub != 0 { putf(t, d + (cur - 1) * vb, vb, 0) } else { t });
    }
    Some(putf(s, d + (cur - 1) * vb, vb, r - 2))
}

/// The properties selected by `p.prop`. Must match `pc_inv`.
pub fn invariant(p: &Params, s: u32) -> bool {
    (p.prop & 1 == 0 || no_double(p, s)) && (p.prop & 2 == 0 || free_zero(p, s))
}

/// Every page that no slot maps holds 0 (with 0 bits per value: unknown, so false).
pub fn free_zero(p: &Params, s: u32) -> bool {
    let nf = p.fields();
    let d = 3 * nf;
    (0..p.pages as u32).all(|m| {
        (0..nf).any(|g| getf(s, 3 * g, 3) == m + 1) || (p.vbits > 0 && getf(s, d + m * p.vbits as u32, p.vbits as u32) == 0)
    })
}

/// No physical page is mapped into two slots.
pub fn no_double(p: &Params, s: u32) -> bool {
    let nf = p.fields();
    for g in 0..nf {
        let a = getf(s, 3 * g, 3);
        if a != 0 && (g + 1..nf).any(|h| getf(s, 3 * h, 3) == a) {
            return false;
        }
    }
    true
}

const POD: [&str; 3] = ["A", "B", "C"];

pub fn describe_state(p: &Params, s: u32) -> String {
    let slots = p.slots as u32;
    let mut out = String::new();
    for pod in 0..p.pods as u32 {
        let maps: Vec<String> = (0..slots)
            .map(|k| match getf(s, 3 * (pod * slots + k), 3) {
                0 => "-".into(),
                v => format!("p{}", v - 1),
            })
            .collect();
        out += &format!("{}:[{}] ", POD[pod as usize], maps.join(","));
    }
    let d = 3 * p.fields();
    let data: Vec<String> =
        (0..p.pages as u32)
        .map(|m| if p.vbits == 0 { "?".into() } else { getf(s, d + m * p.vbits as u32, p.vbits as u32).to_string() })
        .collect();
    out + &format!("data:[{}]", data.join(","))
}

pub fn describe_cmd(p: &Params, c: u32) -> String {
    let per = 2 + (1u32 << p.vbits);
    let (f, r) = (c / per, c % per);
    let (pod, slot) = (POD[(f / p.slots as u32) as usize], f % p.slots as u32);
    match r {
        0 => format!("Map({pod},{slot})"),
        1 => format!("Unmap({pod},{slot})"),
        v => format!("Write({pod},{slot},{})", v - 2),
    }
}

/// The packed model as an ordinary model, so the generic search and checker apply too.
pub struct PackedPages(pub Params);

impl Model for PackedPages {
    type State = u32;
    type Cmd = u32;
    fn init(&self) -> Vec<u32> {
        vec![0]
    }
    fn commands(&self) -> Vec<u32> {
        (0..self.0.commands()).collect()
    }
    fn step(&self, s: &u32, c: &u32) -> Option<u32> {
        step(&self.0, *s, *c)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// No new state can be reached.
    Complete,
    /// The state with this index breaks the property.
    Violation(u32),
    /// More states than the capacity.
    Overflow,
}

/// The result of a search: states in the order found, with how each was reached.
pub struct Run {
    pub states: Vec<u32>,
    pub parent: Vec<u32>,
    pub cmd: Vec<u16>,
    pub levels: u32,
    pub status: Status,
}

impl Run {
    /// The commands that lead to state `k`, as a real run: with symmetry, the stored states
    /// are standard forms, so the run is replayed with the renaming tracked step by step.
    pub fn trace(&self, p: &Params, k: usize) -> Vec<String> {
        let mut path = vec![k];
        while *path.last().unwrap() != 0 {
            path.push(self.parent[*path.last().unwrap()] as usize);
        }
        path.reverse();
        let per = 2 + (1u32 << p.vbits);
        let mut g = identity();
        let (mut s, mut x) = (self.states[0], self.states[0]);
        let mut out = vec![format!("{:<14} -> {}", "start", describe_state(p, x))];
        for &i in &path[1..] {
            let c = self.cmd[i] as u32;
            let c2 = g[(c / per) as usize] as u32 * per + c % per;
            x = step(p, x, c2).expect("replayed step is enabled");
            let t = step(p, s, c).expect("stored step is enabled");
            if p.sym != 0 {
                let (cs, m) = canon_perm(p, t);
                assert_eq!(cs, self.states[i], "stored standard form");
                g = compose(&g, &m);
            }
            s = self.states[i];
            assert_eq!(apply(p, &g, s), x, "replay matches the stored run");
            out.push(format!("{:<14} -> {}", describe_cmd(p, c2), describe_state(p, x)));
        }
        out
    }

    /// The commands from the start to state `k`, as stored (without symmetry: the real run).
    pub fn commands_to(&self, k: usize) -> Vec<u32> {
        let mut out = Vec::new();
        let mut i = k;
        while i != 0 {
            out.push(self.cmd[i] as u32);
            i = self.parent[i] as usize;
        }
        out.reverse();
        out
    }

    /// The last state of the replayed run.
    pub fn concrete_end(&self, p: &Params, k: usize) -> u32 {
        let mut path = vec![k];
        while *path.last().unwrap() != 0 {
            path.push(self.parent[*path.last().unwrap()] as usize);
        }
        path.reverse();
        let per = 2 + (1u32 << p.vbits);
        let (mut g, mut s, mut x) = (identity(), self.states[0], self.states[0]);
        for &i in &path[1..] {
            let c = self.cmd[i] as u32;
            x = step(p, x, g[(c / per) as usize] as u32 * per + c % per).expect("enabled");
            if p.sym != 0 {
                g = compose(&g, &canon_perm(p, step(p, s, c).expect("enabled")).1);
            }
            s = self.states[i];
        }
        x
    }
}

/// The same algorithm as the GPU, on CPU threads: a bit array of visited states, and one
/// batch per command over the whole frontier. Used for a fair comparison.
pub fn cpu_explore(p: &Params, cap: usize, threads: usize) -> Run {
    let words = 1usize << p.bits().saturating_sub(6);
    let bitmap: Vec<AtomicU64> = (0..words).map(|_| AtomicU64::new(0)).collect();
    let all: Vec<AtomicU32> = (0..cap).map(|_| AtomicU32::new(0)).collect();
    let parent: Vec<AtomicU32> = (0..cap).map(|_| AtomicU32::new(0)).collect();
    let cmdv: Vec<AtomicU16> = (0..cap).map(|_| AtomicU16::new(0)).collect();
    let count = AtomicUsize::new(1);
    let overflow = AtomicBool::new(false);
    let violation = AtomicU32::new(if invariant(p, 0) { u32::MAX } else { 0 });
    bitmap[0].fetch_or(1, Relaxed);
    let (mut lo, mut hi, mut levels) = (0usize, 1usize, 0u32);
    while lo < hi && violation.load(Relaxed) == u32::MAX {
        for c in 0..p.commands() {
            let chunk = (hi - lo).div_ceil(threads).max(1024);
            let (bitmap, all, parent, cmdv, count, overflow, violation) =
                (&bitmap, &all, &parent, &cmdv, &count, &overflow, &violation);
            std::thread::scope(|sc| {
                let mut start = lo;
                while start < hi {
                    let end = (start + chunk).min(hi);
                    sc.spawn(move || {
                        for i in start..end {
                            let Some(t) = next(p, all[i].load(Relaxed), c) else { continue };
                            let b = 1u64 << (t & 63);
                            if bitmap[(t >> 6) as usize].fetch_or(b, Relaxed) & b != 0 {
                                continue;
                            }
                            let k = count.fetch_add(1, Relaxed);
                            if k >= cap {
                                overflow.store(true, Relaxed);
                                continue;
                            }
                            all[k].store(t, Relaxed);
                            parent[k].store(i as u32, Relaxed);
                            cmdv[k].store(c as u16, Relaxed);
                            if !invariant(p, t) {
                                violation.fetch_min(k as u32, Relaxed);
                            }
                        }
                    });
                    start = end;
                }
            });
        }
        levels += 1;
        if overflow.load(Relaxed) {
            break;
        }
        lo = hi;
        hi = count.load(Relaxed);
    }
    let n = count.load(Relaxed).min(cap);
    let v = violation.load(Relaxed);
    let status = if v != u32::MAX {
        Status::Violation(v)
    } else if overflow.load(Relaxed) {
        Status::Overflow
    } else {
        Status::Complete
    };
    Run {
        states: all.into_iter().take(n).map(|a| a.into_inner()).collect(),
        parent: parent.into_iter().take(n).map(|a| a.into_inner()).collect(),
        cmd: cmdv.into_iter().take(n).map(|a| a.into_inner()).collect(),
        levels,
        status,
    }
}

/// The small checker for packed certificates, on the CPU. It shares nothing with the
/// searches except the step function: the set contains the start state, no command leads
/// out of it, and the property holds in every state.
pub fn certify(p: &Params, states: &[u32], threads: usize) -> Result<(), String> {
    let mut member = vec![0u64; 1usize << p.bits().saturating_sub(6)];
    for &s in states {
        member[(s >> 6) as usize] |= 1u64 << (s & 63);
    }
    let has = |t: u32| member[(t >> 6) as usize] >> (t & 63) & 1 == 1;
    if !has(0) {
        return Err("the start state is missing".into());
    }
    let chunk = states.len().div_ceil(threads.max(1)).max(1);
    std::thread::scope(|sc| {
        let handles: Vec<_> = states
            .chunks(chunk)
            .map(|part| {
                sc.spawn(move || {
                    for &s in part {
                        if !invariant(p, s) {
                            return Err(format!("the property is broken in {}", describe_state(p, s)));
                        }
                        if p.sym != 0 && canon(p, s) != s {
                            return Err(format!("{} is not in standard form", describe_state(p, s)));
                        }
                        for c in 0..p.commands() {
                            if let Some(t) = next(p, s, c) {
                                if !has(t) {
                                    return Err(format!("{} leads out of the set", describe_cmd(p, c)));
                                }
                            }
                        }
                    }
                    Ok(())
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("checker thread")).collect::<Result<Vec<()>, String>>().map(|_| ())
    })
}

// ---- Separation: two runs side by side, as in `pair.rs`, packed into 64 bits. ----
//
// For an observing pod u, the first run executes every command; the second skips the
// commands of the other pods. If u ever sees a difference, another pod influenced u.
// What a pod sees: for each of its slots, whether it is mapped and the content.

/// Marks an empty slot in the hash tables. Pairs never take this value because states
/// have at most 31 bits here.
pub const EMPTY: u64 = u64::MAX;

pub fn pack(s: u32, t: u32) -> u64 {
    s as u64 | (t as u64) << 32
}

pub fn unpack(k: u64) -> (u32, u32) {
    (k as u32, (k >> 32) as u32)
}

/// The pod that issues a command.
pub fn actor(p: &Params, c: u32) -> u32 {
    (c / (2 + (1u32 << p.vbits))) / p.slots as u32
}

/// What pod u sees: per slot, 0xFF if not mapped, otherwise the content. Must match `pc_view_eq`.
pub fn view(p: &Params, u: u32, s: u32) -> Vec<u8> {
    let (vb, d) = (p.vbits as u32, 3 * p.fields());
    (0..p.slots as u32)
        .map(|k| match getf(s, 3 * (u * p.slots as u32 + k), 3) {
            0 => 0xFF,
            f => getf(s, d + (f - 1) * vb, vb) as u8,
        })
        .collect()
}

/// One step of the pair: commands of u run in both runs, others only in the first.
pub fn pair_step(p: &Params, u: u32, key: u64, c: u32) -> Option<u64> {
    let (s, t) = unpack(key);
    let a = step(p, s, c);
    if actor(p, c) == u {
        let b = step(p, t, c);
        if a.is_none() && b.is_none() {
            return None;
        }
        Some(pack(a.unwrap_or(s), b.unwrap_or(t)))
    } else {
        a.map(|s2| pack(s2, t))
    }
}

pub struct PairRun {
    pub pairs: Vec<u64>,
    pub parent: Vec<u32>,
    pub cmd: Vec<u16>,
    pub levels: u32,
    pub status: Status,
}

impl PairRun {
    /// The attack as a real run of both sides, replayed with the renaming tracked.
    pub fn trace(&self, p: &Params, u: u32, k: usize) -> Vec<String> {
        let (lines, _) = if p.vcanon != 0 { self.replay_values(p, u, k) } else { self.replay(p, u, k) };
        lines
    }

    /// The last pair of the replayed attack.
    pub fn concrete_end(&self, p: &Params, u: u32, k: usize) -> u64 {
        if p.vcanon != 0 { self.replay_values(p, u, k).1 } else { self.replay(p, u, k).1 }
    }

    /// Replays an attack found on value patterns with real values: a label already used
    /// means the value it stands for, a new label means a value not yet present. Every
    /// step is checked to have the stored pattern.
    fn replay_values(&self, p: &Params, u: u32, k: usize) -> (Vec<String>, u64) {
        assert!(p.sym == 0, "replay with both reductions is not written");
        let mut path = vec![k];
        while *path.last().unwrap() != 0 {
            path.push(self.parent[*path.last().unwrap()] as usize);
        }
        path.reverse();
        let per = 2 + (1u32 << p.vbits);
        let (vb, d) = (p.vbits as u32, 3 * p.fields());
        let line = |label: String, key: u64| {
            let (s, t) = unpack(key);
            format!("{label:<26} first: {}\n{:<31}second: {}", describe_state(p, s), "", describe_state(p, t))
        };
        let mut x = self.pairs[0];
        let mut out = vec![line("start".into(), x)];
        for &i in &path[1..] {
            let c = self.cmd[i] as u32;
            let r = c % per;
            let c2 = if r < 2 || r == 2 {
                c
            } else {
                // label r - 2 in the pattern of x: find the real value with that label
                let (a, b) = unpack(x);
                let mut order = Vec::new();
                for st in [a, b] {
                    for m in 0..p.pages as u32 {
                        let v = getf(st, d + m * vb, vb);
                        if v != 0 && !order.contains(&v) {
                            order.push(v);
                        }
                    }
                }
                let label = (r - 2) as usize;
                let real = if label <= order.len() {
                    order[label - 1]
                } else {
                    (1..(1u32 << vb)).find(|v| !order.contains(v)).expect("a free value")
                };
                (c / per) * per + 2 + real
            };
            x = pair_step(p, u, x, c2).expect("replayed step is enabled");
            let (a, b) = unpack(x);
            let (ca, cb) = canon_values(p, a, b);
            assert_eq!(pack(ca, cb), self.pairs[i], "replay has the stored pattern");
            let how = if actor(p, c2) == u { "both" } else { "first only" };
            out.push(line(format!("{} ({how})", describe_cmd(p, c2)), x));
        }
        (out, x)
    }

    fn replay(&self, p: &Params, u: u32, k: usize) -> (Vec<String>, u64) {
        let mut path = vec![k];
        while *path.last().unwrap() != 0 {
            path.push(self.parent[*path.last().unwrap()] as usize);
        }
        path.reverse();
        let per = 2 + (1u32 << p.vbits);
        let line = |label: String, key: u64| {
            let (s, t) = unpack(key);
            format!("{label:<26} first: {}\n{:<31}second: {}", describe_state(p, s), "", describe_state(p, t))
        };
        let mut g = identity();
        let (mut kk, mut x) = (self.pairs[0], self.pairs[0]);
        let mut out = vec![line("start".into(), x)];
        for &i in &path[1..] {
            let c = self.cmd[i] as u32;
            let c2 = g[(c / per) as usize] as u32 * per + c % per;
            x = pair_step(p, u, x, c2).expect("replayed step is enabled");
            let t = pair_step(p, u, kk, c).expect("stored step is enabled");
            if p.sym != 0 {
                let (ck, m) = canon_pair_perm(p, u, t);
                assert_eq!(ck, self.pairs[i], "stored standard form");
                g = compose(&g, &m);
            }
            kk = self.pairs[i];
            let (a, b) = unpack(kk);
            assert_eq!(pack(apply(p, &g, a), apply(p, &g, b)), x, "replay matches the stored run");
            let how = if actor(p, c2) == u { "both" } else { "first only" };
            out.push(line(format!("{} ({how})", describe_cmd(p, c2)), x));
        }
        (out, x)
    }
}

fn table_insert(table: &[AtomicU64], mask: usize, key: u64) -> Option<bool> {
    let mut h = (mix64(key) as usize) & mask;
    for _ in 0..=mask {
        match table[h].compare_exchange(EMPTY, key, Relaxed, Relaxed) {
            Ok(_) => return Some(true),
            Err(old) if old == key => return Some(false),
            Err(_) => h = (h + 1) & mask,
        }
    }
    None
}

/// Must match `mix64` in `gpu/pages.cu`.
pub fn mix64(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51afd7ed558ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ceb9fe1a85ec53);
    x ^ (x >> 33)
}

/// The pair search on CPU threads, with the same algorithm as the GPU: an open hash table
/// whose slots are claimed by compare-and-swap.
pub fn cpu_separation(p: &Params, u: u32, cap: usize, threads: usize) -> Result<PairRun, String> {
    p.fits()?;
    if p.bits() > 31 {
        return Err(format!("a pair needs 2 x {} bits; at most 31 per state", p.bits()));
    }
    let size = (2 * cap).next_power_of_two();
    let mask = size - 1;
    let table: Vec<AtomicU64> = (0..size).map(|_| AtomicU64::new(EMPTY)).collect();
    let all: Vec<AtomicU64> = (0..cap).map(|_| AtomicU64::new(0)).collect();
    let parent: Vec<AtomicU32> = (0..cap).map(|_| AtomicU32::new(0)).collect();
    let cmdv: Vec<AtomicU16> = (0..cap).map(|_| AtomicU16::new(0)).collect();
    let count = AtomicUsize::new(1);
    let overflow = AtomicBool::new(false);
    let violation = AtomicU32::new(u32::MAX);
    table_insert(&table, mask, pack(0, 0));
    let (mut lo, mut hi, mut levels) = (0usize, 1usize, 0u32);
    while lo < hi && violation.load(Relaxed) == u32::MAX {
        for c in 0..p.commands() {
            let chunk = (hi - lo).div_ceil(threads).max(1024);
            let (table, all, parent, cmdv, count, overflow, violation) =
                (&table, &all, &parent, &cmdv, &count, &overflow, &violation);
            std::thread::scope(|sc| {
                let mut start = lo;
                while start < hi {
                    let end = (start + chunk).min(hi);
                    sc.spawn(move || {
                        for i in start..end {
                            let Some(k2) = next_pair(p, u, all[i].load(Relaxed), c) else { continue };
                            match table_insert(table, mask, k2) {
                                Some(true) => {}
                                Some(false) => continue,
                                None => {
                                    overflow.store(true, Relaxed);
                                    continue;
                                }
                            }
                            let k = count.fetch_add(1, Relaxed);
                            if k >= cap {
                                overflow.store(true, Relaxed);
                                continue;
                            }
                            all[k].store(k2, Relaxed);
                            parent[k].store(i as u32, Relaxed);
                            cmdv[k].store(c as u16, Relaxed);
                            let (s2, t2) = unpack(k2);
                            if view(p, u, s2) != view(p, u, t2) {
                                violation.fetch_min(k as u32, Relaxed);
                            }
                        }
                    });
                    start = end;
                }
            });
        }
        levels += 1;
        if overflow.load(Relaxed) {
            break;
        }
        lo = hi;
        hi = count.load(Relaxed);
    }
    let n = count.load(Relaxed).min(cap);
    let v = violation.load(Relaxed);
    let status = if v != u32::MAX {
        Status::Violation(v)
    } else if overflow.load(Relaxed) {
        Status::Overflow
    } else {
        Status::Complete
    };
    Ok(PairRun {
        pairs: all.into_iter().take(n).map(|a| a.into_inner()).collect(),
        parent: parent.into_iter().take(n).map(|a| a.into_inner()).collect(),
        cmd: cmdv.into_iter().take(n).map(|a| a.into_inner()).collect(),
        levels,
        status,
    })
}

/// The small checker for pair certificates: sorted list and binary search, no hash table.
/// The start pair is included, no pair step leads out, and u sees the same in both runs.
pub fn certify_pairs(p: &Params, u: u32, pairs: &[u64], threads: usize) -> Result<(), String> {
    let mut set = pairs.to_vec();
    set.sort_unstable();
    set.dedup();
    let set = &set;
    let has = |k: u64| set.binary_search(&k).is_ok();
    if !has(pack(0, 0)) {
        return Err("the start pair is missing".into());
    }
    let chunk = set.len().div_ceil(threads.max(1)).max(1);
    std::thread::scope(|sc| {
        let handles: Vec<_> = set
            .chunks(chunk)
            .map(|part| {
                sc.spawn(move || {
                    for &k in part {
                        let (s, t) = unpack(k);
                        if view(p, u, s) != view(p, u, t) {
                            return Err(format!("pod {u} sees a difference in a pair of the certificate"));
                        }
                        if p.sym != 0 && canon_pair(p, u, k) != k {
                            return Err("a pair is not in standard form".into());
                        }
                        for c in 0..p.commands() {
                            if let Some(k2) = next_pair(p, u, k, c) {
                                if !has(k2) {
                                    return Err(format!("{} leads out of the set", describe_cmd(p, c)));
                                }
                            }
                        }
                    }
                    Ok(())
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("checker thread")).collect::<Result<Vec<()>, String>>().map(|_| ())
    })
}

impl crate::Domains for PackedPages {
    type Dom = u32;
    type View = Vec<u8>;
    fn domains(&self) -> Vec<u32> {
        (0..self.0.pods as u32).collect()
    }
    fn actor(&self, c: &u32) -> u32 {
        actor(&self.0, *c)
    }
    fn view(&self, s: &u32, d: u32) -> Vec<u8> {
        view(&self.0, d, *s)
    }
    fn may_flow(&self, from: u32, to: u32) -> bool {
        from == to
    }
}

// ---- Symmetry between pods and between the slots of a pod. ----
//
// A renaming g maps positions: g[k] = the real slot field at standard position k.
// The standard form sorts the slots of each pod, then the pods, both descending; for pairs,
// the observing pod keeps its place. Sorting gives one representative per group of states
// that differ only by renaming. `pc_canon` and `pc_canon_pair` in CUDA compute the same.

const MAXF: usize = 9;

fn identity() -> [u8; MAXF] {
    [0, 1, 2, 3, 4, 5, 6, 7, 8]
}

/// Renaming after renaming: first g, then m (as returned by the standard form).
fn compose(g: &[u8; MAXF], m: &[u8; MAXF]) -> [u8; MAXF] {
    let mut out = [0u8; MAXF];
    for k in 0..MAXF {
        out[k] = g[m[k] as usize];
    }
    out
}

fn fields_of(p: &Params, s: u32) -> [u8; MAXF] {
    let mut f = [0u8; MAXF];
    for i in 0..p.fields() {
        f[i as usize] = getf(s, 3 * i, 3) as u8;
    }
    f
}

fn with_fields(p: &Params, s: u32, f: &[u8; MAXF]) -> u32 {
    let mut t = s;
    for i in 0..p.fields() {
        t = putf(t, 3 * i, 3, f[i as usize] as u32);
    }
    t
}

/// The state seen through renaming g: standard position k goes to real position g[k].
pub fn apply(p: &Params, g: &[u8; MAXF], s: u32) -> u32 {
    let f = fields_of(p, s);
    let mut out = [0u8; MAXF];
    for k in 0..p.fields() as usize {
        out[g[k] as usize] = f[k];
    }
    with_fields(p, s, &out)
}

/// Sorts the slots within each pod, then the pods except `fixed`, all descending.
/// Returns the sorted keys and m: m[k] = the original position of the key now at k.
fn canon_keys(p: &Params, keys: &[u8; MAXF], fixed: Option<usize>) -> ([u8; MAXF], [u8; MAXF]) {
    let (np, ns) = (p.pods as usize, p.slots as usize);
    let mut idx = [[0u8; 3]; 3];
    for (q, row) in idx.iter_mut().enumerate().take(np) {
        for (j, cell) in row.iter_mut().enumerate().take(ns) {
            *cell = (q * ns + j) as u8;
        }
        for i in 1..ns {
            let mut j = i;
            while j > 0 && keys[row[j] as usize] > keys[row[j - 1] as usize] {
                row.swap(j, j - 1);
                j -= 1;
            }
        }
    }
    let tup = |q: usize| {
        let mut t = [0u8; 3];
        for j in 0..ns {
            t[j] = keys[idx[q][j] as usize];
        }
        t
    };
    let mut pod_at = [0usize, 1, 2];
    let movable: Vec<usize> = (0..np).filter(|&q| Some(q) != fixed).collect();
    for a in 1..movable.len() {
        let mut b = a;
        while b > 0 && tup(pod_at[movable[b]]) > tup(pod_at[movable[b - 1]]) {
            pod_at.swap(movable[b], movable[b - 1]);
            b -= 1;
        }
    }
    let (mut out, mut m) = ([0u8; MAXF], [0u8; MAXF]);
    for pos in 0..np {
        for j in 0..ns {
            let orig = idx[pod_at[pos]][j];
            out[pos * ns + j] = keys[orig as usize];
            m[pos * ns + j] = orig;
        }
    }
    (out, m)
}

/// The standard form of a state, and the renaming used.
pub fn canon_perm(p: &Params, s: u32) -> (u32, [u8; MAXF]) {
    let (out, m) = canon_keys(p, &fields_of(p, s), None);
    (with_fields(p, s, &out), m)
}

pub fn canon(p: &Params, s: u32) -> u32 {
    canon_perm(p, s).0
}

/// The standard form of a pair: one renaming for both runs, the observing pod stays.
pub fn canon_pair_perm(p: &Params, u: u32, key: u64) -> (u64, [u8; MAXF]) {
    let (s, t) = unpack(key);
    let (fs, ft) = (fields_of(p, s), fields_of(p, t));
    let mut keys = [0u8; MAXF];
    for i in 0..MAXF {
        keys[i] = fs[i] << 3 | ft[i];
    }
    let (out, m) = canon_keys(p, &keys, Some(u as usize));
    let (mut a, mut b) = ([0u8; MAXF], [0u8; MAXF]);
    for i in 0..MAXF {
        a[i] = out[i] >> 3;
        b[i] = out[i] & 7;
    }
    (pack(with_fields(p, s, &a), with_fields(p, t, &b)), m)
}

pub fn canon_pair(p: &Params, u: u32, key: u64) -> u64 {
    canon_pair_perm(p, u, key).0
}

/// One step, then the standard form if symmetry is on.
pub fn next(p: &Params, s: u32, c: u32) -> Option<u32> {
    let t = step(p, s, c)?;
    Some(if p.sym != 0 { canon(p, t) } else { t })
}

pub fn next_pair(p: &Params, u: u32, key: u64, c: u32) -> Option<u64> {
    let mut k = pair_step(p, u, key, c)?;
    if p.vcanon != 0 {
        let (a, b) = unpack(k);
        let (a, b) = canon_values(p, a, b);
        k = pack(a, b);
    }
    Some(if p.sym != 0 { canon_pair(p, u, k) } else { k })
}

fn factorial(n: u64) -> u64 {
    (1..=n).product()
}

/// Number of different orders of a list, counting equal entries once.
fn arrangements(items: &[u8]) -> u64 {
    let mut counts = [0u64; 64];
    for &x in items {
        counts[x as usize] += 1;
    }
    factorial(items.len() as u64) / counts.iter().map(|&c| factorial(c)).product::<u64>()
}

fn orbit(p: &Params, keys: &[u8; MAXF], fixed: Option<usize>) -> u64 {
    let (np, ns) = (p.pods as usize, p.slots as usize);
    let tuples: Vec<&[u8]> = (0..np).map(|q| &keys[q * ns..q * ns + ns]).collect();
    let mut total: u64 = tuples.iter().map(|t| arrangements(t)).product();
    let movable: Vec<&[u8]> = (0..np).filter(|&q| Some(q) != fixed).map(|q| tuples[q]).collect();
    let mut seen: Vec<(&[u8], u64)> = Vec::new();
    for t in &movable {
        match seen.iter_mut().find(|(x, _)| x == t) {
            Some((_, n)) => *n += 1,
            None => seen.push((t, 1)),
        }
    }
    total *= factorial(movable.len() as u64) / seen.iter().map(|&(_, n)| factorial(n)).product::<u64>();
    total
}

/// How many real states a standard form stands for.
pub fn orbit_size(p: &Params, s: u32) -> u64 {
    orbit(p, &fields_of(p, s), None)
}

/// How many real pairs a standard pair stands for.
pub fn orbit_size_pair(p: &Params, u: u32, key: u64) -> u64 {
    let (s, t) = unpack(key);
    let (fs, ft) = (fields_of(p, s), fields_of(p, t));
    let mut keys = [0u8; MAXF];
    for i in 0..MAXF {
        keys[i] = fs[i] << 3 | ft[i];
    }
    orbit(p, &keys, Some(u as usize))
}

fn rand(x: &mut u64) -> u64 {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}

/// A random renaming of pods and of the slots within each pod.
pub fn random_renaming(p: &Params, seed: &mut u64) -> [u8; MAXF] {
    let (np, ns) = (p.pods as usize, p.slots as usize);
    let mut pods: Vec<usize> = (0..np).collect();
    for i in (1..np).rev() {
        pods.swap(i, (rand(seed) % (i as u64 + 1)) as usize);
    }
    let mut g = identity();
    for q in 0..np {
        let mut slots: Vec<usize> = (0..ns).collect();
        for i in (1..ns).rev() {
            slots.swap(i, (rand(seed) % (i as u64 + 1)) as usize);
        }
        for j in 0..ns {
            g[q * ns + j] = (pods[q] * ns + slots[j]) as u8;
        }
    }
    g
}

/// Tests the symmetry assumption on samples: for random states from `states` and random
/// renamings g, every command commutes with g, the property does not depend on names,
/// and each pod sees the same after renaming. This is tested, not proven.
pub fn symmetry_test(p: &Params, states: &[u32], samples: usize, mut seed: u64) -> Result<usize, String> {
    let per = 2 + (1u32 << p.vbits);
    let ns = p.slots as usize;
    for _ in 0..samples {
        let s = states[(rand(&mut seed) % states.len() as u64) as usize];
        let g = random_renaming(p, &mut seed);
        let gs = apply(p, &g, s);
        if invariant(p, gs) != invariant(p, s) {
            return Err(format!("the property depends on names in {}", describe_state(p, s)));
        }
        for c in 0..p.commands() {
            let gc = g[(c / per) as usize] as u32 * per + c % per;
            if step(p, gs, gc) != step(p, s, c).map(|t| apply(p, &g, t)) {
                return Err(format!("{} does not commute with renaming in {}", describe_cmd(p, c), describe_state(p, s)));
            }
        }
        for u in 0..p.pods as usize {
            let gu = g[u * ns] as usize / ns;
            let (v, gv) = (view(p, u as u32, s), view(p, gu as u32, gs));
            for j in 0..ns {
                if gv[g[u * ns + j] as usize - gu * ns] != v[j] {
                    return Err(format!("what pod {u} sees depends on names"));
                }
            }
        }
    }
    Ok(samples)
}

// ---- The class graph: values replaced by classes. ----
//
// With 1 bit per value, the packed model is the class graph of the same model with any
// values: bit 0 = Zero, bit 1 = Nonzero (proven in isabelle/PageClasses.thy, theorem `edge`).
// With 0 bits there is one class, "any value", too coarse for "free pages hold 0".

/// Replays a path of the class graph in a model with real values (`concrete`, 2 or more
/// bits), writing 1 for the class Nonzero or "any". Returns the real states, or None if a
/// step is not possible.
pub fn replay_classes(abs: &Params, concrete: &Params, cmds: &[u32]) -> Option<Vec<u32>> {
    let mut s = 0u32;
    let mut out = vec![s];
    for &c in cmds {
        s = step(concrete, s, concrete_cmd(abs, concrete, c))?;
        out.push(s);
    }
    Some(out)
}

/// The real command for a command of the class graph: Write(Zero) writes 0, Write(Nonzero)
/// and Write(any) write 1.
pub fn concrete_cmd(abs: &Params, concrete: &Params, c: u32) -> u32 {
    let (pa, pc) = (2 + (1u32 << abs.vbits), 2 + (1u32 << concrete.vbits));
    let (f, r) = (c / pa, c % pa);
    f * pc + if r < 2 { r } else if abs.vbits > 0 && r == 2 { 2 } else { 3 }
}

/// Renames the values of both runs in order of first appearance (run 1 pages, then run 2
/// pages); 0 stays 0. Must match `pc_canon_values` in CUDA and `canon` in
/// isabelle/PairClasses.thy.
pub fn canon_values(p: &Params, s: u32, t: u32) -> (u32, u32) {
    let (vb, d) = (p.vbits as u32, 3 * p.fields());
    let mut map = [0u32; 16];
    let mut next = 1;
    let mut out = [s, t];
    for st in out.iter_mut() {
        for m in 0..p.pages as u32 {
            let v = getf(*st, d + m * vb, vb);
            if v != 0 {
                if map[v as usize] == 0 {
                    map[v as usize] = next;
                    next += 1;
                }
                *st = putf(*st, d + m * vb, vb, map[v as usize]);
            }
        }
    }
    (out[0], out[1])
}
