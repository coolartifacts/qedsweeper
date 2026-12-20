//! Real code: the VMID allocator of Linux KVM on arm64 (`arch/arm64/kvm/vmid.c`) and its
//! callers in `arch/arm64/kvm/arm.c`, before and after commit fa808ed4e199 ("KVM: arm64:
//! Ensure a VMID is allocated before programming VTTBR_EL2", February 2025).
//!
//! Each VM has a VMID (`kvm_vmid->id`): a generation and an index. The hardware tags TLB
//! entries with the index only. Physical CPUs run vCPU threads; a thread is loaded on a CPU
//! (`vcpu_load`), may be preempted (`vcpu_put` -> `kvm_arm_vmid_clear_active`), and enters
//! the guest with the VMID in VTTBR_EL2. When the indexes run out, the allocator starts a
//! new generation (rollover): it keeps the VMIDs active on each CPU (`active_vmids`,
//! `reserved_vmids`) and flushes all TLBs.
//!
//! The model follows the code step by step. Each atomic access (`atomic64_read`,
//! `atomic64_cmpxchg_relaxed`, `atomic64_xchg_relaxed`, `atomic64_set`) is one step, so
//! the lock-free fast path of `kvm_arm_vmid_update` interleaves with the locked slow path
//! and with rollover on the other CPU. Code under `cpu_vmid_lock` that only the lock holder
//! touches (the bitmap, `cur_idx`, `reserved_vmids`) is merged into the neighbouring step.
//! Memory is sequentially consistent: the model does not cover the weaker ordering of the
//! `_relaxed` atomics.
//!
//! Generations are only compared with each other, and a rollover makes one that is greater,
//! so different from every one in use. The model keeps them as labels: 0 (the VMID 0),
//! 1 (the first generation, also in `VMID_ACTIVE_INVALID`), and others renamed in order of
//! appearance after every step. A rollover takes a label not in use. So the state space is
//! finite and the result holds for any number of rollovers.
//!
//! Properties, recorded when a guest runs (enters, or fills its TLB) on a CPU:
//! * `zero`: the guest runs with VMID index 0, which is reserved and never allocated;
//! * `stale`: the CPU's TLB holds entries with the same index from another VM, so the guest
//!   could use another VM's translations (the isolation property);
//! * `shared`: another CPU runs a different VM with the same index at the same time.
//! And for the allocator: two VMs never hold the same VMID in the current generation.

use crate::Model;

pub const NCPU: usize = 2;
/// Indexes 0..NIDX (2 VMID bits); index 0 is reserved.
pub const NIDX: u8 = 4;
/// The VM of each vCPU thread: VM 0 has two vCPUs (the race needs two).
pub const VCPU_VM: [u8; 5] = [0, 0, 1, 2, 3];
pub const NVM: usize = 4;
const NT: usize = VCPU_VM.len();

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Vmid {
    pub g: u8,
    pub i: u8,
}
const ZERO: Vmid = Vmid { g: 0, i: 0 };
const INVALID: Vmid = Vmid { g: 1, i: 0 };

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Pc {
    /// Not loaded on a CPU.
    Off,
    /// Loaded, preemptible, at the top of the run loop.
    Loaded,
    /// `kvm_arm_vmid_update`: read `kvm_vmid->id`.
    ReadId,
    /// Read `active_vmids` of this CPU.
    ReadActive,
    /// `old_active_vmid != 0 && vmid_gen_match(vmid)`: reads the generation.
    Check,
    /// `atomic64_cmpxchg_relaxed(active, old, vmid)`.
    Cmpxchg,
    /// Waits for `cpu_vmid_lock`.
    Lock,
    /// Under the lock: read the id again and check its generation.
    Reread,
    /// `new_vmid`: reserved, old index or a free index; or start a rollover.
    NewVmid,
    /// Rollover: `vmid_generation` += 1.
    RollGen,
    /// Rollover: `flush_context`, the xchg of `active_vmids` of each CPU; the mask holds the
    /// CPUs done. The code visits them in order; the model allows any order, which includes it.
    RollFlush(u8),
    /// Rollover: broadcast TLB flush, then allocate.
    RollTlbi,
    /// `atomic64_set(active_vmids, vmid)` and unlock.
    SetActive,
    /// After the update: load VTTBR_EL2 from `kvm_vmid->id` (before the fix: only if updated).
    LoadVttbr,
    /// In the guest.
    Guest,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Thr {
    pub cpu: Option<u8>,
    pub pc: Pc,
    /// Local `vmid`.
    pub v: Vmid,
    /// Local `old_active_vmid`.
    pub old: Vmid,
    pub updated: bool,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct St {
    pub gen: u8,
    pub id: [Vmid; NVM],
    pub active: [Vmid; NCPU],
    pub reserved: [Vmid; NCPU],
    pub map: u8,
    pub cur_idx: u8,
    pub lock: bool,
    pub vttbr: [Vmid; NCPU],
    /// TLB of each CPU: bit (index * NVM + vm).
    pub tlb: [u16; NCPU],
    pub t: [Thr; NT],
    pub zero: bool,
    pub stale: bool,
    pub shared: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum Cmd {
    /// The scheduler loads thread t on CPU c (`vcpu_load`).
    SchedIn(u8, u8),
    /// The scheduler preempts thread t (`vcpu_put`), only where the code is preemptible.
    Preempt(u8),
    /// Thread t takes its next step.
    Next(u8),
    /// The guest of thread t fills its CPU's TLB.
    Fill(u8),
    /// Rollover by thread t: `flush_context` handles CPU k next.
    Flush(u8, u8),
}

#[derive(Clone, Copy, Debug)]
pub struct Vmids {
    /// After commit fa808ed4e199: update in `vcpu_load`, before VTTBR is loaded.
    pub fixed: bool,
    /// The fast path checks `old_active_vmid != 0` (the comment: "explicitly check here").
    pub check_old_nonzero: bool,
    /// Keep one standard form per group of states that differ only by names of VMs and CPUs.
    pub sym: bool,
    /// Rollover flushes all TLBs (`__kvm_flush_vm_context`).
    pub tlbi_on_rollover: bool,
    /// `flush_context` keeps the VMID of CPUs whose active VMID was cleared to 0.
    pub keep_reserved: bool,
}

impl Vmids {
    pub fn fixed() -> Self {
        Vmids { fixed: true, sym: true, check_old_nonzero: true, tlbi_on_rollover: true, keep_reserved: true }
    }
    pub fn before_fix() -> Self {
        Vmids { fixed: false, ..Self::fixed() }
    }

    /// Isolation: no guest ever runs with VMID 0 or with another VM's TLB entries.
    pub fn isolated(s: &St) -> bool {
        !s.zero && !s.stale
    }
    /// No two VMs run at the same time with the same index.
    pub fn not_shared(s: &St) -> bool {
        !s.shared
    }
    /// The allocator never gives the same VMID of the current generation to two VMs.
    pub fn unique(s: &St) -> bool {
        (0..NVM).all(|a| (0..a).all(|b| !(s.id[a] == s.id[b] && s.id[a].g == s.gen)))
    }
}

impl Vmids {
    /// Describes a step that breaks isolation, to group the counterexamples: what broke, at
    /// which step, and with which VMID the guest ran. Uses the state before the step, whose
    /// thread and CPU numbers are the ones the command names.
    pub fn kind(&self, b: &St, cmd: &Cmd, a: &St) -> String {
        let (t, step) = match *cmd {
            Cmd::Fill(t) => (t as usize, "the guest fills its TLB"),
            Cmd::Next(t) => match b.t[t as usize].pc {
                Pc::Loaded => (t as usize, "the vCPU enters the guest"),
                Pc::LoadVttbr if b.t[t as usize].updated => (t as usize, "the vCPU reloads VTTBR, then enters the guest"),
                Pc::LoadVttbr => (t as usize, "the vCPU enters the guest without reloading VTTBR (fast path)"),
                _ => (t as usize, "another step"),
            },
            _ => return format!("{cmd:?}"),
        };
        let c = b.t[t].cpu.unwrap() as usize;
        let vm = VCPU_VM[t] as usize;
        let reload = matches!(*cmd, Cmd::Next(_)) && b.t[t].pc == Pc::LoadVttbr && (self.fixed || b.t[t].updated);
        let v = if reload { b.id[vm] } else { b.vttbr[c] };
        let with = if v.i == 0 {
            "VMID 0, loaded before one was allocated"
        } else if v == b.id[vm] && v.g == b.gen {
            "its current VMID"
        } else if v == b.id[vm] {
            "its VMID of an older generation"
        } else {
            "a VMID it no longer holds"
        };
        let mut what = Vec::new();
        if a.zero && !b.zero {
            what.push("runs with VMID 0");
        }
        if a.stale && !b.stale {
            what.push("meets another VM's TLB entries for its index");
        }
        format!("{}: {step}, with {with}", what.join(" and "))
    }
}

fn bit(i: u8, vm: u8) -> u16 {
    1 << (i as usize * NVM + vm as usize)
}

/// Symmetry: VMs 1..NVM-1 have one vCPU each and are interchangeable, and so are the CPUs
/// (the flush may visit them in any order, so no step depends on a CPU's number).
/// The state kept is the smallest of the equivalent ones, each with its generations renamed.
pub fn canon(s: St) -> St {
    let s = dead(s);
    let perms: [[u8; 3]; 6] = [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]];
    let mut best: Option<St> = None;
    for p in perms.iter() {
        for swap in [false, true] {
            let c = canon_gen(permute(&s, p, swap));
            if best.as_ref().map_or(true, |b| c < *b) {
                best = Some(c);
            }
        }
    }
    best.unwrap()
}

impl Vmids {
    /// The form in which states are kept: without `sym`, only dead values are reset and
    /// generations renamed.
    pub fn canon(&self, s: St) -> St {
        if self.sym { canon(s) } else { canon_gen(dead(s)) }
    }
}

/// How many states without symmetry a standard form stands for.
pub fn orbit_size(s: &St) -> u64 {
    let perms: [[u8; 3]; 6] = [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]];
    let mut forms: Vec<St> = Vec::with_capacity(12);
    for p in perms.iter() {
        for swap in [false, true] {
            let c = canon_gen(permute(s, p, swap));
            if !forms.contains(&c) {
                forms.push(c);
            }
        }
    }
    forms.len() as u64
}

/// Values the code can no longer read are reset, so that states differing only in them are
/// one state: a thread's local `vmid` outside the steps that read it, `old_active_vmid` after
/// the cmpxchg, `updated` outside the slow path, and the VTTBR of a CPU with no vCPU loaded
/// (every load writes it before a guest runs).
fn dead(mut s: St) -> St {
    for t in s.t.iter_mut() {
        if !matches!(t.pc, Pc::ReadActive | Pc::Check | Pc::Cmpxchg | Pc::SetActive) {
            t.v = ZERO;
        }
        if !matches!(t.pc, Pc::Check | Pc::Cmpxchg) {
            t.old = ZERO;
        }
        if !matches!(t.pc, Pc::NewVmid | Pc::RollGen | Pc::RollFlush(_) | Pc::RollTlbi | Pc::SetActive | Pc::LoadVttbr) {
            t.updated = false;
        }
    }
    for c in 0..NCPU {
        if !s.t.iter().any(|t| t.cpu == Some(c as u8)) {
            s.vttbr[c] = ZERO;
        }
    }
    s
}

/// VM v (1..3) becomes VM p[v-1]; with `swap`, CPU 0 and CPU 1 change places.
fn permute(s: &St, p: &[u8; 3], swap: bool) -> St {
    let vm = |v: u8| if v == 0 { 0 } else { p[v as usize - 1] };
    let cpu = |c: usize| if swap { NCPU - 1 - c } else { c };
    let mut r = s.clone();
    for v in 0..NVM {
        r.id[vm(v as u8) as usize] = s.id[v];
    }
    for c in 0..NCPU {
        r.active[cpu(c)] = s.active[c];
        r.reserved[cpu(c)] = s.reserved[c];
        r.vttbr[cpu(c)] = s.vttbr[c];
        let mut t = 0u16;
        for i in 0..NIDX {
            for v in 0..NVM as u8 {
                if s.tlb[c] & bit(i, v) != 0 {
                    t |= bit(i, vm(v));
                }
            }
        }
        r.tlb[cpu(c)] = t;
    }
    // Thread 0 and 1 are VM 0; thread v+1 is VM v.
    for t in 0..NT {
        let nt = if t < 2 { t } else { vm(VCPU_VM[t]) as usize + 1 };
        let mut x = s.t[t];
        x.cpu = x.cpu.map(|c| cpu(c as usize) as u8);
        if let Pc::RollFlush(m) = x.pc {
            x.pc = Pc::RollFlush((0..NCPU).filter(|&k| m & (1 << k) != 0).fold(0, |a, k| a | 1 << cpu(k)));
        }
        r.t[nt] = x;
    }
    r
}

/// Renames generations ≥ 2 in order of first appearance; a rollover's fresh label is 255.
fn canon_gen(mut s: St) -> St {
    let mut map = [0u8; 256];
    map[0] = 0;
    map[1] = 1;
    let mut next = 2u8;
    let mut seen = [false; 256];
    seen[0] = true;
    seen[1] = true;
    let mut f = |g: &mut u8| {
        if !seen[*g as usize] {
            seen[*g as usize] = true;
            map[*g as usize] = next;
            next += 1;
        }
        *g = map[*g as usize];
    };
    f(&mut s.gen);
    for v in s.id.iter_mut() {
        f(&mut v.g);
    }
    for v in s.active.iter_mut().chain(s.reserved.iter_mut()).chain(s.vttbr.iter_mut()) {
        f(&mut v.g);
    }
    for t in s.t.iter_mut() {
        f(&mut t.v.g);
        f(&mut t.old.g);
    }
    s
}

impl Vmids {
    /// Under the lock: allocate an index for VM `vm` (the end of `new_vmid`).
    fn alloc_from(&self, s: &mut St, vm: usize, from: u8) -> Option<Vmid> {
        let i = (from..NIDX).find(|&i| s.map & (1 << i) == 0)?;
        s.map |= 1 << i;
        s.cur_idx = i;
        let v = Vmid { g: s.gen, i };
        s.id[vm] = v;
        Some(v)
    }

    /// The guest of thread t runs on its CPU: check, then fill the TLB.
    fn run_guest(&self, s: &mut St, t: usize) {
        let c = s.t[t].cpu.unwrap() as usize;
        let vm = VCPU_VM[t];
        let i = s.vttbr[c].i;
        if i == 0 {
            s.zero = true;
        }
        if (0..NVM as u8).any(|b| b != vm && s.tlb[c] & bit(i, b) != 0) {
            s.stale = true;
        }
        s.tlb[c] |= bit(i, vm);
    }
}

impl Model for Vmids {
    type State = St;
    type Cmd = Cmd;

    fn init(&self) -> Vec<St> {
        let t = Thr { cpu: None, pc: Pc::Off, v: ZERO, old: ZERO, updated: false };
        // vmid_generation = VMID_FIRST_VERSION; per-CPU variables start at 0; the bitmap is empty.
        vec![St {
            gen: 1,
            id: [ZERO; NVM],
            active: [ZERO; NCPU],
            reserved: [ZERO; NCPU],
            map: 0,
            cur_idx: 1,
            lock: false,
            vttbr: [ZERO; NCPU],
            tlb: [0; NCPU],
            t: [t; NT],
            zero: false,
            stale: false,
            shared: false,
        }]
    }

    fn commands(&self) -> Vec<Cmd> {
        let mut v = Vec::new();
        for t in 0..NT as u8 {
            for c in 0..NCPU as u8 {
                v.push(Cmd::SchedIn(t, c));
            }
            v.push(Cmd::Preempt(t));
            v.push(Cmd::Next(t));
            v.push(Cmd::Fill(t));
            for k in 0..NCPU as u8 {
                v.push(Cmd::Flush(t, k));
            }
        }
        v
    }

    fn step(&self, s0: &St, cmd: &Cmd) -> Option<St> {
        let mut s = s0.clone();
        match *cmd {
            Cmd::SchedIn(t, c) => {
                let t = t as usize;
                if s.t[t].pc != Pc::Off || s.t.iter().any(|x| x.cpu == Some(c)) {
                    return None;
                }
                s.t[t].cpu = Some(c);
                if self.fixed {
                    // kvm_arch_vcpu_load: kvm_arm_vmid_update, then VTTBR (VHE loads it eagerly).
                    s.t[t].pc = Pc::ReadId;
                } else {
                    // Before the fix: VHE loads VTTBR from the id as it is now.
                    let vm = VCPU_VM[t] as usize;
                    s.vttbr[c as usize] = s.id[vm];
                    s.t[t].pc = Pc::Loaded;
                }
            }
            Cmd::Preempt(t) => {
                let t = t as usize;
                if s.t[t].pc != Pc::Loaded {
                    return None;
                }
                let c = s.t[t].cpu.unwrap() as usize;
                s.active[c] = INVALID; // kvm_arm_vmid_clear_active
                s.t[t] = Thr { cpu: None, pc: Pc::Off, v: ZERO, old: ZERO, updated: false };
            }
            Cmd::Fill(t) => {
                let t = t as usize;
                if s.t[t].pc != Pc::Guest {
                    return None;
                }
                self.run_guest(&mut s, t);
            }
            Cmd::Flush(t, k) => {
                let t = t as usize;
                let k = k as usize;
                let done = match s.t[t].pc {
                    Pc::RollFlush(m) if m & (1 << k) == 0 => m | 1 << k,
                    _ => return None,
                };
                let mut x = s.active[k];
                s.active[k] = ZERO;
                if x == ZERO && self.keep_reserved {
                    x = s.reserved[k];
                }
                s.map |= 1 << x.i;
                s.reserved[k] = x;
                s.t[t].pc = if done == (1 << NCPU) - 1 { Pc::RollTlbi } else { Pc::RollFlush(done) };
            }
            Cmd::Next(t) => {
                let t = t as usize;
                let vm = VCPU_VM[t] as usize;
                let c = s.t[t].cpu? as usize;
                let th = s.t[t];
                match th.pc {
                    Pc::Off => return None,
                    Pc::Loaded => {
                        if self.fixed {
                            // The run loop enters the guest; the VMID was handled in vcpu_load.
                            s.t[t].pc = Pc::Guest;
                            if (0..NT).any(|u| {
                                u != t && s.t[u].pc == Pc::Guest && VCPU_VM[u] as usize != vm
                                    && s.vttbr[s.t[u].cpu.unwrap() as usize].i == s.vttbr[c].i
                            }) {
                                s.shared = true;
                            }
                            self.run_guest(&mut s, t);
                        } else {
                            // preempt_disable(); kvm_arm_vmid_update(...)
                            s.t[t].pc = Pc::ReadId;
                        }
                    }
                    Pc::ReadId => {
                        s.t[t].v = s.id[vm];
                        s.t[t].updated = false;
                        s.t[t].pc = Pc::ReadActive;
                    }
                    Pc::ReadActive => {
                        s.t[t].old = s.active[c];
                        s.t[t].pc = Pc::Check;
                    }
                    Pc::Check => {
                        let ok_old = !self.check_old_nonzero || th.old != ZERO;
                        s.t[t].pc = if ok_old && th.v.g == s.gen { Pc::Cmpxchg } else { Pc::Lock };
                    }
                    Pc::Cmpxchg => {
                        let prev = s.active[c];
                        if prev == th.old {
                            s.active[c] = th.v;
                        }
                        s.t[t].pc = if prev != ZERO { Pc::LoadVttbr } else { Pc::Lock };
                    }
                    Pc::Lock => {
                        if s.lock {
                            return None;
                        }
                        s.lock = true;
                        s.t[t].pc = Pc::Reread;
                    }
                    Pc::Reread => {
                        s.t[t].v = s.id[vm];
                        s.t[t].pc = if s.id[vm].g == s.gen { Pc::SetActive } else { Pc::NewVmid };
                    }
                    Pc::NewVmid => {
                        s.t[t].updated = true;
                        let v = s.id[vm];
                        if v != ZERO {
                            let nv = Vmid { g: s.gen, i: v.i };
                            // check_update_reserved_vmid
                            let mut hit = false;
                            for k in 0..NCPU {
                                if s.reserved[k] == v {
                                    hit = true;
                                    s.reserved[k] = nv;
                                }
                            }
                            if hit || s.map & (1 << v.i) == 0 {
                                s.map |= 1 << v.i;
                                s.id[vm] = nv;
                                s.t[t].v = nv;
                                s.t[t].pc = Pc::SetActive;
                                return Some(self.canon(s));
                            }
                        }
                        let from = s.cur_idx;
                        match self.alloc_from(&mut s, vm, from) {
                            Some(nv) => {
                                s.t[t].v = nv;
                                s.t[t].pc = Pc::SetActive;
                            }
                            None => s.t[t].pc = Pc::RollGen,
                        }
                    }
                    Pc::RollGen => {
                        s.gen = 255; // a fresh generation, renamed by canon
                        s.map = 0; // bitmap_zero (only the lock holder uses the bitmap)
                        s.t[t].pc = Pc::RollFlush(0);
                    }
                    Pc::RollFlush(_) => return None, // see Cmd::Flush
                    Pc::RollTlbi => {
                        if self.tlbi_on_rollover {
                            s.tlb = [0; NCPU];
                        }
                        let nv = self.alloc_from(&mut s, vm, 1).expect("more VMIDs than CPUs");
                        s.t[t].v = nv;
                        s.t[t].pc = Pc::SetActive;
                    }
                    Pc::SetActive => {
                        s.active[c] = th.v;
                        s.lock = false;
                        s.t[t].pc = Pc::LoadVttbr;
                    }
                    Pc::LoadVttbr => {
                        if self.fixed || th.updated {
                            s.vttbr[c] = s.id[vm]; // __load_stage2 reads mmu->vmid
                        }
                        if self.fixed {
                            s.t[t].pc = Pc::Loaded;
                        } else {
                            // local_irq_disable(); enter the guest.
                            s.t[t].pc = Pc::Guest;
                            if (0..NT).any(|u| {
                                u != t && s.t[u].pc == Pc::Guest && VCPU_VM[u] as usize != vm
                                    && s.vttbr[s.t[u].cpu.unwrap() as usize].i == s.vttbr[c].i
                            }) {
                                s.shared = true;
                            }
                            self.run_guest(&mut s, t);
                        }
                    }
                    Pc::Guest => {
                        // Guest exit; preempt_enable() at the end of the loop.
                        s.t[t].pc = Pc::Loaded;
                    }
                }
            }
        }
        Some(self.canon(s))
    }
}

// ---- Packed form, shared with the GPU search (gpu/vmid.cu must use the same layout) ----

/// Number of bits of a packed state (four 64-bit words).
pub const PACKED_BITS: u32 = 206;
/// Generation labels must fit in 4 bits.
pub const MAX_GEN: u8 = 15;

fn pc_code(pc: Pc) -> u64 {
    match pc {
        Pc::Off => 0,
        Pc::Loaded => 1,
        Pc::ReadId => 2,
        Pc::ReadActive => 3,
        Pc::Check => 4,
        Pc::Cmpxchg => 5,
        Pc::Lock => 6,
        Pc::Reread => 7,
        Pc::NewVmid => 8,
        Pc::RollGen => 9,
        Pc::RollFlush(m) => 10 + m as u64,
        Pc::RollTlbi => 14,
        Pc::SetActive => 15,
        Pc::LoadVttbr => 16,
        Pc::Guest => 17,
    }
}

fn pc_of(x: u64) -> Pc {
    match x {
        0 => Pc::Off,
        1 => Pc::Loaded,
        2 => Pc::ReadId,
        3 => Pc::ReadActive,
        4 => Pc::Check,
        5 => Pc::Cmpxchg,
        6 => Pc::Lock,
        7 => Pc::Reread,
        8 => Pc::NewVmid,
        9 => Pc::RollGen,
        10..=13 => Pc::RollFlush((x - 10) as u8),
        14 => Pc::RollTlbi,
        15 => Pc::SetActive,
        16 => Pc::LoadVttbr,
        17 => Pc::Guest,
        _ => panic!("bad pc code {x}"),
    }
}

struct Bits {
    w: [u64; 4],
    off: u32,
}

impl Bits {
    fn put(&mut self, n: u32, v: u64) {
        assert!(v < (1 << n), "value {v} does not fit in {n} bits");
        for b in 0..n {
            if v >> b & 1 == 1 {
                let o = self.off + b;
                self.w[(o / 64) as usize] |= 1 << (o % 64);
            }
        }
        self.off += n;
    }
    fn get(&mut self, n: u32) -> u64 {
        let mut v = 0;
        for b in 0..n {
            let o = self.off + b;
            v |= (self.w[(o / 64) as usize] >> (o % 64) & 1) << b;
        }
        self.off += n;
        v
    }
    fn put_vmid(&mut self, v: Vmid) {
        self.put(4, v.g as u64);
        self.put(2, v.i as u64);
    }
    fn get_vmid(&mut self) -> Vmid {
        let g = self.get(4) as u8;
        Vmid { g, i: self.get(2) as u8 }
    }
}

/// Packs a state into four words. Layout, from bit 0: gen (4); id, active, reserved, vttbr
/// (each VMID: generation 4, index 2); map (4), cur_idx (2), lock (1); tlb (16 per CPU);
/// per thread: CPU (2: 0 none, 1 + cpu), pc (5), updated (1), v, old; then zero, stale, shared.
pub fn pack(s: &St) -> [u64; 4] {
    let mut b = Bits { w: [0; 4], off: 0 };
    b.put(4, s.gen as u64);
    for v in s.id.iter().chain(&s.active).chain(&s.reserved).chain(&s.vttbr) {
        b.put_vmid(*v);
    }
    b.put(4, s.map as u64);
    b.put(2, s.cur_idx as u64);
    b.put(1, s.lock as u64);
    for t in &s.tlb {
        b.put(16, *t as u64);
    }
    for t in &s.t {
        b.put(2, t.cpu.map_or(0, |c| c as u64 + 1));
        b.put(5, pc_code(t.pc));
        b.put(1, t.updated as u64);
        b.put_vmid(t.v);
        b.put_vmid(t.old);
    }
    b.put(1, s.zero as u64);
    b.put(1, s.stale as u64);
    b.put(1, s.shared as u64);
    assert_eq!(b.off, PACKED_BITS);
    b.w
}

pub fn unpack(w: &[u64; 4]) -> St {
    let mut b = Bits { w: *w, off: 0 };
    let gen = b.get(4) as u8;
    let mut v = [ZERO; 10];
    for x in v.iter_mut() {
        *x = b.get_vmid();
    }
    let map = b.get(4) as u8;
    let cur_idx = b.get(2) as u8;
    let lock = b.get(1) == 1;
    let tlb = [b.get(16) as u16, b.get(16) as u16];
    let mut t = [Thr { cpu: None, pc: Pc::Off, v: ZERO, old: ZERO, updated: false }; NT];
    for x in t.iter_mut() {
        let c = b.get(2);
        x.cpu = if c == 0 { None } else { Some(c as u8 - 1) };
        x.pc = pc_of(b.get(5));
        x.updated = b.get(1) == 1;
        x.v = b.get_vmid();
        x.old = b.get_vmid();
    }
    let zero = b.get(1) == 1;
    let stale = b.get(1) == 1;
    let shared = b.get(1) == 1;
    St {
        gen,
        id: [v[0], v[1], v[2], v[3]],
        active: [v[4], v[5]],
        reserved: [v[6], v[7]],
        vttbr: [v[8], v[9]],
        map,
        cur_idx,
        lock,
        tlb,
        t,
        zero,
        stale,
        shared,
    }
}
