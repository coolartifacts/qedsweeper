//! Certificates for the checkers generated from `isabelle/models` (`Checks.thy`).
//!
//! Each state is written as a list of digits (each below 256), in the order the model's
//! `enc` in Isabelle uses, and the list as one hexadecimal integer (first digit lowest). This
//! code is not trusted: if it writes a state wrongly, the checker cannot read it back to the
//! same state and rejects the list.

use crate::models::{dma, dynvm, dynvm_slot, groups, irq, joining, lifecycle, proxy, sriov, vmid, vtimer};
use crate::{explore, Limits, Model};
use std::fmt::Write;

pub trait Digits: Model {
    fn digits(&self, s: &Self::State, d: &mut Vec<u8>);

    /// The digits without leading zeros (the highest digits are last).
    fn key(&self, s: &Self::State) -> Vec<u8> {
        let mut d = Vec::new();
        self.digits(s, &mut d);
        while d.last() == Some(&0) {
            d.pop();
        }
        d
    }
}

/// The digits as one integer in hexadecimal, first digit lowest, without leading zeros.
pub fn hex(d: &[u8]) -> String {
    let mut out = String::new();
    for (n, b) in d.iter().rev().skip_while(|b| **b == 0).enumerate() {
        if n == 0 {
            write!(out, "{b:x}").unwrap();
        } else {
            write!(out, "{b:02x}").unwrap();
        }
    }
    if out.is_empty() {
        out.push('0');
    }
    out
}

/// Writes all reachable states of `m` to `path` as keys (one, or two for pairs of runs), one
/// line each, sorted as the checker expects: by the first key, then the second, each in numeric
/// order. Keys are written as they come and sorted on disk by `sort`, so that the list is never
/// held in memory twice. Returns the number of states.
pub fn write_keys<M: Model>(m: &M, lim: &Limits, key: impl Fn(&M::State) -> Vec<Vec<u8>>, path: &str) -> Result<usize, String> {
    use std::io::Write as _;
    let r = explore(m, lim);
    if !r.complete {
        return Err(format!("search stopped: {}", r.stop.unwrap_or_default()));
    }
    let n = r.states.len();
    let tmp = format!("{path}.unsorted");
    let mut w = std::io::BufWriter::new(std::fs::File::create(&tmp).map_err(|e| e.to_string())?);
    let mut width = 1;
    for s in &r.states {
        let ks: Vec<String> = key(s).iter().map(|k| hex(k)).collect();
        width = ks.len();
        let line: Vec<String> = ks.iter().map(|k| format!("{} {k}", k.len())).collect();
        writeln!(w, "{}", line.join(" ")).map_err(|e| e.to_string())?;
    }
    drop(w);
    drop(r);
    // Numeric order of hexadecimal numbers without leading zeros: by length, then by text.
    let keys = if width == 1 { "-k1,1n -k2,2" } else { "-k1,1n -k2,2 -k3,3n -k4,4" };
    let cols = if width == 1 { "{print $2}" } else { "{print $2, $4}" };
    let cmd = format!("LC_ALL=C sort -S 1G {keys} '{tmp}' | awk '{cols}' > '{path}' && rm '{tmp}'");
    let ok = std::process::Command::new("sh").args(["-c", &cmd]).status().map_err(|e| e.to_string())?.success();
    if !ok {
        return Err("sort failed".into());
    }
    Ok(n)
}

pub fn b(x: bool) -> u8 {
    x as u8
}

pub fn opt<T>(x: &Option<T>, f: impl Fn(&T) -> u8) -> u8 {
    match x {
        None => 0,
        Some(v) => f(v) + 1,
    }
}

impl Digits for vtimer::VTimer {
    fn digits(&self, s: &vtimer::State, d: &mut Vec<u8>) {
        d.push(s.running as u8);
        d.extend(s.armed.map(b));
        d.push(s.loaded as u8);
        d.extend(s.fault.map(b));
    }
}

impl Digits for dma::Dma {
    fn digits(&self, s: &dma::State, d: &mut Vec<u8>) {
        d.extend([s.pod_page, s.driver_page]);
    }
}

fn vcpu(v: &irq::Vcpu, d: &mut Vec<u8>) {
    d.extend([v.timer, b(v.masked), b(v.lr)]);
}

impl Digits for irq::Irq {
    fn digits(&self, s: &irq::State, d: &mut Vec<u8>) {
        d.push(s.running as u8);
        vcpu(&s.hw, d);
        s.saved.iter().for_each(|v| vcpu(v, d));
        d.extend(s.vmm_event.map(b));
        d.extend([b(s.dev_pending), b(s.dev_note)]);
        d.extend(s.interrupted.map(b));
    }
}

impl Digits for lifecycle::Lifecycle {
    fn digits(&self, s: &lifecycle::State, d: &mut Vec<u8>) {
        use lifecycle::Op;
        match s.obj {
            None => d.extend([0; 4]),
            Some(o) => d.extend([1, o.owner, b(o.live), o.ver]),
        }
        for a in &s.signed {
            match a {
                None => d.extend([0; 5]),
                Some(a) => {
                    let op = match a.op {
                        Op::Create => 0,
                        Op::Update => 1,
                        Op::Delete => 2,
                        Op::Exec(i) => 3 + i,
                    };
                    d.extend([1, a.signer, op, a.ver, a.run]);
                }
            }
        }
        d.push(s.used);
        for p in &s.inst {
            match p {
                None => d.extend([0; 5]),
                Some(p) => d.extend([1, p.ver, b(p.retired), p.node, b(p.crashed)]),
            }
        }
        d.extend(s.running);
        d.extend(s.started);
        d.extend(s.delivered);
        for c in &s.check {
            match c {
                None => d.extend([0; 4]),
                Some(c) => d.extend([1, c.inst, b(c.ok), b(c.truth)]),
            }
        }
        d.extend(s.cache);
        d.extend(s.accepted);
        d.extend(s.deliveries);
        d.extend(s.starts);
        d.extend([s.was_deleted, s.bad_key, s.bad_o5, s.bad_uncommitted, s.bad_run, s.late_start].map(b));
    }
}

impl Digits for joining::Joining {
    fn digits(&self, s: &joining::State, d: &mut Vec<u8>) {
        use joining::Op;
        d.extend([b(s.pod_live), b(s.res_live)]);
        for a in &s.approvals {
            match a {
                None => d.extend([0; 3]),
                Some(a) => d.extend([1, a.signer, b(a.live)]),
            }
        }
        for a in &s.signed {
            match a {
                None => d.extend([0; 4]),
                Some(a) => {
                    let op = match a.op {
                        Op::CreateApproval => 0,
                        Op::DeletePod => 1,
                        Op::DeleteRes => 2,
                        Op::DeleteApproval(i) => 3 + i,
                    };
                    d.extend([1, a.signer, op, a.obj]);
                }
            }
        }
        d.push(s.used);
        match s.check {
            None => d.extend([0; 3]),
            Some(c) => d.extend([1, b(c.ok), b(c.truth)]),
        }
        d.extend([b(s.connected), b(s.cache)]);
        d.extend(s.accepted);
        d.extend([s.withdrawn, b(s.bad_old), b(s.late_connect)]);
    }
}

impl Digits for groups::Groups {
    fn digits(&self, s: &groups::State, d: &mut Vec<u8>) {
        use groups::Target;
        let obj = |o: &Option<groups::Obj>, d: &mut Vec<u8>| match o {
            None => d.extend([0; 4]),
            Some(o) => d.extend([1, o.owner, b(o.live), o.ver]),
        };
        obj(&s.group, d);
        s.pods.iter().for_each(|p| obj(p, d));
        match s.approval {
            None => d.extend([0; 3]),
            Some((t, l)) => d.extend([1, match t { Target::Group => 0, Target::Pod(j) => j + 1 }, b(l)]),
        }
        for g in &s.ginst {
            match g {
                None => d.extend([0; 10]),
                Some(g) => {
                    d.extend([1, g.ver, g.members]);
                    d.extend(g.mver);
                    d.extend([b(g.retired), b(g.started), b(g.running), b(g.connected), g.alive]);
                }
            }
        }
        d.extend([b(s.late_start), b(s.bad_owner), b(s.bad_join), b(s.hidden)]);
    }
}

fn some(x: &Option<u8>) -> u8 {
    opt(x, |v| *v)
}

impl Digits for dynvm::DynVm {
    fn digits(&self, s: &dynvm::St, d: &mut Vec<u8>) {
        d.extend(s.frame_slot);
        d.extend(s.content);
        for a in [&s.owner, &s.base, &s.virtio, &s.grow, &s.map_grow, &s.n_map] {
            d.extend(a.iter().map(some));
        }
        d.extend(s.grow_fail.map(b));
    }
}

fn slot_digits(l: &dynvm_slot::Ls, d: &mut Vec<u8>) {
    d.push(l.own);
    d.extend(l.fs);
    d.extend(l.cont);
    for x in [&l.bas, &l.vio, &l.grw, &l.mgr, &l.nmp] {
        d.push(some(x));
    }
    d.push(b(l.gf));
}

impl Digits for dynvm_slot::Slot {
    fn digits(&self, p: &dynvm_slot::Lp, d: &mut Vec<u8>) {
        slot_digits(&p.l1, d);
        slot_digits(&p.l2, d);
        d.push(b(p.eq));
    }
}

impl Digits for proxy::Proxy {
    fn digits(&self, s: &proxy::St, d: &mut Vec<u8>) {
        d.extend(s.outbox.iter().map(some));
        d.extend(s.inbox.iter().map(some));
        for m in &s.batch {
            match m {
                None => d.extend([0; 3]),
                Some((o, v)) => d.extend([1, *o, *v]),
            }
        }
    }
}

impl Digits for sriov::Sriov {
    fn digits(&self, s: &sriov::St, d: &mut Vec<u8>) {
        d.extend(s.owner.iter().map(some));
        d.extend(s.frame);
        for a in [&s.vf_slot, &s.vf_ns, &s.vf_dma, &s.vf_key] {
            d.extend(a.iter().map(some));
        }
        d.extend(s.vf_buf);
        for (x, key) in &s.ns {
            d.extend([*x, some(key)]);
        }
        d.extend([s.counter, some(&s.pf_ns), s.n_read]);
    }
}

fn pc_code(pc: vmid::Pc) -> u8 {
    use vmid::Pc::*;
    match pc {
        Off => 0,
        Loaded => 1,
        ReadId => 2,
        ReadActive => 3,
        Check => 4,
        Cmpxchg => 5,
        Lock => 6,
        Reread => 7,
        NewVmid => 8,
        RollGen => 9,
        RollFlush(m) => 10 + m,
        RollTlbi => 14,
        SetActive => 15,
        LoadVttbr => 16,
        Guest => 17,
    }
}

impl Digits for vmid::Vmids {
    fn digits(&self, s: &vmid::St, d: &mut Vec<u8>) {
        let v = |x: &vmid::Vmid, d: &mut Vec<u8>| d.extend([x.g, x.i]);
        d.push(s.gen);
        s.id.iter().chain(&s.active).chain(&s.reserved).for_each(|x| v(x, d));
        d.extend([s.map, s.cur_idx, b(s.lock)]);
        s.vttbr.iter().for_each(|x| v(x, d));
        for t in s.tlb {
            d.extend([(t & 255) as u8, (t >> 8) as u8]);
        }
        for t in &s.t {
            d.extend([some(&t.cpu), pc_code(t.pc)]);
            v(&t.v, d);
            v(&t.old, d);
            d.push(b(t.updated));
        }
        d.extend([b(s.zero), b(s.stale), b(s.shared)]);
    }
}
