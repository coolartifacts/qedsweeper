//! One table of comparable measurements: each case is searched on the CPU and on the GPU, with
//! and without symmetry, and each result is checked by the Rust checker on one thread and on all
//! threads and, where values are classes or patterns, by the checker generated from Isabelle.
//!
//! Every time is the median of three runs, or one run if a run takes over 20 seconds. A search
//! time does not include copying states back. For separation, every pod observes in turn and the
//! times and counts are summed. Output: tab-separated lines, starting with "ROW".

use super::{gpu, isabelle_check, isabelle_check_pairs, sorted, status_kind};
use qedsweeper::gpu_vmid::{self, Prop, VmStatus};
use qedsweeper::models::vmid::{self, Vmids};
use qedsweeper::packed::{self, Params};
use qedsweeper::{certify, explore_until_break, Kind, Limits};
use std::time::Instant;

/// Runs `f` up to three times; the last result and the median time in seconds.
fn timed<T>(mut f: impl FnMut() -> (T, f64)) -> (T, f64) {
    let (mut r, t) = f();
    let mut ts = vec![t];
    while ts.len() < 3 && t < 20.0 {
        drop(r);
        let (r2, t2) = f();
        r = r2;
        ts.push(t2);
    }
    ts.sort_by(f64::total_cmp);
    (r, ts[ts.len() / 2])
}

fn clock<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t0 = Instant::now();
    let r = f();
    (r, t0.elapsed().as_secs_f64())
}

#[derive(Default)]
struct Row {
    states: u64,
    expanded: u64,
    gpu: f64,
    cpu: Option<f64>,
    same: bool,
    rust1: Option<f64>,
    rustn: Option<f64>,
    isabelle: Option<f64>,
    ok: bool,
}

fn show(case: &str, sym: bool, r: &Row) {
    let f = |x: Option<f64>| x.map_or("-".to_string(), |v| format!("{v:.4}"));
    println!(
        "ROW\t{case}\t{}\t{}\t{}\t{:.4}\t{}\t{}\t{}\t{}\t{}\t{}",
        if sym { "yes" } else { "no" },
        r.states,
        if r.expanded > 0 { r.expanded.to_string() } else { "-".into() },
        r.gpu,
        f(r.cpu),
        if r.cpu.is_some() { if r.same { "yes" } else { "NO" } } else { "-" },
        f(r.rust1),
        f(r.rustn),
        f(r.isabelle),
        if r.ok { "ok" } else { "FAILED" }
    );
}

/// Time in seconds from "ACCEPTED n states in m ms"; None if the checker did not accept.
fn accepted(line: &str) -> Option<f64> {
    let w: Vec<&str> = line.split(' ').collect();
    if w.first() != Some(&"ACCEPTED") {
        eprintln!("Isabelle checker: {line}");
        return None;
    }
    w.get(w.len().checked_sub(2)?)?.parse::<f64>().ok().map(|ms| ms / 1000.0)
}

fn add(a: &mut Option<f64>, b: f64) {
    *a = Some(a.unwrap_or(0.0) + b);
}

fn pages(p: &Params, cap: usize, threads: usize, isa: bool) -> Result<Row, String> {
    gpu::explore(p, cap as u32)?;
    let (g, gt) = timed(|| {
        let (r, t) = gpu::explore(p, cap as u32).expect("GPU search");
        (r, t.as_secs_f64())
    });
    if status_kind(g.status) != Kind::Proven {
        return Err(format!("{:?} after {} states", g.status, g.states.len()));
    }
    let (c, ct) = timed(|| clock(|| packed::cpu_explore(p, cap, threads)));
    let mut r = Row { states: g.states.len() as u64, gpu: gt, cpu: Some(ct), ..Row::default() };
    r.same = sorted(&g.states) == sorted(&c.states);
    drop(c);
    let (a, t1) = timed(|| clock(|| packed::certify(p, &g.states, 1).is_ok()));
    let (b, tn) = timed(|| clock(|| packed::certify(p, &g.states, threads).is_ok()));
    r.rust1 = Some(t1);
    r.rustn = Some(tn);
    r.ok = r.same && a && b;
    if p.sym != 0 {
        r.expanded = g.states.iter().map(|&s| packed::orbit_size(p, s)).sum();
    }
    if isa {
        let (line, _) = timed(|| clock(|| isabelle_check(p, &g.states)));
        r.isabelle = accepted(&line);
        // A list with one state removed must be rejected.
        let damaged = isabelle_check(p, &g.states[..g.states.len() - 1]);
        r.ok &= r.isabelle.is_some() && damaged.starts_with("REJECTED");
    }
    Ok(r)
}

fn pairs(p: &Params, cap: usize, threads: usize, isa: bool, cpu: bool) -> Result<Row, String> {
    let mut r = Row { same: true, ok: true, ..Row::default() };
    for u in 0..p.pods as u32 {
        let (g, gt) = timed(|| match gpu::separation(p, u, cap as u32) {
            Ok((g, t)) => (Ok(g), t.as_secs_f64()),
            Err(e) => (Err(e), 1e9),
        });
        let g = g?;
        if status_kind(g.status) != Kind::Proven {
            return Err(format!("{:?} after {} pairs", g.status, g.pairs.len()));
        }
        r.states += g.pairs.len() as u64;
        r.gpu += gt;
        if cpu {
            let (c, ct) = timed(|| clock(|| packed::cpu_separation(p, u, cap, threads).expect("CPU")));
            add(&mut r.cpu, ct);
            let (mut a, mut b) = (g.pairs.clone(), c.pairs);
            a.sort_unstable();
            b.sort_unstable();
            r.same &= a == b;
        }
        let (a, t1) = timed(|| clock(|| packed::certify_pairs(p, u, &g.pairs, 1).is_ok()));
        let (b, tn) = timed(|| clock(|| packed::certify_pairs(p, u, &g.pairs, threads).is_ok()));
        add(&mut r.rust1, t1);
        add(&mut r.rustn, tn);
        r.ok &= r.same && a && b;
        if p.sym != 0 {
            r.expanded += g.pairs.iter().map(|&k| packed::orbit_size_pair(p, u, k)).sum::<u64>();
        }
        if isa {
            let (line, _) = timed(|| clock(|| isabelle_check_pairs(p, u, &g.pairs)));
            let t = accepted(&line);
            let damaged = isabelle_check_pairs(p, u, &g.pairs[..g.pairs.len() - 1]);
            r.ok &= t.is_some() && damaged.starts_with("REJECTED");
            add(&mut r.isabelle, t.unwrap_or(f64::NAN));
        }
    }
    Ok(r)
}

fn mem_available() -> u64 {
    let s = std::fs::read_to_string("/proc/meminfo").unwrap_or_default();
    let kb = s.lines().find(|l| l.starts_with("MemAvailable")).and_then(|l| l.split_whitespace().nth(1)?.parse::<u64>().ok());
    kb.unwrap_or(0) * 1024
}

fn vmids(m: &Vmids, cap: usize, threads: usize, no_cpu: bool) -> Result<Row, String> {
    let holds = |s: &vmid::St| Prop::Isolated.holds(s);
    // Only the last run's states are kept; they are dropped before the CPU search.
    let (g, gt) = timed(|| match gpu_vmid::explore(m, Prop::Isolated, cap as u32) {
        Ok((g, t)) => (Ok(g), t.as_secs_f64()),
        Err(e) => (Err(e), 1e9),
    });
    let g = g?;
    if g.status != VmStatus::Complete || g.violation.is_some() {
        return Err(format!("{:?} after {} states", g.status, g.states.len()));
    }
    let n = g.states.len();
    let mut r = Row { states: n as u64, gpu: gt, same: true, ok: true, ..Row::default() };
    // The hash set of the checker and the CPU search need several copies of each state.
    let need = n as u64 * std::mem::size_of::<vmid::St>() as u64 * 4;
    if no_cpu || need > mem_available() {
        println!("# no CPU search and no check: about {} GB needed", need >> 30);
        return Ok(r);
    }
    let packed_states = g.states;
    let states: Vec<vmid::St> = packed_states.iter().map(|w| m.canon(vmid::unpack(w))).collect();
    drop(packed_states);
    if m.sym {
        let chunk = states.len().div_ceil(threads).max(1);
        r.expanded = std::thread::scope(|sc| {
            let parts: Vec<_> = states.chunks(chunk).map(|c| sc.spawn(move || c.iter().map(vmid::orbit_size).sum::<u64>())).collect();
            parts.into_iter().map(|h| h.join().unwrap()).sum()
        });
    }
    let (a, t1) = clock(|| certify::invariant_par(m, &states, &holds, 1).is_ok());
    let (b, tn) = timed(|| clock(|| certify::invariant_par(m, &states, &holds, threads).is_ok()));
    r.rust1 = Some(t1);
    r.rustn = Some(tn);
    let lim = Limits { max_states: cap, max_commands: 100_000, threads };
    let (c, ct) = timed(|| clock(|| explore_until_break(m, &holds, &lim)));
    r.cpu = Some(ct);
    let set: std::collections::HashSet<&vmid::St> = states.iter().collect();
    r.same = c.complete && c.states.len() == set.len() && c.states.iter().all(|s| set.contains(s));
    r.ok = a && b && r.same;
    Ok(r)
}

/// `only`: run the cases whose name contains this text.
pub fn run(threads: usize, quick: bool, no_cpu: bool, only: &str) -> usize {
    let mut bad = 0;
    println!("# times in seconds; {threads} CPU threads");
    println!("ROW\tcase\tsymmetry\tstates\texpanded\tGPU\tCPU\tsame\tRust x1\tRust x{threads}\tIsabelle\tresult");
    let mut report = |case: &str, sym: bool, r: Result<Row, String>| match r {
        Ok(r) => {
            show(case, sym, &r);
            use std::io::Write;
            std::io::stdout().flush().unwrap();
            bad += !r.ok as usize;
        }
        Err(e) => println!("# {case}, symmetry {sym}: {e}"),
    };
    // Classes (values of any size): no page mapped twice, every free page holds 0.
    for (case, pods, slots, pgs) in [
        ("classes 2x3 slots, 6 pages", 2, 3, 6),
        ("classes 3x2 slots, 6 pages", 3, 2, 6),
        ("classes 3x3 slots, 5 pages", 3, 3, 5),
    ] {
        if !case.contains(only) {
            continue;
        }
        let p = Params::new(pods, slots, pgs, 1, true, true).with_prop(3).with_scrub();
        for q in [p, p.with_sym()] {
            report(case, q.sym != 0, pages(&q, 4_000_000, threads, true));
        }
    }
    // 2-bit values: no page mapped twice.
    for (case, pods, slots) in [("values 2x3 slots, 6 pages, 2 bits", 2, 3), ("values 3x2 slots, 6 pages, 2 bits", 3, 2)] {
        if !case.contains(only) {
            continue;
        }
        let p = Params::new(pods, slots, 6, 2, true, true);
        for q in [p, p.with_sym()] {
            report(case, q.sym != 0, pages(&q, 60_000_000, threads, false));
        }
    }
    // Separation for values of any size (patterns of equal values).
    for (case, pods, slots, pgs, bits) in [
        ("patterns 3x1 slots, 3 pages", 3, 1, 3, 3),
        ("patterns 2x2 slots, 4 pages", 2, 2, 4, 4),
    ] {
        if !case.contains(only) {
            continue;
        }
        let p = Params::new(pods, slots, pgs, bits, true, true).with_vcanon();
        for q in [p, p.with_sym()] {
            report(case, q.sym != 0, pairs(&q, 1_000_000, threads, true, true));
        }
    }
    // Separation, fixed value sizes.
    for (case, pods, slots, bits, cap, cap_sym) in [
        ("separation 2x3 slots, 6 pages, 1 bit", 2, 3, 1, 16_000_000, 16_000_000),
        ("separation 3x2 slots, 6 pages, 1 bit", 3, 2, 1, 16_000_000, 16_000_000),
        ("separation 3x2 slots, 6 pages, 2 bits", 3, 2, 2, 320_000_000, 30_000_000),
    ] {
        if !case.contains(only) {
            continue;
        }
        let p = Params::new(pods, slots, 6, bits, true, true);
        for (q, c) in [(p, cap), (p.with_sym(), cap_sym)] {
            if quick && c > 100_000_000 {
                continue;
            }
            report(case, q.sym != 0, pairs(&q, c, threads, false, true));
        }
    }
    // The Linux VMID allocator, current code and the variant with the most states.
    for (case, check_old_nonzero, cap_sym, cap) in [
        ("VMID current code", true, 30_000_000, 330_000_000),
        ("VMID without != 0", false, 60_000_000, 700_000_000),
    ] {
        if !case.contains(only) {
            continue;
        }
        for (sym, c) in [(true, cap_sym), (false, cap)] {
            if quick && (!sym || !check_old_nonzero) {
                continue;
            }
            let m = Vmids { check_old_nonzero, sym, ..Vmids::fixed() };
            report(case, sym, vmids(&m, c, threads, no_cpu));
        }
    }
    bad
}
