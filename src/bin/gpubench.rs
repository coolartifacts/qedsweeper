//! GPU against CPU on the packed page model.
//!
//! For each case: search on the GPU, search with the same algorithm on all CPU threads,
//! compare both sets of states, and confirm the GPU result with the small CPU checker.
//!
//! Usage: gpubench [--only inv|sep|sym|classes|pairs|vmid|campaign] [--cap N] [--sep-cap N] [--threads N]
//!                 [--vmid-cap N] [--no-cpu] [--sweep-only] [--quick] [--case TEXT]
//!
//! `--only campaign` prints one table over CPU, GPU, symmetry and checkers (see gpubench/campaign.rs).
//! `--only vmid` runs the Linux VMID allocator model (not part of `all`: it takes minutes).

use qedsweeper::gpu;
use qedsweeper::gpu_vmid::{self, Prop, VmStatus};
use qedsweeper::models::vmid::{self, Vmids};
use qedsweeper::{all_counterexamples, certify, explore as cpu_search, explore_until_break, group_breaks, Limits, Model};
use qedsweeper::packed::{self, Params, Run, Status};
use qedsweeper::Kind;
use std::time::Instant;

#[path = "gpubench/campaign.rs"]
mod campaign;

fn kind(r: &Run) -> Kind {
    match r.status {
        Status::Complete => Kind::Proven,
        Status::Violation(_) => Kind::Refuted,
        Status::Overflow => Kind::Undecided,
    }
}

fn sorted(v: &[u32]) -> Vec<u32> {
    let mut s = v.to_vec();
    s.sort_unstable();
    s
}

fn main() {
    let mut cap: usize = 100_000_000;
    let mut sep_cap: usize = 100_000_000;
    let mut only = String::from("all");
    let mut threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let mut vmid_cap: usize = 120_000_000;
    let mut no_cpu = false;
    let mut sweep_only = false;
    let mut quick = false;
    let mut case = String::new();
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--cap" => cap = it.next().and_then(|v| v.parse().ok()).expect("--cap N"),
            "--sep-cap" => sep_cap = it.next().and_then(|v| v.parse().ok()).expect("--sep-cap N"),
            "--only" => only = it.next().cloned().expect("--only inv|sep|sym|classes|pairs"),
            "--threads" => threads = it.next().and_then(|v| v.parse().ok()).expect("--threads N"),
            "--vmid-cap" => vmid_cap = it.next().and_then(|v| v.parse().ok()).expect("--vmid-cap N"),
            "--no-cpu" => no_cpu = true,
            "--sweep-only" => sweep_only = true,
            "--quick" => quick = true,
            "--case" => case = it.next().cloned().expect("--case TEXT"),
            _ => panic!("usage: gpubench [--only inv|sep|sym|classes|pairs] [--cap N] [--sep-cap N] [--threads N]"),
        }
    }
    let (name, sm) = gpu::device().expect("no GPU");
    println!("GPU: {name}, {sm} multiprocessors. CPU: {threads} threads. Capacity: {cap} states, {sep_cap} pairs.\n");

    let mut wrong = 0;
    if only == "all" || only == "inv" {
        wrong += invariants(cap, threads);
    }
    if only == "all" || only == "sep" {
        wrong += separation(sep_cap, threads);
    }
    if only == "all" || only == "sym" {
        wrong += symmetry(sep_cap, threads);
    }
    if only == "all" || only == "classes" {
        wrong += classes(cap, threads);
    }
    if only == "all" || only == "pairs" {
        wrong += pair_classes(sep_cap, threads);
    }
    if only == "vmid" && sweep_only {
        wrong += vmid_sweeps(vmid_cap, threads);
    } else if only == "vmid" {
        wrong += vmid_cases(vmid_cap, threads, no_cpu);
    } else if only == "campaign" {
        wrong += campaign::run(threads, quick, no_cpu, &case);
    }
    println!("\n{} unexpected", wrong);
    std::process::exit(if wrong == 0 { 0 } else { 1 });
}
fn invariants(cap: usize, threads: usize) -> usize {
    // (name, pods, slots per pod, physical pages, bits per value, wipe, allocator checks all pods, capacity, expected)
    let cases = [
        ("same as pages test case 9", 2, 2, 4, 1, true, true, None, Kind::Proven),
        ("2 pods x 3 slots, 6 pages, 1 bit", 2, 3, 6, 1, false, true, None, Kind::Proven),
        ("2 pods x 3 slots, 6 pages, 2 bits", 2, 3, 6, 2, false, true, None, Kind::Proven),
        ("3 pods x 2 slots, 6 pages, 2 bits", 3, 2, 6, 2, true, true, None, Kind::Proven),
        ("same, allocator checks own pod only", 3, 2, 6, 2, true, false, None, Kind::Refuted),
        // With 6 slots and "lowest free page", the seventh page is never used: same states as 6 pages.
        ("2 pods x 3 slots, 7 pages, 2 bits", 2, 3, 7, 2, false, true, None, Kind::Proven),
        ("2 pods x 3 slots, 6 pages, 2 bits, cap 20M", 2, 3, 6, 2, false, true, Some(20_000_000), Kind::Undecided),
        ("3 pods x 3 slots, 7 pages, 1 bit", 3, 3, 7, 1, false, true, None, Kind::Undecided),
    ];

    println!(
        "{:<38} {:>4} {:>4} {:<10} {:<10} {:>11} {:>6} {:>9} {:>9} {:>8} {:<5} {:<9} {:>8}",
        "case", "bits", "cmds", "expected", "result", "states", "levels", "GPU ms", "CPU ms", "speed-up", "same", "certified", "check ms"
    );
    let mut wrong = 0;
    println!("Invariant: no physical page is mapped into two slots\n");
    let mut traces = Vec::new();
    for (label, pods, slots, pages, vbits, wipe, all, case_cap, expected) in cases {
        let cap = case_cap.unwrap_or(cap);
        let p = Params::new(pods, slots, pages, vbits, wipe, all);
        if let Err(e) = p.fits() {
            let ok = expected == Kind::Undecided;
            wrong += !ok as usize;
            println!("{label:<38} {:>4} {:>4} {:<10} {:<10} {e}", p.bits(), p.commands(), format!("{expected:?}"), "Undecided");
            continue;
        }
        let (g, gpu_time) = gpu::explore(&p, cap as u32).expect("GPU search");
        let t0 = Instant::now();
        let c = packed::cpu_explore(&p, cap, threads);
        let cpu_time = t0.elapsed();

        let gk = kind(&g);
        // Both searches must agree. Complete searches must find exactly the same states.
        let same = kind(&c) == gk && (gk != Kind::Proven || sorted(&g.states) == sorted(&c.states));
        let (cert, check_ms) = if gk == Kind::Proven {
            let t0 = Instant::now();
            let r = packed::certify(&p, &g.states, threads);
            (if r.is_ok() { "yes" } else { "REJECTED" }, t0.elapsed().as_millis().to_string())
        } else {
            ("-", "-".into())
        };
        let result = if gk == Kind::Proven && cert != "yes" { Kind::Undecided } else { gk };
        let ok = result == expected && same;
        wrong += !ok as usize;
        println!(
            "{label:<38} {:>4} {:>4} {:<10} {:<10} {:>11} {:>6} {:>9} {:>9} {:>7.1}x {:<5} {:<9} {:>8}{}",
            p.bits(),
            p.commands(),
            format!("{expected:?}"),
            format!("{result:?}"),
            g.states.len(),
            g.levels,
            gpu_time.as_millis(),
            cpu_time.as_millis(),
            cpu_time.as_secs_f64() / gpu_time.as_secs_f64().max(1e-9),
            if same { "yes" } else { "NO" },
            cert,
            check_ms,
            if ok { "" } else { "  <-- UNEXPECTED" }
        );
        if let Status::Violation(k) = g.status {
            traces.push((label, g.trace(&p, k as usize)));
        }
    }
    for (label, t) in traces {
        println!("\nCounterexample, {label}:");
        for line in t {
            println!("    {line}");
        }
    }
    wrong
}

/// Separation between pods: for each observing pod, two runs side by side.
fn separation(cap: usize, threads: usize) -> usize {
    println!("\nSeparation: no pod can tell whether another pod acted (each pod observes in turn)\n");
    // (name, pods, slots per pod, physical pages, bits per value, wipe, expected)
    let cases = [
        ("same as pages case 9: wipe, fixed memory", 2, 2, 4, 1, true, Kind::Proven),
        ("same as pages case 10: no wipe", 2, 2, 4, 1, false, Kind::Refuted),
        ("same as pages case 11: shared memory", 2, 2, 3, 1, true, Kind::Refuted),
        ("2 pods x 3 slots, 6 pages, 1 bit, wipe", 2, 3, 6, 1, true, Kind::Proven),
        ("3 pods x 2 slots, 6 pages, 1 bit, wipe", 3, 2, 6, 1, true, Kind::Proven),
        ("3 pods x 2 slots, 5 pages, 1 bit, wipe", 3, 2, 5, 1, true, Kind::Refuted),
        // More than 100 million pairs: needs more memory, or symmetry between pods.
        ("3 pods x 2 slots, 6 pages, 2 bits, wipe", 3, 2, 6, 2, true, Kind::Undecided),
        ("2 pods x 3 slots, 6 pages, 2 bits, no wipe", 2, 3, 6, 2, false, Kind::Refuted),
    ];
    println!(
        "{:<42} {:>4} {:<10} {:<10} {:>11} {:>9} {:>9} {:>8} {:<5} {:<9} {:>8}",
        "case", "bits", "expected", "result", "pairs", "GPU ms", "CPU ms", "speed-up", "same", "certified", "check ms"
    );
    let mut wrong = 0;
    let mut traces = Vec::new();
    for (label, pods, slots, pages, vbits, wipe, expected) in cases {
        let p = Params::new(pods, slots, pages, vbits, wipe, true);
        let (mut pairs, mut gpu_ms, mut cpu_ms, mut check_ms) = (0usize, 0f64, 0f64, 0u128);
        let (mut result, mut same, mut certified) = (Kind::Proven, true, true);
        for u in 0..pods as u32 {
            let (g, gt) = match gpu::separation(&p, u, cap as u32) {
                Ok(r) => r,
                Err(e) => {
                    println!("{label:<42} {e}");
                    result = Kind::Undecided;
                    break;
                }
            };
            let t0 = std::time::Instant::now();
            let c = packed::cpu_separation(&p, u, cap, threads).expect("CPU separation");
            cpu_ms += t0.elapsed().as_secs_f64() * 1000.0;
            gpu_ms += gt.as_secs_f64() * 1000.0;
            pairs += g.pairs.len();
            let gk = match g.status {
                Status::Complete => Kind::Proven,
                Status::Violation(_) => Kind::Refuted,
                Status::Overflow => Kind::Undecided,
            };
            let ck = match c.status {
                Status::Complete => Kind::Proven,
                Status::Violation(_) => Kind::Refuted,
                Status::Overflow => Kind::Undecided,
            };
            let mut gs = g.pairs.clone();
            let mut cs = c.pairs.clone();
            gs.sort_unstable();
            cs.sort_unstable();
            same &= gk == ck && (gk != Kind::Proven || gs == cs);
            match gk {
                Kind::Refuted => {
                    if let Status::Violation(k) = g.status {
                        traces.push((label, u, g.trace(&p, u, k as usize)));
                    }
                    result = Kind::Refuted;
                    break;
                }
                Kind::Undecided => {
                    result = Kind::Undecided;
                    break;
                }
                Kind::Proven => {
                    let t0 = std::time::Instant::now();
                    certified &= packed::certify_pairs(&p, u, &g.pairs, threads).is_ok();
                    check_ms += t0.elapsed().as_millis();
                }
            }
        }
        if result == Kind::Proven && !certified {
            result = Kind::Undecided;
        }
        let ok = result == expected && same;
        wrong += !ok as usize;
        println!(
            "{label:<42} {:>4} {:<10} {:<10} {:>11} {:>9.0} {:>9.0} {:>7.1}x {:<5} {:<9} {:>8}{}",
            p.bits(),
            format!("{expected:?}"),
            format!("{result:?}"),
            pairs,
            gpu_ms,
            cpu_ms,
            cpu_ms / gpu_ms.max(1e-6),
            if same { "yes" } else { "NO" },
            if result == Kind::Proven { "yes" } else if certified { "-" } else { "REJECTED" },
            if result == Kind::Proven { check_ms.to_string() } else { "-".into() },
            if ok { "" } else { "  <-- UNEXPECTED" }
        );
    }
    for (label, u, t) in traces {
        println!("\nAttack, {label} (pod {} observes):", ["A", "B", "C"][u as usize]);
        for line in t {
            println!("    {line}");
        }
    }
    wrong
}

fn status_kind(s: Status) -> Kind {
    match s {
        Status::Complete => Kind::Proven,
        Status::Violation(_) => Kind::Refuted,
        Status::Overflow => Kind::Undecided,
    }
}

/// The same checks with symmetry between pods and between the slots of a pod.
fn symmetry(cap: usize, threads: usize) -> usize {
    println!("\nSymmetry: one standard form per group of states that differ only by names of pods and slots\n");
    println!(
        "{:<44} {:<10} {:<10} {:>11} {:>8} {:>11} {:>8} {:>7} {:<8} {:<5} {:<9} {:<9}",
        "case", "expected", "result", "full", "full ms", "reduced", "red. ms", "factor", "expands", "same", "certified", "sym test"
    );
    let mut wrong = 0;
    let mut traces = Vec::new();
    // Invariant: no physical page mapped twice.
    let inv = [
        ("invariant: 2 pods x 3 slots, 6 pages, 2 bits", 2, 3, 6, 2, false, true, Kind::Proven),
        ("invariant: 3 pods x 2 slots, 6 pages, 2 bits", 3, 2, 6, 2, true, true, Kind::Proven),
        ("invariant: same, allocator checks own pod", 3, 2, 6, 2, true, false, Kind::Refuted),
    ];
    for (label, pods, slots, pages, vbits, wipe, all, expected) in inv {
        let p = Params::new(pods, slots, pages, vbits, wipe, all);
        let ps = p.with_sym();
        let (full, ft) = gpu::explore(&p, cap as u32).expect("GPU");
        let (red, rt) = gpu::explore(&ps, cap as u32).expect("GPU");
        let cpu = packed::cpu_explore(&ps, cap, threads);
        let rk = status_kind(red.status);
        let same = rk == status_kind(cpu.status) && (rk != Kind::Proven || sorted(&red.states) == sorted(&cpu.states));
        let expanded: u64 = red.states.iter().map(|&s| packed::orbit_size(&ps, s)).sum();
        let expands = if rk == Kind::Proven && status_kind(full.status) == Kind::Proven {
            if expanded == full.states.len() as u64 { "yes" } else { "NO" }
        } else {
            "-"
        };
        let certified = rk != Kind::Proven || packed::certify(&ps, &red.states, threads).is_ok();
        let symtest = packed::symmetry_test(&p, &red.states, 100_000, 7).is_ok();
        let mut result = rk;
        if rk == Kind::Proven && !(certified && symtest) {
            result = Kind::Undecided;
        }
        if let Status::Violation(k) = red.status {
            traces.push((label.to_string(), red.trace(&ps, k as usize)));
        }
        let ok = result == expected && same && expands != "NO" && status_kind(full.status) == rk;
        wrong += !ok as usize;
        row(label, expected, result, full.states.len(), ft.as_secs_f64(), red.states.len(), rt.as_secs_f64(), expands, same, certified, symtest, ok);
    }
    // Separation: with symmetry, pod A observing covers every pod.
    let sep = [
        ("separation: 2 pods x 3 slots, 6 pages, wipe", 2, 3, 6, 1, true, Kind::Proven),
        ("separation: 3 pods x 2 slots, 6 pages, wipe", 3, 2, 6, 1, true, Kind::Proven),
        ("separation: 3 pods x 2 slots, 5 pages, wipe", 3, 2, 5, 1, true, Kind::Refuted),
        ("separation: 3 pods x 2 slots, 6 pages, 2 bits", 3, 2, 6, 2, true, Kind::Proven),
    ];
    for (label, pods, slots, pages, vbits, wipe, expected) in sep {
        let p = Params::new(pods, slots, pages, vbits, wipe, true);
        let ps = p.with_sym();
        let (full, ft) = gpu::separation(&p, 0, cap as u32).expect("GPU");
        let (red, rt) = gpu::separation(&ps, 0, cap as u32).expect("GPU");
        let cpu = packed::cpu_separation(&ps, 0, cap, threads).expect("CPU");
        let rk = status_kind(red.status);
        let (mut a, mut b) = (red.pairs.clone(), cpu.pairs.clone());
        a.sort_unstable();
        b.sort_unstable();
        let same = rk == status_kind(cpu.status) && (rk != Kind::Proven || a == b);
        let expanded: u64 = red.pairs.iter().map(|&k| packed::orbit_size_pair(&ps, 0, k)).sum();
        let expands = if rk == Kind::Proven && status_kind(full.status) == Kind::Proven {
            if expanded == full.pairs.len() as u64 { "yes" } else { "NO" }
        } else {
            "-"
        };
        let certified = rk != Kind::Proven || packed::certify_pairs(&ps, 0, &red.pairs, threads).is_ok();
        let firsts: Vec<u32> = red.pairs.iter().map(|&k| packed::unpack(k).0).collect();
        let symtest = packed::symmetry_test(&p, &firsts, 100_000, 11).is_ok();
        let mut result = rk;
        if rk == Kind::Proven && !(certified && symtest) {
            result = Kind::Undecided;
        }
        if let Status::Violation(k) = red.status {
            traces.push((label.to_string(), red.trace(&ps, 0, k as usize)));
        }
        // Without symmetry the full run may stop at the capacity; it must not disagree otherwise.
        let fk = status_kind(full.status);
        let consistent = fk == rk || fk == Kind::Undecided;
        let ok = result == expected && same && expands != "NO" && consistent;
        wrong += !ok as usize;
        row(label, expected, result, full.pairs.len(), ft.as_secs_f64(), red.pairs.len(), rt.as_secs_f64(), expands, same, certified, symtest, ok);
    }
    for (label, t) in traces {
        println!("\nReplayed without renaming, {label}:");
        for line in t {
            println!("    {line}");
        }
    }
    wrong
}

#[allow(clippy::too_many_arguments)]
fn row(label: &str, expected: Kind, result: Kind, full: usize, ft: f64, red: usize, rt: f64, expands: &str, same: bool, certified: bool, symtest: bool, ok: bool) {
    println!(
        "{label:<44} {:<10} {:<10} {:>11} {:>8.0} {:>11} {:>8.0} {:>6.1}x {:<8} {:<5} {:<9} {:<9}{}",
        format!("{expected:?}"),
        format!("{result:?}"),
        full,
        ft * 1000.0,
        red,
        rt * 1000.0,
        full as f64 / red.max(1) as f64,
        expands,
        if same { "yes" } else { "NO" },
        if result == Kind::Proven { if certified { "yes" } else { "REJECTED" } } else { "-" },
        if symtest { "passed" } else { "FAILED" },
        if ok { "" } else { "  <-- UNEXPECTED" }
    );
}

/// Runs the checker generated from isabelle/PageClasses.thy on the states of a class graph.
fn isabelle_check(p: &Params, states: &[u32]) -> String {
    let dir = std::env::current_dir().unwrap().join("target");
    let file = dir.join(format!("classes-{}x{}-{}.txt", p.pods, p.slots, p.pages));
    let text: String = states.iter().map(|s| format!("{s}\n")).collect();
    std::fs::write(&file, text).unwrap();
    let out = std::process::Command::new("sh")
        .arg("isabelle/run_check.sh")
        .env("PC_PODS", p.pods.to_string())
        .env("PC_SLOTS", p.slots.to_string())
        .env("PC_PAGES", p.pages.to_string())
        .env("PC_WIPE", p.wipe.to_string())
        .env("PC_SCRUB", p.scrub.to_string())
        .env("PC_ALL", p.check_all.to_string())
        .env("PC_SYM", p.sym.to_string())
        .env("PC_FILE", &file)
        .output();
    match out {
        Ok(o) => String::from_utf8_lossy(&o.stdout).lines().last().unwrap_or("no output").to_string(),
        Err(e) => format!("not run: {e}"),
    }
}

/// The class graph: values of any size, with classes refined when they are too coarse.
fn classes(cap: usize, threads: usize) -> usize {
    println!("\nClass graph: page content of any size, as classes. Properties: no page mapped twice, every free page holds 0\n");
    let cases = [
        ("2 pods x 2 slots, 4 pages, scrub", 2, 2, 4, true, true, Kind::Proven),
        ("3 pods x 2 slots, 6 pages, scrub", 3, 2, 6, true, true, Kind::Proven),
        ("2 pods x 3 slots, 6 pages, scrub", 2, 3, 6, true, true, Kind::Proven),
        ("3 pods x 2 slots, 6 pages, no scrub", 3, 2, 6, false, true, Kind::Refuted),
        ("3 pods x 2 slots, 6 pages, own-pod allocator", 3, 2, 6, true, false, Kind::Refuted),
    ];
    let mut wrong = 0;
    let mut details = Vec::new();
    for (label, pods, slots, pages, scrub, all, expected) in cases {
        println!("{label}:");
        let mut final_kind = Kind::Undecided;
        for vbits in [0, 1] {
            let mut p = Params::new(pods, slots, pages, vbits, true, all).with_prop(3);
            if scrub {
                p = p.with_scrub();
            }
            let concrete = Params { vbits: 2, ..p };
            let classes = if vbits == 0 { "1 class (any value)" } else { "2 classes (0, not 0)" };
            let (run, t) = gpu::explore(&p, cap as u32).expect("GPU");
            let cpu = packed::cpu_explore(&p, cap, threads);
            let same = kind(&run) == kind(&cpu) && (kind(&run) != Kind::Proven || sorted(&run.states) == sorted(&cpu.states));
            let (result, note) = match run.status {
                Status::Complete => {
                    let cert = packed::certify(&p, &run.states, threads).is_ok();
                    let isa = isabelle_check(&p, &run.states);
                    // A damaged certificate (last state removed) must be rejected.
                    let damaged = isabelle_check(&p, &run.states[..run.states.len() - 1]);
                    let ok = cert && isa.starts_with("ACCEPTED") && damaged.starts_with("REJECTED");
                    (
                        if ok { Kind::Proven } else { Kind::Undecided },
                        format!("Rust checker: {}; Isabelle checker: {isa}; damaged: {}", if cert { "accepted" } else { "REJECTED" }, damaged.split(' ').next().unwrap_or("?")),
                    )
                }
                Status::Violation(k) => {
                    let cmds = run.commands_to(k as usize);
                    match packed::replay_classes(&p, &concrete, &cmds) {
                        Some(real) if !packed::invariant(&concrete, *real.last().unwrap()) => {
                            let mut lines = vec![format!("{:<20} -> {}", "start", packed::describe_state(&concrete, real[0]))];
                            for (i, &c) in cmds.iter().enumerate() {
                                let c2 = packed::concrete_cmd(&p, &concrete, c);
                                lines.push(format!("{:<20} -> {}", packed::describe_cmd(&concrete, c2), packed::describe_state(&concrete, real[i + 1])));
                            }
                            details.push((format!("{label}, real run"), lines));
                            (Kind::Refuted, format!("bad class reached in {} steps; replayed with real values: property broken", cmds.len()))
                        }
                        _ => (Kind::Undecided, format!("bad class reached in {} steps, but not with real values: classes too coarse, refine", cmds.len())),
                    }
                }
                Status::Overflow => (Kind::Undecided, "capacity reached".into()),
            };
            println!(
                "    {classes:<22} {:>9} states {:>6.0} ms  GPU=CPU: {:<4} {:<10} {note}",
                run.states.len(),
                t.as_secs_f64() * 1000.0,
                if same { "yes" } else { "NO" },
                format!("{result:?}")
            );
            wrong += !same as usize;
            final_kind = result;
            if result != Kind::Undecided {
                break;
            }
        }
        let ok = final_kind == expected;
        wrong += !ok as usize;
        println!("    result: {final_kind:?}, expected {expected:?}{}", if ok { "" } else { "  <-- UNEXPECTED" });
    }
    for (label, lines) in details {
        println!("\n{label}:");
        for l in lines {
            println!("    {l}");
        }
    }
    wrong
}

/// Runs the pair checker generated from isabelle/PairClasses.thy.
fn isabelle_check_pairs(p: &Params, u: u32, pairs: &[u64]) -> String {
    let dir = std::env::current_dir().unwrap().join("target");
    let file = dir.join(format!("pairs-{}x{}-{}-{u}.txt", p.pods, p.slots, p.pages));
    let text: String = pairs.iter().map(|k| format!("{k}\n")).collect();
    std::fs::write(&file, text).unwrap();
    let out = std::process::Command::new("sh")
        .args(["isabelle/run_check.sh", "check_pairs"])
        .env("PC_PODS", p.pods.to_string())
        .env("PC_SLOTS", p.slots.to_string())
        .env("PC_PAGES", p.pages.to_string())
        .env("PC_WIPE", p.wipe.to_string())
        .env("PC_SCRUB", p.scrub.to_string())
        .env("PC_ALL", p.check_all.to_string())
        .env("PC_VBITS", p.vbits.to_string())
        .env("PC_OBS", u.to_string())
        .env("PC_SYM", p.sym.to_string())
        .env("PC_FILE", &file)
        .output();
    match out {
        Ok(o) => String::from_utf8_lossy(&o.stdout).lines().last().unwrap_or("no output").to_string(),
        Err(e) => format!("not run: {e}"),
    }
}

/// Separation with page contents of any size: pairs stored by their pattern of equal values.
fn pair_classes(cap: usize, threads: usize) -> usize {
    println!("\nSeparation on value patterns: page contents of any size. Every pod observes in turn.\n");
    let cases = [
        ("2 pods x 1 slot, 2 pages, wipe", 2, 1, 2, 3, true, Kind::Proven),
        ("3 pods x 1 slot, 3 pages, wipe", 3, 1, 3, 3, true, Kind::Proven),
        ("2 pods x 2 slots, 4 pages, wipe", 2, 2, 4, 4, true, Kind::Proven),
        ("2 pods x 2 slots, 4 pages, no wipe", 2, 2, 4, 4, false, Kind::Refuted),
        ("2 pods x 2 slots, 3 pages, wipe", 2, 2, 3, 3, true, Kind::Refuted),
    ];
    let mut wrong = 0;
    let mut traces = Vec::new();
    for (label, pods, slots, pages, vbits, wipe, expected) in cases {
        let p = Params::new(pods, slots, pages, vbits, wipe, true).with_vcanon();
        let mut overall = Kind::Proven;
        for u in 0..pods as u32 {
            let (g, t) = gpu::separation(&p, u, cap as u32).expect("GPU");
            let c = packed::cpu_separation(&p, u, cap, threads).expect("CPU");
            let gk = status_kind(g.status);
            let (mut a, mut b) = (g.pairs.clone(), c.pairs.clone());
            a.sort_unstable();
            b.sort_unstable();
            let same = gk == status_kind(c.status) && (gk != Kind::Proven || a == b);
            let (result, note) = match g.status {
                Status::Complete => {
                    let rust = packed::certify_pairs(&p, u, &g.pairs, threads).is_ok();
                    let isa = isabelle_check_pairs(&p, u, &g.pairs);
                    let damaged = isabelle_check_pairs(&p, u, &g.pairs[..g.pairs.len() - 1]);
                    let ok = rust && isa.starts_with("ACCEPTED") && damaged.starts_with("REJECTED");
                    (
                        if ok { Kind::Proven } else { Kind::Undecided },
                        format!("Rust checker: {}; Isabelle checker: {isa}; damaged: {}", if rust { "accepted" } else { "REJECTED" }, damaged.split(' ').next().unwrap_or("?")),
                    )
                }
                Status::Violation(k) => {
                    let end = g.concrete_end(&p, u, k as usize);
                    let (s1, s2) = packed::unpack(end);
                    let real = packed::view(&p, u, s1) != packed::view(&p, u, s2);
                    if traces.iter().all(|(l, _): &(String, Vec<String>)| !l.starts_with(label)) {
                        traces.push((format!("{label}, pod {} observing", ["A", "B", "C"][u as usize]), g.trace(&p, u, k as usize)));
                    }
                    (if real { Kind::Refuted } else { Kind::Undecided }, format!("attack in {} steps, replayed with real values", g.trace(&p, u, k as usize).len() - 1))
                }
                Status::Overflow => (Kind::Undecided, "capacity reached".into()),
            };
            println!(
                "{label:<36} pod {} {:>10} pairs {:>6.0} ms  GPU=CPU: {:<4} {:<10} {note}",
                ["A", "B", "C"][u as usize],
                g.pairs.len(),
                t.as_secs_f64() * 1000.0,
                if same { "yes" } else { "NO" },
                format!("{result:?}")
            );
            wrong += !same as usize;
            if result == Kind::Refuted {
                overall = Kind::Refuted;
            } else if result == Kind::Undecided && overall == Kind::Proven {
                overall = Kind::Undecided;
            }
        }
        let ok = overall == expected;
        wrong += !ok as usize;
        println!("{:<36} result: {overall:?}, expected {expected:?}{}", "", if ok { "" } else { "  <-- UNEXPECTED" });
    }
    for (label, t) in traces {
        println!("\nAttack with real values, {label}:");
        for line in t {
            println!("    {line}");
        }
    }
    wrong
}

/// The Linux KVM arm64 VMID allocator (src/models/vmid.rs) on the GPU and on the CPU.
fn vmid_cases(cap: usize, threads: usize, no_cpu: bool) -> usize {
    let mut wrong = 0;
    println!("\nLinux KVM arm64 VMID allocator. The GPU step must match the Rust step:");
    let variants = [
        ("after fa808ed4", Vmids::fixed()),
        ("before fa808ed4", Vmids::before_fix()),
        ("without the old_active != 0 check", Vmids { check_old_nonzero: false, ..Vmids::fixed() }),
        ("without TLB flush on rollover", Vmids { tlbi_on_rollover: false, ..Vmids::fixed() }),
        ("rollover forgets reserved VMIDs", Vmids { keep_reserved: false, ..Vmids::fixed() }),
    ];
    for (label, m) in &variants {
        let r = cpu_search(m, &Limits { max_states: 300_000, max_commands: 100_000, threads });
        let packed: Vec<[u64; 4]> = r.states.iter().map(vmid::pack).collect();
        let mut bad = 0usize;
        let mut first = None;
        for (s, w) in r.states.iter().zip(&packed) {
            if vmid::unpack(w) != *s {
                bad += 1;
                first.get_or_insert(format!("pack/unpack differ on {s:?}"));
            }
        }
        let cmds = m.commands();
        let mut steps = 0usize;
        for (ci, c) in cmds.iter().enumerate() {
            let g = gpu_vmid::step_batch(m, &packed, ci).expect("GPU step");
            for (k, s) in r.states.iter().enumerate() {
                let cpu = m.step(s, c);
                let gpu = g[k].map(|w| vmid::canon(vmid::unpack(&w)));
                steps += cpu.is_some() as usize;
                if cpu != gpu {
                    bad += 1;
                    first.get_or_insert(format!("{c:?} on {s:?}: CPU {cpu:?}, GPU {gpu:?}"));
                }
            }
        }
        println!("  {label:<36} {} states, {steps} steps compared: {}", r.states.len(), if bad == 0 { "same".to_string() } else { format!("{bad} DIFFERENT") });
        if let Some(f) = first {
            println!("    first difference: {f}");
            wrong += 1;
        }
    }
    if wrong > 0 {
        println!("The GPU step does not match: no search.");
        return wrong;
    }

    let cases = [
        ("after fa808ed4, isolation", Vmids::fixed(), Prop::Isolated, Kind::Proven),
        ("after fa808ed4, unique VMIDs", Vmids::fixed(), Prop::Unique, Kind::Proven),
        ("after fa808ed4, not shared", Vmids::fixed(), Prop::NotShared, Kind::Proven),
        ("without the old_active != 0 check", Vmids { check_old_nonzero: false, ..Vmids::fixed() }, Prop::Isolated, Kind::Proven),
        ("before fa808ed4, isolation", Vmids::before_fix(), Prop::Isolated, Kind::Refuted),
        ("without TLB flush on rollover", Vmids { tlbi_on_rollover: false, ..Vmids::fixed() }, Prop::Isolated, Kind::Refuted),
        ("rollover forgets reserved VMIDs", Vmids { keep_reserved: false, ..Vmids::fixed() }, Prop::Isolated, Kind::Refuted),
    ];
    println!(
        "\n{:<36} {:<9} | {:<9} {:>11} {:>6} {:>10} {:>10} {:>8} {:<5} {:<9} {:>9}",
        "case", "expected", "result", "states", "levels", "GPU ms", "CPU ms", "speed-up", "same", "checked", "check ms"
    );
    let mut details = Vec::new();
    for (label, m, prop, expected) in cases {
        let pred = move |s: &vmid::St| prop.holds(s);
        let kind = |b: &vmid::St, c: &vmid::Cmd, a: &vmid::St| m.kind(b, c, a);
        let (g, gpu_time) = match gpu_vmid::explore(&m, prop, cap as u32) {
            Ok(r) => r,
            Err(e) => {
                println!("{label:<36} {e}");
                wrong += 1;
                continue;
            }
        };
        if g.status != VmStatus::Complete {
            println!("{label:<36} {:<9} | {:<9} {:>11} GPU search stopped: {:?}", format!("{expected:?}"), "Undecided", g.states.len(), g.status);
            wrong += (expected != Kind::Undecided) as usize;
            continue;
        }
        // Above this size the CPU side does not fit in memory: only the GPU's own counts.
        let huge = g.states.len() > 200_000_000;
        // The CPU checks the GPU's result.
        let t1 = Instant::now();
        let (result, checked, same_breaks) = if huge {
            println!("    {label}: {} states, {} steps into {} broken states (GPU counts; too large for the CPU check)", g.states.len(), g.breaks, g.broken);
            (if g.violation.is_some() { Kind::Refuted } else { Kind::Undecided }, "GPU only", true)
        } else if g.violation.is_none() {
            let states: Vec<vmid::St> = g.states.iter().map(|w| vmid::canon(vmid::unpack(w))).collect();
            let distinct = states.iter().collect::<std::collections::HashSet<_>>().len() == states.len();
            let ok = distinct && certify::invariant(&m, &states, &pred).is_ok();
            (if ok { Kind::Proven } else { Kind::Undecided }, if ok { "certified" } else { "REJECTED" }, true)
        } else {
            let reach = g.to_reach(&m);
            let rep = group_breaks(&m, &reach, &pred, &kind, threads, t1);
            let same = rep.detail.contains(&format!("({} steps into {} broken states", g.breaks, g.broken));
            details.push((label, rep));
            (Kind::Refuted, "grouped", same)
        };
        let check_ms = t1.elapsed().as_millis();
        // The same search on all CPU threads.
        let (cpu_ms, same_states) = if no_cpu || huge {
            ("-".to_string(), true)
        } else {
            let lim = Limits { max_states: cap, max_commands: 100_000, threads };
            let t2 = Instant::now();
            let c = all_counterexamples(&m, pred, kind, &lim);
            let ms = t2.elapsed().as_millis();
            (ms.to_string(), c.kind == result && c.states == g.states.len())
        };
        let same = same_states && same_breaks;
        let ok = result == expected && same;
        wrong += !ok as usize;
        let speed = cpu_ms.parse::<f64>().map(|c| format!("{:.1}x", c / (gpu_time.as_secs_f64() * 1000.0).max(1e-9))).unwrap_or("-".into());
        println!(
            "{label:<36} {:<9} | {:<9} {:>11} {:>6} {:>10} {:>10} {:>8} {:<5} {:<9} {:>9}{}",
            format!("{expected:?}"),
            format!("{result:?}"),
            g.states.len(),
            g.levels,
            gpu_time.as_millis(),
            cpu_ms,
            speed,
            if same { "yes" } else { "NO" },
            checked,
            check_ms,
            if ok { "" } else { "  <-- UNEXPECTED" }
        );
    }
    for (label, rep) in details {
        println!("\n{label}: {}", rep.detail);
        for line in rep.trace {
            println!("    {line}");
        }
    }
    wrong
}

/// The VMID searches alone, GPU against CPU: the same search (stopping where the property first
/// breaks), states kept in memory, no checker and no grouping. Copying the GPU's states back to the
/// host is not counted. Cases above 200 million states run on the GPU only.
fn vmid_sweeps(cap: usize, threads: usize) -> usize {
    let cases = [
        ("after fa808ed4, isolation", Vmids::fixed(), Prop::Isolated),
        ("without the old_active != 0 check", Vmids { check_old_nonzero: false, ..Vmids::fixed() }, Prop::Isolated),
        ("before fa808ed4, isolation", Vmids::before_fix(), Prop::Isolated),
        ("rollover forgets reserved VMIDs", Vmids { keep_reserved: false, ..Vmids::fixed() }, Prop::Isolated),
        ("without TLB flush on rollover", Vmids { tlbi_on_rollover: false, ..Vmids::fixed() }, Prop::Isolated),
    ];
    println!("\nVMID searches alone (no checker), {threads} CPU threads.\n");
    println!("{:<36} {:>12} {:>6} {:>10} {:>10} {:>8} {:<5} {}", "case", "states", "levels", "GPU ms", "CPU ms", "speed-up", "same", "GPU status");
    let mut wrong = 0;
    for (label, m, prop) in cases {
        let pred = move |s: &vmid::St| prop.holds(s);
        let (g, gpu_time) = match gpu_vmid::explore(&m, prop, cap as u32) {
            Ok(r) => r,
            Err(e) => {
                println!("{label:<36} {e}");
                wrong += 1;
                continue;
            }
        };
        let n = g.states.len();
        let levels = g.levels;
        let broken = if g.violation.is_some() { format!("broken: {} steps into {} states", g.breaks, g.broken) } else { "property holds".into() };
        let status = format!("{:?}, {broken}", g.status);
        drop(g);
        if n > 200_000_000 || n >= cap {
            println!("{label:<36} {n:>12} {:>6} {:>10} {:>10} {:>8} {:<5} {status}", levels, gpu_time.as_millis(), "-", "-", "-");
            continue;
        }
        let t0 = Instant::now();
        let c = explore_until_break(&m, &pred, &Limits { max_states: cap, max_commands: 100_000, threads });
        let cpu_time = t0.elapsed();
        let same = c.complete && c.states.len() == n;
        wrong += !same as usize;
        println!(
            "{label:<36} {n:>12} {:>6} {:>10} {:>10} {:>7.1}x {:<5} {status}",
            levels,
            gpu_time.as_millis(),
            cpu_time.as_millis(),
            cpu_time.as_secs_f64() / gpu_time.as_secs_f64().max(1e-9),
            if same { "yes" } else { "NO" }
        );
    }
    wrong
}
