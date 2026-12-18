//! GPU tests. Run with: cargo test --release --features gpu
#![cfg(feature = "gpu")]

use qedsweeper::gpu;
use qedsweeper::packed::{self, Params, Status};

fn sorted(v: &[u32]) -> Vec<u32> {
    let mut s = v.to_vec();
    s.sort_unstable();
    s
}

#[test]
fn gpu_and_rust_step_functions_agree_on_every_command() {
    // States reached by the CPU, so that they are valid; then every command on the GPU and in Rust.
    for p in [
        Params::new(2, 3, 6, 2, false, true),
        Params::new(3, 2, 6, 2, true, false),
        Params::new(3, 2, 6, 1, true, true).with_scrub().with_prop(3),
        Params::new(3, 2, 6, 0, true, true).with_scrub().with_prop(3),
    ] {
        let run = packed::cpu_explore(&p, 200_000, 4);
        for c in 0..p.commands() {
            let on_gpu = gpu::step_batch(&p, &run.states, c).unwrap();
            for (i, &s) in run.states.iter().enumerate() {
                assert_eq!(on_gpu[i], packed::step(&p, s, c), "state {s:#x}, command {c}");
            }
        }
    }
}

#[test]
fn gpu_and_cpu_find_the_same_states() {
    let p = Params::new(2, 3, 6, 1, false, true);
    let (g, _) = gpu::explore(&p, 10_000_000).unwrap();
    let c = packed::cpu_explore(&p, 10_000_000, 8);
    assert_eq!(g.status, Status::Complete);
    assert_eq!(c.status, Status::Complete);
    assert_eq!(sorted(&g.states), sorted(&c.states));
    assert!(packed::certify(&p, &g.states, 8).is_ok());
}

#[test]
fn gpu_finds_the_allocator_bug_with_a_valid_trace() {
    let p = Params::new(3, 2, 6, 2, true, false);
    let (g, _) = gpu::explore(&p, 10_000_000).unwrap();
    let Status::Violation(k) = g.status else { panic!("expected a violation, got {:?}", g.status) };
    // Replay the trace on the CPU: every step must be a real step, and the end must break the property.
    let mut path = vec![k as usize];
    while *path.last().unwrap() != 0 {
        path.push(g.parent[*path.last().unwrap()] as usize);
    }
    path.reverse();
    let mut s = g.states[0];
    for &i in &path[1..] {
        s = packed::step(&p, s, g.cmd[i] as u32).expect("enabled step");
        assert_eq!(s, g.states[i]);
    }
    assert!(!packed::invariant(&p, s));
}

#[test]
fn gpu_reports_when_the_capacity_is_reached() {
    let p = Params::new(2, 3, 7, 2, false, true);
    let (g, _) = gpu::explore(&p, 1_000_000).unwrap();
    assert_eq!(g.status, Status::Overflow);
    assert_eq!(g.states.len(), 1_000_000);
}

#[test]
fn gpu_and_cpu_separation_agree_and_are_certified() {
    let p = Params::new(2, 3, 6, 1, true, true);
    for u in 0..2 {
        let (g, _) = gpu::separation(&p, u, 50_000_000).unwrap();
        let c = packed::cpu_separation(&p, u, 50_000_000, 8).unwrap();
        assert_eq!(g.status, Status::Complete);
        assert_eq!(c.status, Status::Complete);
        let (mut a, mut b) = (g.pairs.clone(), c.pairs.clone());
        a.sort_unstable();
        b.sort_unstable();
        assert_eq!(a, b);
        assert!(packed::certify_pairs(&p, u, &g.pairs, 8).is_ok());
    }
}

#[test]
fn gpu_separation_attack_replays_on_the_cpu() {
    // No wipe: pod B sees old data of pod A.
    let p = Params::new(2, 2, 4, 1, false, true);
    let mut found = false;
    for u in 0..2 {
        let (g, _) = gpu::separation(&p, u, 1_000_000).unwrap();
        let Status::Violation(k) = g.status else { continue };
        found = true;
        let mut path = vec![k as usize];
        while *path.last().unwrap() != 0 {
            path.push(g.parent[*path.last().unwrap()] as usize);
        }
        path.reverse();
        let mut key = g.pairs[0];
        for &i in &path[1..] {
            key = packed::pair_step(&p, u, key, g.cmd[i] as u32).expect("enabled step");
            assert_eq!(key, g.pairs[i]);
        }
        let (s, t) = packed::unpack(key);
        assert_ne!(packed::view(&p, u, s), packed::view(&p, u, t));
    }
    assert!(found, "expected an attack");
}

#[test]
fn gpu_and_cpu_standard_forms_agree() {
    for p in [Params::new(2, 3, 6, 1, false, true).with_sym(), Params::new(3, 2, 6, 1, true, true).with_sym()] {
        let (g, _) = gpu::explore(&p, 10_000_000).unwrap();
        let c = packed::cpu_explore(&p, 10_000_000, 8);
        assert_eq!(g.status, Status::Complete);
        assert_eq!(sorted(&g.states), sorted(&c.states));
        let (gp, _) = gpu::separation(&p, 0, 10_000_000).unwrap();
        let cp = packed::cpu_separation(&p, 0, 10_000_000, 8).unwrap();
        let (mut a, mut b) = (gp.pairs.clone(), cp.pairs.clone());
        a.sort_unstable();
        b.sort_unstable();
        assert_eq!(a, b);
    }
}

#[test]
fn gpu_and_cpu_agree_on_the_class_graph() {
    let p = Params::new(3, 2, 6, 1, true, true).with_scrub().with_prop(3);
    let (g, _) = gpu::explore(&p, 10_000_000).unwrap();
    let c = packed::cpu_explore(&p, 10_000_000, 8);
    assert_eq!(g.status, Status::Complete);
    assert_eq!(sorted(&g.states), sorted(&c.states));
    let bad = Params::new(3, 2, 6, 1, true, true).with_prop(3);
    let (g, _) = gpu::explore(&bad, 10_000_000).unwrap();
    assert!(matches!(g.status, Status::Violation(_)));
}
