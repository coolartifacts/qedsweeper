use qedsweeper::abstraction::samples_u32;
use qedsweeper::models::{counter, dma, pages, vtimer};
use qedsweeper::{cases, certify, check_separation, explore, Kind, Limits};

fn limits() -> Limits {
    // Smaller than the default, so that the undecided cases stop quickly.
    Limits { max_states: 200_000, ..Limits::default() }
}

#[test]
fn every_case_gives_the_expected_result() {
    let lim = limits();
    let mut wrong = Vec::new();
    for case in cases::all() {
        // The VMID and dynamic VM cases need up to 60 million states (minutes): run them with the tool.
        if case.name.starts_with("vmid") || case.name.starts_with("dynamic VMs") || case.name.starts_with("SR-IOV") {
            continue;
        }
        // The interrupt, life cycle and proxy models are larger than the test limit.
        let r = if case.name.starts_with("interrupts") || case.name.starts_with("life cycle") || case.name.starts_with("pod groups") || case.name.starts_with("proxy") { (case.run)(&Limits::default()) } else { (case.run)(&lim) };
        if r.kind != case.expected {
            wrong.push(format!("{}: expected {:?}, got {:?} ({})", case.name, case.expected, r.kind, r.detail));
        }
        if r.kind == Kind::Proven {
            assert_eq!(r.certified, Some(true), "{}: proven results must be certified", case.name);
        }
    }
    assert!(wrong.is_empty(), "unexpected results:\n{}", wrong.join("\n"));
}

#[test]
fn there_are_cases_of_all_three_kinds() {
    let kinds: Vec<Kind> = cases::all().iter().map(|c| c.expected).collect();
    for k in [Kind::Proven, Kind::Refuted, Kind::Undecided] {
        assert!(kinds.contains(&k), "no case expects {k:?}");
    }
}

#[test]
fn counterexample_for_the_wrapping_counter_is_shortest() {
    let r = qedsweeper::check_invariant(&counter::Counter { inc: counter::inc_wrapping }, |x| *x <= counter::LIMIT, &limits());
    assert_eq!(r.kind, Kind::Refuted);
    // start, 201 increments: shortened to 5 + note + 5 lines.
    assert!(r.trace.iter().any(|l| l.contains("192 more steps")), "{:?}", r.trace);
    assert!(r.trace.last().unwrap().ends_with("201"));
}

#[test]
fn checker_accepts_a_complete_certificate_and_rejects_a_damaged_one() {
    let m = pages::Pages { physical: 4, wipe: true };
    let r = explore(&m, &limits());
    assert!(r.complete);
    assert!(certify::separation(&m, &r.states).is_ok());

    // Remove one state that is not a start state: the set is no longer closed.
    let mut damaged = r.states.clone();
    damaged.remove(damaged.len() / 2);
    let err = certify::separation(&m, &damaged).unwrap_err();
    assert!(err.contains("missing"), "{err}");

    // Remove the start state.
    let err = certify::closed(&m, &r.states[1..]).unwrap_err();
    assert!(err.contains("start state"), "{err}");
}

#[test]
fn checker_rejects_a_complete_set_whose_property_is_broken() {
    // The DMA model without H-smmu: the set of states is closed, but separation fails.
    let m = dma::Dma { smmu: false };
    let r = explore(&m, &limits());
    assert!(r.complete);
    assert!(certify::closed(&m, &r.states).is_ok());
    assert!(certify::separation(&m, &r.states).is_err());
}

#[test]
fn removing_a_hypothesis_changes_the_result() {
    let lim = limits();
    assert_eq!(check_separation(&vtimer::VTimer { timer_off_on_switch: true }, &lim).kind, Kind::Proven);
    let r = check_separation(&vtimer::VTimer { timer_off_on_switch: false }, &lim);
    assert_eq!(r.kind, Kind::Refuted);
    assert!(r.detail.contains("can tell whether other domains acted"), "{}", r.detail);
    assert!(r.trace.iter().any(|l| l.contains("OnlyFirst")), "{:?}", r.trace);
}

#[test]
fn the_wipe_leak_is_a_real_attack_between_pods() {
    // The quick test fails first on a harmless case (a pod reading its own old data).
    // The exact check must instead find a leak from the other pod.
    let r = check_separation(&pages::Pages { physical: 4, wipe: false }, &limits());
    assert_eq!(r.kind, Kind::Refuted);
    assert!(r.detail.contains("can tell whether other domains acted"), "{}", r.detail);
    assert!(r.trace.iter().any(|l| l.contains("OnlyFirst")), "{:?}", r.trace);
}

#[test]
fn a_false_alarm_of_the_quick_test_can_still_be_proven() {
    // Each pod may read back its own old data: no wipe is needed when every pod has
    // its own physical pages. The quick test complains, the exact check proves it.
    use qedsweeper::Domains;
    struct OwnPages(pages::Pages);
    impl qedsweeper::Model for OwnPages {
        type State = pages::Mem;
        type Cmd = pages::Cmd;
        fn init(&self) -> Vec<pages::Mem> { self.0.init() }
        fn commands(&self) -> Vec<pages::Cmd> { self.0.commands() }
        fn step(&self, s: &pages::Mem, c: &pages::Cmd) -> Option<pages::Mem> {
            // Each pod has its own free list: pod A pages 0 and 1, pod B pages 2 and 3.
            // (Only filtering the shared allocator's choice would leak: the checker found that.)
            match *c {
                pages::Cmd::Map(pod, slot) => {
                    let mut t = s.clone();
                    if t.map[pod as usize][slot].is_some() {
                        return None;
                    }
                    let used: Vec<u8> = t.map[pod as usize].iter().flatten().copied().collect();
                    let base = 2 * pod as u8;
                    let page = (base..base + 2).find(|p| !used.contains(p))?;
                    t.map[pod as usize][slot] = Some(page); // no wipe
                    Some(t)
                }
                _ => self.0.step(s, c),
            }
        }
    }
    impl Domains for OwnPages {
        type Dom = pages::Pod;
        type View = [Option<u8>; pages::SLOTS];
        fn domains(&self) -> Vec<pages::Pod> { self.0.domains() }
        fn actor(&self, c: &pages::Cmd) -> pages::Pod { self.0.actor(c) }
        fn view(&self, s: &pages::Mem, d: pages::Pod) -> Self::View { self.0.view(s, d) }
        fn may_flow(&self, a: pages::Pod, b: pages::Pod) -> bool { self.0.may_flow(a, b) }
    }
    let r = check_separation(&OwnPages(pages::Pages { physical: 4, wipe: false }), &limits());
    assert_eq!(r.kind, Kind::Proven, "{}", r.detail);
    assert!(r.detail.contains("quick test failed"), "{}", r.detail);
    assert_eq!(r.certified, Some(true));
}

#[test]
fn samples_cover_the_boundary() {
    let s = samples_u32(&[8], 100, 1);
    for v in [0, 6, 7, 8, 9, 10, u32::MAX] {
        assert!(s.contains(&v), "missing {v}");
    }
}

#[test]
fn one_thread_and_many_threads_find_the_same_states() {
    let m = pages::Pages { physical: 4, wipe: true };
    let one = explore(&m, &Limits { threads: 1, ..limits() });
    let many = explore(&m, &Limits { threads: 16, ..limits() });
    assert_eq!(one.states, many.states);
}

#[test]
fn packed_model_matches_the_generic_page_model() {
    // The packed model with 2 pods, 2 slots, 4 pages, 1 bit and wipe is the same as pages case 9.
    use qedsweeper::packed::{self, PackedPages, Params};
    let p = Params::new(2, 2, 4, 1, true, true);
    let generic = explore(&pages::Pages { physical: 4, wipe: true }, &limits());
    let packed_generic = explore(&PackedPages(p), &limits());
    let packed_fast = packed::cpu_explore(&p, 1_000_000, 4);
    assert_eq!(generic.states.len(), 3344);
    assert_eq!(packed_generic.states.len(), 3344);
    assert_eq!(packed_fast.states.len(), 3344);
    assert!(certify::invariant(&PackedPages(p), &packed_generic.states, &|s| packed::invariant(&p, *s)).is_ok());
    assert!(packed::certify(&p, &packed_fast.states, 4).is_ok());
}

#[test]
fn packed_checker_rejects_a_damaged_certificate() {
    use qedsweeper::packed::{self, Params};
    let p = Params::new(2, 3, 6, 1, false, true);
    let mut run = packed::cpu_explore(&p, 2_000_000, 4);
    assert!(packed::certify(&p, &run.states, 4).is_ok());
    run.states.remove(run.states.len() / 3);
    assert!(packed::certify(&p, &run.states, 4).is_err());
}

#[test]
fn packed_separation_matches_the_generic_page_model() {
    // The three page cases of the generic prototype, packed: same results with the generic
    // separation check on the packed model, and with the fast pair search.
    use qedsweeper::packed::{self, PackedPages, Params, Status};
    for (physical, wipe, expected) in [(4, true, Kind::Proven), (4, false, Kind::Refuted), (3, true, Kind::Refuted)] {
        let generic = check_separation(&pages::Pages { physical, wipe }, &limits()).kind;
        let p = Params::new(2, 2, physical as i32, 1, wipe, true);
        let on_packed = check_separation(&PackedPages(p), &limits()).kind;
        let mut fast = Kind::Proven;
        for u in 0..2 {
            let r = packed::cpu_separation(&p, u, 1_000_000, 4).unwrap();
            match r.status {
                Status::Violation(_) => fast = Kind::Refuted,
                Status::Overflow => fast = Kind::Undecided,
                Status::Complete => assert!(packed::certify_pairs(&p, u, &r.pairs, 4).is_ok()),
            }
        }
        assert_eq!((generic, on_packed, fast), (expected, expected, expected), "physical {physical}, wipe {wipe}");
    }
}

#[test]
fn pair_checker_rejects_a_damaged_certificate() {
    use qedsweeper::packed::{self, Params};
    let p = Params::new(2, 2, 4, 1, true, true);
    let r = packed::cpu_separation(&p, 1, 1_000_000, 4).unwrap();
    assert!(packed::certify_pairs(&p, 1, &r.pairs, 4).is_ok());
    let mut damaged = r.pairs.clone();
    damaged.remove(damaged.len() / 2);
    assert!(packed::certify_pairs(&p, 1, &damaged, 4).is_err());
}

mod symmetry {
    use qedsweeper::packed::{self, Params, Status};

    fn sorted(v: &[u32]) -> Vec<u32> {
        let mut s = v.to_vec();
        s.sort_unstable();
        s
    }

    #[test]
    fn standard_form_is_the_same_for_every_renaming() {
        let p = Params::new(3, 2, 6, 1, true, true);
        let run = packed::cpu_explore(&p, 2_000_000, 4);
        let mut seed = 99u64;
        for &s in run.states.iter().step_by(97) {
            let c = packed::canon(&p, s);
            assert_eq!(packed::canon(&p, c), c, "standard form is stable");
            for _ in 0..5 {
                let g = packed::random_renaming(&p, &mut seed);
                assert_eq!(packed::canon(&p, packed::apply(&p, &g, s)), c);
            }
        }
    }

    #[test]
    fn reduced_search_expands_to_the_full_search() {
        for p in [Params::new(2, 3, 6, 1, false, true), Params::new(3, 2, 6, 1, true, true), Params::new(3, 2, 4, 1, true, true)] {
            let full = packed::cpu_explore(&p, 5_000_000, 4);
            let red = packed::cpu_explore(&p.with_sym(), 5_000_000, 4);
            assert_eq!(full.status, Status::Complete);
            assert_eq!(red.status, Status::Complete);
            assert!(red.states.len() < full.states.len());
            let expanded: u64 = red.states.iter().map(|&s| packed::orbit_size(&p, s)).sum();
            assert_eq!(expanded, full.states.len() as u64, "{p:?}");
            // Every full state has its standard form in the reduced set.
            let reduced = sorted(&red.states);
            for &s in full.states.iter().step_by(13) {
                assert!(reduced.binary_search(&packed::canon(&p, s)).is_ok());
            }
            assert!(packed::certify(&p.with_sym(), &red.states, 4).is_ok());
            assert!(packed::symmetry_test(&p, &red.states, 2_000, 3).is_ok());
        }
    }

    #[test]
    fn reduced_pairs_expand_to_the_full_pairs_and_give_the_same_verdicts() {
        for (p, proven) in [
            (Params::new(2, 2, 4, 1, true, true), true),
            (Params::new(3, 2, 6, 1, true, true), true),
            (Params::new(2, 2, 4, 1, false, true), false),
            (Params::new(3, 2, 5, 1, true, true), false),
        ] {
            let full = packed::cpu_separation(&p, 0, 20_000_000, 4).unwrap();
            let red = packed::cpu_separation(&p.with_sym(), 0, 20_000_000, 4).unwrap();
            assert_eq!(full.status == Status::Complete, proven, "{p:?}");
            assert_eq!(red.status == Status::Complete, proven, "{p:?}");
            if proven {
                let expanded: u64 = red.pairs.iter().map(|&k| packed::orbit_size_pair(&p, 0, k)).sum();
                assert_eq!(expanded, full.pairs.len() as u64, "{p:?}");
                assert!(packed::certify_pairs(&p.with_sym(), 0, &red.pairs, 4).is_ok());
            } else if let Status::Violation(k) = red.status {
                // The attack, replayed without renaming, really shows a difference to pod A.
                let (s, t) = packed::unpack(red.concrete_end(&p.with_sym(), 0, k as usize));
                assert_ne!(packed::view(&p, 0, s), packed::view(&p, 0, t));
            }
        }
    }

    #[test]
    fn reduced_counterexample_replays_as_a_real_run() {
        let p = Params::new(3, 2, 6, 2, true, false).with_sym();
        let red = packed::cpu_explore(&p, 5_000_000, 4);
        let Status::Violation(k) = red.status else { panic!("expected a violation") };
        assert!(!packed::invariant(&p, red.concrete_end(&p, k as usize)));
        assert!(red.trace(&p, k as usize).len() >= 3);
    }

    #[test]
    fn checker_rejects_a_state_that_is_not_in_standard_form() {
        let p = Params::new(2, 2, 4, 1, true, true).with_sym();
        let mut red = packed::cpu_explore(&p, 1_000_000, 4);
        let s = red.states.iter().copied().find(|&s| {
            let g = [2, 3, 0, 1, 4, 5, 6, 7, 8];
            packed::apply(&p, &g, s) != s
        });
        let s = s.expect("a state that changes when pods are swapped");
        red.states.push(packed::apply(&p, &[2, 3, 0, 1, 4, 5, 6, 7, 8], s));
        assert!(packed::certify(&p, &red.states, 4).is_err());
    }
}

mod class_graph {
    use qedsweeper::packed::{self, Params, Status};

    fn model(vbits: i32, scrub: bool) -> (Params, Params) {
        let mut p = Params::new(2, 2, 4, vbits, true, true).with_prop(3);
        if scrub {
            p = p.with_scrub();
        }
        (p, Params { vbits: 2, ..p })
    }

    #[test]
    fn one_class_is_too_coarse_and_the_bad_path_does_not_replay() {
        let (p, real) = model(0, true);
        let run = packed::cpu_explore(&p, 1_000_000, 4);
        let Status::Violation(k) = run.status else { panic!("expected a bad class") };
        let states = packed::replay_classes(&p, &real, &run.commands_to(k as usize)).unwrap();
        assert!(packed::invariant(&real, *states.last().unwrap()), "not a real attack");
    }

    #[test]
    fn two_classes_prove_it_and_the_checker_accepts() {
        let (p, _) = model(1, true);
        let run = packed::cpu_explore(&p, 1_000_000, 4);
        assert_eq!(run.status, Status::Complete);
        assert!(packed::certify(&p, &run.states, 4).is_ok());
    }

    #[test]
    fn without_scrub_the_bad_path_replays_with_real_values() {
        let (p, real) = model(1, false);
        let run = packed::cpu_explore(&p, 1_000_000, 4);
        let Status::Violation(k) = run.status else { panic!("expected a violation") };
        let cmds = run.commands_to(k as usize);
        let states = packed::replay_classes(&p, &real, &cmds).unwrap();
        assert!(!packed::invariant(&real, *states.last().unwrap()));
        assert_eq!(cmds.len(), 3, "map, write, unmap");
    }

    #[test]
    fn class_graph_covers_every_real_value() {
        // Every real run (values 0..3) maps onto a run of the class graph (0 / not 0).
        let (abs, real) = model(1, true);
        let run = packed::cpu_explore(&real, 1_000_000, 4);
        let classes = packed::cpu_explore(&abs, 1_000_000, 4);
        let mut set = classes.states.clone();
        set.sort_unstable();
        let nf = real.fields();
        for &s in &run.states {
            let mut a = s & ((1u32 << (3 * nf)) - 1);
            for m in 0..real.pages as u32 {
                if (s >> (3 * nf + 2 * m)) & 3 != 0 {
                    a |= 1 << (3 * nf + m);
                }
            }
            assert!(set.binary_search(&a).is_ok());
        }
    }
}

mod value_patterns {
    use qedsweeper::packed::{self, Params, Status};

    #[test]
    fn every_pair_with_real_values_has_its_pattern_in_the_reduced_search() {
        // Real values 0..7, no reduction, against the same model stored by value patterns.
        let p = Params::new(2, 1, 2, 3, true, true);
        let full = packed::cpu_separation(&p, 0, 5_000_000, 4).unwrap();
        let red = packed::cpu_separation(&p.with_vcanon(), 0, 5_000_000, 4).unwrap();
        assert_eq!(full.status, Status::Complete);
        assert_eq!(red.status, Status::Complete);
        assert!(red.pairs.len() * 10 < full.pairs.len());
        let mut set = red.pairs.clone();
        set.sort_unstable();
        for &k in &full.pairs {
            let (s, t) = packed::unpack(k);
            let (a, b) = packed::canon_values(&p, s, t);
            assert!(set.binary_search(&packed::pack(a, b)).is_ok());
        }
        assert!(packed::certify_pairs(&p.with_vcanon(), 0, &red.pairs, 4).is_ok());
    }

    #[test]
    fn leak_found_on_patterns_replays_with_real_values() {
        let p = Params::new(2, 2, 4, 4, false, true).with_vcanon();
        let red = packed::cpu_separation(&p, 0, 5_000_000, 4).unwrap();
        let Status::Violation(k) = red.status else { panic!("expected a leak") };
        let (s, t) = packed::unpack(red.concrete_end(&p, 0, k as usize));
        assert_ne!(packed::view(&p, 0, s), packed::view(&p, 0, t));
    }
}
