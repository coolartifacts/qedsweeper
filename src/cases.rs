//! The test cases, each with its expected result. Used by `main` and by the tests.

use crate::abstraction::{class_test, samples_u32};
use crate::models::joining::Joining as J;
use crate::models::lifecycle::Lifecycle as L;
use crate::models::groups::Groups as G;
use crate::models::vmid::Vmids as V;
use crate::models::dynvm::{Dom as DD, DynVm as DV};
use crate::models::sriov::{Dom as SD, Sriov as SR};
use crate::models::proxy::{Dom as PD, Proxy as PX, Senders};
use crate::models::{bounds, counter, dma, irq, pages, vtimer};
use crate::{all_counterexamples, check_invariant, check_secret, check_separation, Kind, Limits, Report};

pub struct Case {
    pub name: &'static str,
    pub layer: &'static str,
    pub property: &'static str,
    pub expected: Kind,
    pub run: fn(&Limits) -> Report,
}

pub fn all() -> Vec<Case> {
    vec![
        // ---- Trivial Rust functions ----
        Case {
            name: "counter, saturating",
            layer: "single function",
            property: "never above 200",
            expected: Kind::Proven,
            run: |l| check_invariant(&counter::Counter { inc: counter::inc_saturating }, |x| *x <= counter::LIMIT, l),
        },
        Case {
            name: "counter, wrapping",
            layer: "single function",
            property: "never above 200",
            expected: Kind::Refuted,
            run: |l| check_invariant(&counter::Counter { inc: counter::inc_wrapping }, |x| *x <= counter::LIMIT, l),
        },
        Case {
            name: "32-bit counter",
            layer: "single function",
            property: "never reaches the maximum (true)",
            expected: Kind::Undecided,
            run: |l| check_invariant(&counter::Wide, |x| *x < u32::MAX, l),
        },
        // ---- Values in classes ----
        Case {
            name: "read, every index value",
            layer: "single function",
            property: "never panics (true)",
            expected: Kind::Undecided,
            run: |l| check_invariant(&bounds::Concrete { read: bounds::read_checked }, |o| *o != bounds::Outcome::Panicked, l),
        },
        Case {
            name: "read, right classes",
            layer: "single function",
            property: "never panics",
            expected: Kind::Proven,
            run: |l| with_classes(bounds::read_checked, bounds::class_exact, bounds::rep_exact, l),
        },
        Case {
            name: "read off by one, right classes",
            layer: "single function",
            property: "never panics",
            expected: Kind::Refuted,
            run: |l| with_classes(bounds::read_off_by_one, bounds::class_exact, bounds::rep_exact, l),
        },
        Case {
            name: "read, classes too coarse",
            layer: "single function",
            property: "never panics (true)",
            expected: Kind::Undecided,
            run: |l| with_classes(bounds::read_checked, bounds::class_too_coarse, bounds::rep_too_coarse, l),
        },
        Case {
            name: "read off by one, classes too coarse",
            layer: "single function",
            property: "never panics",
            expected: Kind::Refuted,
            run: |l| with_classes(bounds::read_off_by_one, bounds::class_too_coarse, bounds::rep_too_coarse, l),
        },
        // ---- Layer L2: VM manager ----
        Case {
            name: "pages: wipe, fixed memory per pod",
            layer: "L2 VM manager (P4)",
            property: "pods separated",
            expected: Kind::Proven,
            run: |l| check_separation(&pages::Pages { physical: 4, wipe: true }, l),
        },
        Case {
            name: "pages: no wipe",
            layer: "L2 VM manager (P4)",
            property: "pods separated",
            expected: Kind::Refuted,
            run: |l| check_separation(&pages::Pages { physical: 4, wipe: false }, l),
        },
        Case {
            name: "pages: wipe, shared memory",
            layer: "L2 VM manager (P4)",
            property: "pods separated",
            expected: Kind::Refuted,
            run: |l| check_separation(&pages::Pages { physical: 3, wipe: true }, l),
        },
        // ---- Layer L2 on hypotheses from layer L1 ----
        Case {
            name: "timer, with H-timer",
            layer: "L2 on L1 hypothesis",
            property: "VMs separated",
            expected: Kind::Proven,
            run: |l| check_separation(&vtimer::VTimer { timer_off_on_switch: true }, l),
        },
        Case {
            name: "timer, without H-timer",
            layer: "L2 on L1 hypothesis",
            property: "VMs separated",
            expected: Kind::Refuted,
            run: |l| check_separation(&vtimer::VTimer { timer_off_on_switch: false }, l),
        },
        // ---- Interrupts of three VMs on one core (qed8s OP1) ----
        Case {
            name: "interrupts, all rules",
            layer: "L2 on L1 hypotheses",
            property: "VMs and driver separated",
            expected: Kind::Proven,
            run: |l| check_separation(&irq::Irq::all_rules(), l),
        },
        Case {
            name: "interrupts, without H-timer",
            layer: "L2 on L1 hypotheses",
            property: "VMs and driver separated",
            expected: Kind::Refuted,
            run: |l| check_separation(&irq::Irq { timer_switch: false, ..irq::Irq::all_rules() }, l),
        },
        Case {
            name: "interrupts, without H-mask",
            layer: "L2 on L1 hypotheses",
            property: "VMs and driver separated",
            expected: Kind::Refuted,
            run: |l| check_separation(&irq::Irq { mask_switch: false, ..irq::Irq::all_rules() }, l),
        },
        Case {
            name: "interrupts, without H-lr",
            layer: "L2 on L1 hypotheses",
            property: "VMs and driver separated",
            expected: Kind::Refuted,
            run: |l| check_separation(&irq::Irq { lr_switch: false, ..irq::Irq::all_rules() }, l),
        },
        Case {
            name: "interrupts, device irq at any time",
            layer: "L2 on L1 hypotheses",
            property: "VMs and driver separated",
            expected: Kind::Refuted,
            run: |l| check_separation(&irq::Irq { only_running: false, ..irq::Irq::all_rules() }, l),
        },
        // ---- Pod life cycle (qed8s O1, O3, O5, O6, P6), on the design ----
        Case {
            name: "life cycle, rules of the spec",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Proven,
            run: |l| check_invariant(&L::spec(), L::spec_ok, l),
        },
        Case {
            name: "life cycle, old O5, as it was stated",
            layer: "orchestrator design",
            property: "old O5: desired when check began",
            expected: Kind::Proven,
            run: |l| check_invariant(&L::old_spec(), L::old_o5_ok, l),
        },
        Case {
            name: "life cycle, old O5 against design rule 8",
            layer: "orchestrator design",
            property: "no start after a committed delete",
            expected: Kind::Refuted,
            run: |l| check_invariant(&L::old_spec(), L::spec_ok, l),
        },
        Case {
            name: "life cycle, no used-ID check",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Refuted,
            run: |l| check_invariant(&L { used_check: false, ..L::spec() }, L::spec_ok, l),
        },
        Case {
            name: "life cycle, used-ID check only for exec",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Proven,
            run: |l| check_invariant(&L { used_check_exec_only: true, ..L::spec() }, L::spec_ok, l),
        },
        Case {
            name: "life cycle, no version check",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Proven,
            run: |l| check_invariant(&L { version_check: false, ..L::spec() }, L::spec_ok, l),
        },
        Case {
            name: "life cycle, no used-ID and no version check",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Refuted,
            run: |l| check_invariant(&L { used_check: false, version_check: false, ..L::spec() }, L::spec_ok, l),
        },
        Case {
            name: "life cycle, object IDs reused",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Refuted,
            run: |l| check_invariant(&L { no_id_reuse: false, ..L::spec() }, L::spec_ok, l),
        },
        Case {
            name: "life cycle, no key check",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Refuted,
            run: |l| check_invariant(&L { key_check: false, ..L::spec() }, L::spec_ok, l),
        },
        Case {
            name: "life cycle, node agent uses a cache",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Proven,
            run: |l| check_invariant(&L { fresh_read: false, ..L::spec() }, L::spec_ok, l),
        },
        Case {
            name: "life cycle, cache with the old O5",
            layer: "orchestrator design",
            property: "old O5: desired when check began",
            expected: Kind::Refuted,
            run: |l| check_invariant(&L { fresh_read: false, ..L::old_spec() }, L::old_o5_ok, l),
        },
        Case {
            name: "life cycle, restart keeps instance ID",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Refuted,
            run: |l| check_invariant(&L { new_instance_ids: false, ..L::spec() }, L::spec_ok, l),
        },
        Case {
            name: "life cycle, delivered requests forgotten",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Refuted,
            run: |l| check_invariant(&L { remember_delivered: false, ..L::spec() }, L::spec_ok, l),
        },
        Case {
            name: "life cycle, exec not checked in the log",
            layer: "orchestrator design",
            property: "O1a-c, O5, O6, P6",
            expected: Kind::Refuted,
            run: |l| check_invariant(&L { exec_committed: false, ..L::spec() }, L::spec_ok, l),
        },
        // ---- Joining networks and volumes (qed8s O9), on the design ----
        Case {
            name: "joining, rules of the spec",
            layer: "orchestrator design",
            property: "O1a-b, O9",
            expected: Kind::Proven,
            run: |l| check_invariant(&J::spec(), J::spec_ok, l),
        },
        Case {
            name: "joining, old O9, as it was stated",
            layer: "orchestrator design",
            property: "old O9: joined when check began",
            expected: Kind::Proven,
            run: |l| check_invariant(&J::old_spec(), J::old_ok, l),
        },
        Case {
            name: "joining, old O9 against the design",
            layer: "orchestrator design",
            property: "no connect after a withdrawal",
            expected: Kind::Refuted,
            run: |l| check_invariant(&J::old_spec(), J::spec_ok, l),
        },
        Case {
            name: "joining, approval not checked for owner",
            layer: "orchestrator design",
            property: "O1a-b, O9",
            expected: Kind::Refuted,
            run: |l| check_invariant(&J { owner_check: false, ..J::spec() }, J::spec_ok, l),
        },
        Case {
            name: "joining, no used-ID check",
            layer: "orchestrator design",
            property: "O1a-b, O9",
            expected: Kind::Proven,
            run: |l| check_invariant(&J { used_check: false, ..J::spec() }, J::spec_ok, l),
        },
        Case {
            name: "joining, no used-ID check, IDs reused",
            layer: "orchestrator design",
            property: "O1a-b, O9",
            expected: Kind::Refuted,
            run: |l| check_invariant(&J { used_check: false, no_id_reuse: false, ..J::spec() }, J::spec_ok, l),
        },
        Case {
            name: "joining, node agent uses a cache",
            layer: "orchestrator design",
            property: "O1a-b, O9",
            expected: Kind::Proven,
            run: |l| check_invariant(&J { fresh_read: false, ..J::spec() }, J::spec_ok, l),
        },
        Case {
            name: "joining, cache with the old O9",
            layer: "orchestrator design",
            property: "old O9: joined when check began",
            expected: Kind::Refuted,
            run: |l| check_invariant(&J { fresh_read: false, ..J::old_spec() }, J::old_ok, l),
        },
        Case {
            name: "DMA, with H-smmu",
            layer: "L2 on L1 hypothesis",
            property: "pod and driver separated",
            expected: Kind::Proven,
            run: |l| check_separation(&dma::Dma { smmu: true }, l),
        },
        Case {
            name: "DMA, without H-smmu",
            layer: "L2 on L1 hypothesis",
            property: "pod and driver separated",
            expected: Kind::Refuted,
            run: |l| check_separation(&dma::Dma { smmu: false }, l),
        },
        // ---- Pod groups (qed8s D12), on the design ----
        Case {
            name: "pod groups, rules of the spec",
            layer: "orchestrator design",
            property: "O13a-d (D12)",
            expected: Kind::Proven,
            run: |l| check_invariant(&G::spec(), G::ok, l),
        },
        Case {
            name: "pod groups, pods join running VMs",
            layer: "orchestrator design",
            property: "O13a-d (D12)",
            expected: Kind::Proven,
            run: |l| check_invariant(&G::with_add(), G::ok, l),
        },
        Case {
            name: "pod groups, join without approval check",
            layer: "orchestrator design",
            property: "O13a-d (D12)",
            expected: Kind::Refuted,
            run: |l| check_invariant(&G { add_rechecks_join: false, ..G::with_add() }, G::ok, l),
        },
        Case {
            name: "pod groups, no owner check",
            layer: "orchestrator design",
            property: "O13a-d (D12)",
            expected: Kind::Refuted,
            run: |l| check_invariant(&G { owner_check: false, ..G::spec() }, G::ok, l),
        },
        Case {
            name: "pod groups, start checks only the group",
            layer: "orchestrator design",
            property: "O13a-d (D12)",
            expected: Kind::Refuted,
            run: |l| check_invariant(&G { start_checks_members: false, ..G::spec() }, G::ok, l),
        },
        Case {
            name: "pod groups, approval for one pod",
            layer: "orchestrator design",
            property: "O13a-d (D12)",
            expected: Kind::Refuted,
            run: |l| check_invariant(&G { group_consent: false, ..G::spec() }, G::ok, l),
        },
        Case {
            name: "pod groups, guest stops removed pods",
            layer: "orchestrator design",
            property: "O13a-d (D12)",
            expected: Kind::Refuted,
            run: |l| check_invariant(&G { restart_on_change: false, ..G::spec() }, G::ok, l),
        },
        // ---- Dynamic VMs on seL4: conditions for confidentiality (docs/plans/dynamic-vms.md) ----
        Case {
            name: "dynamic VMs, all conditions, separation",
            layer: "seL4 + VM manager",
            property: "no owner affects other side",
            expected: Kind::Proven,
            run: |l| check_separation(&DV::correct(), l),
        },
        Case {
            name: "dynamic VMs, all conditions, secrecy",
            layer: "seL4 + VM manager",
            property: "nobody sees Y's data",
            expected: Kind::Proven,
            run: |l| check_secret(&DV::correct(), DV::vary_y, vec![DD::X, DD::N, DD::C], l),
        },
        Case {
            name: "dynamic VMs, all conditions, structure",
            layer: "seL4 + VM manager",
            property: "P2: own frames only, N only virtio",
            expected: Kind::Proven,
            run: |l| {
                let m = DV::correct();
                check_invariant(&m, |s| m.structure(s), l)
            },
        },
        Case {
            name: "dynamic VMs, crypto without padding, separation",
            layer: "seL4 + VM manager",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&DV { pad: false, ..DV::correct() }, l),
        },
        Case {
            name: "dynamic VMs, retype without zeroing",
            layer: "seL4 + VM manager",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&DV { zero_on_retype: false, ..DV::correct() }, l),
        },
        Case {
            name: "dynamic VMs, one shared memory pool",
            layer: "seL4 + VM manager",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&DV { region_per_slot: false, ..DV::correct() }, l),
        },
        Case {
            name: "dynamic VMs, shrink without revoke, structure",
            layer: "seL4 + VM manager",
            property: "P2: own frames only, N only virtio",
            expected: Kind::Refuted,
            run: |l| {
                let m = DV { revoke_on_shrink: false, ..DV::correct() };
                check_invariant(&m, |s| m.structure(s), l)
            },
        },
        // The stale mapping reaches only frames of the pod's own region, which only this pod
        // uses while it runs, and destroy removes it: P2 breaks, separation does not. The quick
        // test fails (a later Grow depends on whether the stale frame is free, which the pod
        // does not see); the exact check proves it.
        Case {
            name: "dynamic VMs, shrink without revoke, separation",
            layer: "seL4 + VM manager",
            property: "no owner affects other side",
            expected: Kind::Proven,
            run: |l| check_separation(&DV { revoke_on_shrink: false, ..DV::correct() }, l),
        },
        Case {
            name: "dynamic VMs, N keeps its mapping, structure",
            layer: "seL4 + VM manager",
            property: "P2: own frames only, N only virtio",
            expected: Kind::Refuted,
            run: |l| {
                let m = DV { revoke_n_on_destroy: false, ..DV::correct() };
                check_invariant(&m, |s| m.structure(s), l)
            },
        },
        Case {
            name: "dynamic VMs, N keeps its mapping, secrecy",
            layer: "seL4 + VM manager",
            property: "nobody sees Y's data",
            expected: Kind::Refuted,
            run: |l| check_secret(&DV { revoke_n_on_destroy: false, ..DV::correct() }, DV::vary_y, vec![DD::X, DD::N, DD::C], l),
        },
        Case {
            name: "dynamic VMs, N gets pod memory, secrecy",
            layer: "seL4 + VM manager",
            property: "nobody sees Y's data",
            expected: Kind::Refuted,
            run: |l| check_secret(&DV { n_gets_virtio_only: false, ..DV::correct() }, DV::vary_y, vec![DD::X, DD::N, DD::C], l),
        },
        Case {
            name: "dynamic VMs, pod holds untyped, structure",
            layer: "seL4 + VM manager",
            property: "P2: own frames only, N only virtio",
            expected: Kind::Refuted,
            run: |l| {
                let m = DV { interface_caps_only: false, ..DV::correct() };
                check_invariant(&m, |s| m.structure(s), l)
            },
        },
        Case {
            name: "dynamic VMs, pod holds untyped, separation",
            layer: "seL4 + VM manager",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&DV { interface_caps_only: false, ..DV::correct() }, l),
        },
        Case {
            name: "dynamic VMs, without crypto, separation",
            layer: "seL4 + VM manager",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&DV { crypto: false, pad: false, ..DV::correct() }, l),
        },
        Case {
            name: "dynamic VMs, without crypto, secrecy",
            layer: "seL4 + VM manager",
            property: "nobody sees Y's data",
            expected: Kind::Refuted,
            run: |l| check_secret(&DV { crypto: false, ..DV::correct() }, DV::vary_y, vec![DD::X, DD::N, DD::C], l),
        },
        // ---- A node VM per security group, without padding ----
        Case {
            name: "dynamic VMs, N per group, no padding, separation",
            layer: "seL4 + VM manager",
            property: "no group affects the other",
            expected: Kind::Proven,
            run: |l| check_separation(&DV::per_group(), l),
        },
        Case {
            name: "dynamic VMs, N per group, no padding, secrecy",
            layer: "seL4 + VM manager",
            property: "nobody sees Y's data",
            expected: Kind::Proven,
            run: |l| check_secret(&DV::per_group(), DV::vary_y, vec![DD::X, DD::N, DD::NY, DD::C], l),
        },
        Case {
            name: "dynamic VMs, N per group, structure",
            layer: "seL4 + VM manager",
            property: "P2: own frames only, each N only its group's virtio",
            expected: Kind::Proven,
            run: |l| {
                let m = DV::per_group();
                check_invariant(&m, |s| m.structure(s), l)
            },
        },
        Case {
            name: "dynamic VMs, N per group, N keeps its mapping, separation",
            layer: "seL4 + VM manager",
            property: "no group affects the other",
            expected: Kind::Refuted,
            run: |l| check_separation(&DV { revoke_n_on_destroy: false, ..DV::per_group() }, l),
        },
        // Crypto is not needed to separate the groups (each N stays in its group); it is still
        // needed so that the N of a group does not read its own pods' data (P5).
        Case {
            name: "dynamic VMs, N per group, without crypto, separation",
            layer: "seL4 + VM manager",
            property: "no group affects the other",
            expected: Kind::Proven,
            run: |l| check_separation(&DV { crypto: false, ..DV::per_group() }, l),
        },
        Case {
            name: "dynamic VMs, N per group, without crypto, secrecy",
            layer: "seL4 + VM manager",
            property: "nobody sees Y's data",
            expected: Kind::Refuted,
            run: |l| check_secret(&DV { crypto: false, ..DV::per_group() }, DV::vary_y, vec![DD::X, DD::N, DD::NY, DD::C], l),
        },
        // ---- The proxy on pod I/O: pseudonyms (docs/plans/dynamic-vms.md) ----
        Case {
            name: "proxy, fixed pseudonyms, senders",
            layer: "crypto component",
            property: "N and Y cannot tell who sent",
            expected: Kind::Refuted,
            run: |l| {
                let p = Senders { m: PX::fixed_pseudonyms() };
                check_invariant(&p, |s| p.same_views(s), l)
            },
        },
        Case {
            name: "proxy, fixed pseudonyms, separation",
            layer: "crypto component",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&PX::fixed_pseudonyms(), l),
        },
        Case {
            name: "proxy, fresh pseudonyms, senders",
            layer: "crypto component",
            property: "N and Y cannot tell who sent",
            expected: Kind::Proven,
            run: |l| {
                let p = Senders { m: PX::fresh_pseudonyms() };
                check_invariant(&p, |s| p.same_views(s), l)
            },
        },
        Case {
            name: "proxy, fresh pseudonyms, fixed order, senders",
            layer: "crypto component",
            property: "N and Y cannot tell who sent",
            expected: Kind::Refuted,
            run: |l| {
                let p = Senders { m: PX { shuffle: false, ..PX::fresh_pseudonyms() } };
                check_invariant(&p, |s| p.same_views(s), l)
            },
        },
        Case {
            name: "proxy, fresh pseudonyms, secrecy",
            layer: "crypto component",
            property: "nobody sees X's data",
            expected: Kind::Proven,
            run: |l| check_secret(&PX { values: 2, ..PX::fresh_pseudonyms() }, PX::vary_x, vec![PD::Y, PD::Z, PD::N], l),
        },
        // The total number of messages is still visible to N, which can act on it.
        Case {
            name: "proxy, fresh pseudonyms, separation",
            layer: "crypto component",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&PX::fresh_pseudonyms(), l),
        },
        Case {
            name: "proxy, fixed rate, separation",
            layer: "crypto component",
            property: "no owner affects other side",
            expected: Kind::Proven,
            run: |l| check_separation(&PX::fixed_rate(), l),
        },
        // ---- SR-IOV virtual functions for pod I/O (qed8s D11, P4, P8, X11, X12) ----
        Case {
            name: "SR-IOV, all conditions, separation",
            layer: "seL4 + VM manager + device",
            property: "no owner affects other side",
            expected: Kind::Proven,
            run: |l| check_separation(&SR::correct(), l),
        },
        Case {
            name: "SR-IOV, all conditions, secrecy",
            layer: "seL4 + VM manager + device",
            property: "nobody sees X's data",
            expected: Kind::Proven,
            run: |l| check_secret(&SR::correct(), SR::vary_x, vec![SD::Y, SD::N, SD::C], l),
        },
        Case {
            name: "SR-IOV, all conditions, structure",
            layer: "seL4 + VM manager + device",
            property: "P8: bindings belong to the pod",
            expected: Kind::Proven,
            run: |l| check_invariant(&SR::correct(), SR::structure, l),
        },
        Case {
            name: "SR-IOV, no binding check, separation",
            layer: "seL4 + VM manager + device",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&SR { check_bind: false, ..SR::correct() }, l),
        },
        Case {
            name: "SR-IOV, no binding check, secrecy",
            layer: "seL4 + VM manager + device",
            property: "nobody sees X's data",
            expected: Kind::Proven,
            run: |l| check_secret(&SR { check_bind: false, ..SR::correct() }, SR::vary_x, vec![SD::Y, SD::N, SD::C], l),
        },
        // Found by the first run: if the key follows the binding N proposed, a wrong binding
        // gives the other owner's key too, and device encryption does not help.
        Case {
            name: "SR-IOV, no binding check, key follows binding, secrecy",
            layer: "seL4 + VM manager + device",
            property: "nobody sees X's data",
            expected: Kind::Refuted,
            run: |l| check_secret(&SR { check_bind: false, key_from_table: false, ..SR::correct() }, SR::vary_x, vec![SD::Y, SD::N, SD::C], l),
        },
        Case {
            name: "SR-IOV, no binding check, no device crypto, secrecy",
            layer: "seL4 + VM manager + device",
            property: "nobody sees X's data",
            expected: Kind::Refuted,
            run: |l| check_secret(&SR { check_bind: false, inline_crypto: false, ..SR::correct() }, SR::vary_x, vec![SD::Y, SD::N, SD::C], l),
        },
        Case {
            name: "SR-IOV, no DMA check, secrecy",
            layer: "seL4 + VM manager + device",
            property: "nobody sees X's data",
            expected: Kind::Refuted,
            run: |l| check_secret(&SR { check_dma: false, ..SR::correct() }, SR::vary_x, vec![SD::Y, SD::N, SD::C], l),
        },
        Case {
            name: "SR-IOV, PF may attach namespaces, separation",
            layer: "seL4 + VM manager + device",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&SR { check_pf: false, ..SR::correct() }, l),
        },
        Case {
            name: "SR-IOV, no unbind on destroy, secrecy",
            layer: "seL4 + VM manager + device",
            property: "nobody sees X's data",
            expected: Kind::Refuted,
            run: |l| check_secret(&SR { unbind_on_destroy: false, ..SR::correct() }, SR::vary_x, vec![SD::Y, SD::N, SD::C], l),
        },
        Case {
            name: "SR-IOV, no reset on assign, secrecy",
            layer: "seL4 + VM manager + device",
            property: "nobody sees X's data",
            expected: Kind::Refuted,
            run: |l| check_secret(&SR { reset_on_assign: false, ..SR::correct() }, SR::vary_x, vec![SD::Y, SD::N, SD::C], l),
        },
        Case {
            name: "SR-IOV, no device crypto, separation",
            layer: "seL4 + VM manager + device",
            property: "no owner affects other side",
            expected: Kind::Proven,
            run: |l| check_separation(&SR { inline_crypto: false, ..SR::correct() }, l),
        },
        Case {
            name: "SR-IOV, counter shown to functions, separation",
            layer: "seL4 + VM manager + device",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&SR { counter_to_functions: true, ..SR::correct() }, l),
        },
        Case {
            name: "SR-IOV, PF shows statistics, separation",
            layer: "seL4 + VM manager + device",
            property: "no owner affects other side",
            expected: Kind::Refuted,
            run: |l| check_separation(&SR { counter_to_pf: true, ..SR::correct() }, l),
        },
        // ---- Real code: Linux KVM arm64 VMID allocator (arch/arm64/kvm/vmid.c) ----
        Case {
            name: "vmid, Linux after fa808ed4, isolation",
            layer: "real code (Linux)",
            property: "no VMID 0, no other VM's TLB entries",
            expected: Kind::Proven,
            run: |l| check_invariant(&V::fixed(), V::isolated, l),
        },
        Case {
            name: "vmid, Linux before fa808ed4, isolation",
            layer: "real code (Linux)",
            property: "no VMID 0, no other VM's TLB entries",
            expected: Kind::Refuted,
            run: |l| {
                let m = V::before_fix();
                all_counterexamples(&m, V::isolated, |b, c, a| m.kind(b, c, a), l)
            },
        },
        Case {
            name: "vmid, Linux after fa808ed4, unique VMIDs",
            layer: "real code (Linux)",
            property: "no two VMs share a current VMID",
            expected: Kind::Proven,
            run: |l| check_invariant(&V::fixed(), V::unique, l),
        },
        Case {
            name: "vmid, Linux after fa808ed4, not shared",
            layer: "real code (Linux)",
            property: "no two VMs run with one index",
            expected: Kind::Proven,
            run: |l| check_invariant(&V::fixed(), V::not_shared, l),
        },
        Case {
            // Redundant with sequentially consistent memory: the cmpxchg returns 0 and the
            // code takes the locked path anyway.
            name: "vmid, without the old_active != 0 check",
            layer: "real code (Linux)",
            property: "no VMID 0, no other VM's TLB entries",
            expected: Kind::Proven,
            run: |l| check_invariant(&V { check_old_nonzero: false, ..V::fixed() }, V::isolated, l),
        },
        Case {
            name: "vmid, without TLB flush on rollover",
            layer: "real code (Linux)",
            property: "no VMID 0, no other VM's TLB entries",
            expected: Kind::Refuted,
            run: |l| {
                let m = V { tlbi_on_rollover: false, ..V::fixed() };
                all_counterexamples(&m, V::isolated, |b, c, a| m.kind(b, c, a), l)
            },
        },
        Case {
            name: "vmid, rollover forgets reserved VMIDs",
            layer: "real code (Linux)",
            property: "no VMID 0, no other VM's TLB entries",
            expected: Kind::Refuted,
            run: |l| {
                let m = V { keep_reserved: false, ..V::fixed() };
                all_counterexamples(&m, V::isolated, |b, c, a| m.kind(b, c, a), l)
            },
        },
    ]
}

/// Checks the model with classes, then tests the classes on boundary and random values
/// (condition 1). A sample that breaks the property itself is a counterexample.
pub fn with_classes(
    read: bounds::ReadFn,
    class_of: fn(u32) -> bounds::Class,
    representative: fn(bounds::Class) -> u32,
    l: &Limits,
) -> Report {
    let model = bounds::Classes { read, class_of, representative };
    let mut rep = check_invariant(&model, |o| *o != bounds::Outcome::Panicked, l);
    if rep.kind == Kind::Refuted {
        return rep;
    }
    let samples = samples_u32(&[bounds::LEN as u32], 10_000, 0x5eed);
    if let Some(&i) = samples.iter().find(|&&i| bounds::outcome(read, i) == bounds::Outcome::Panicked) {
        rep.kind = Kind::Refuted;
        rep.certified = None;
        rep.detail = format!("the class test found a value that breaks the property: index {i}");
        rep.trace = vec![format!("read({i})  ->  Panicked")];
        return rep;
    }
    match class_test(&samples, class_of, |i| bounds::outcome(read, i), |k| bounds::outcome(read, representative(*k))) {
        Err(e) => {
            rep.kind = Kind::Undecided;
            rep.certified = None;
            rep.detail = format!("the classes are not right: {e}");
        }
        Ok(n) => {
            rep.detail = format!("for the classes; class test passed on {n} values (condition 1 still to be proven)");
        }
    }
    rep
}
