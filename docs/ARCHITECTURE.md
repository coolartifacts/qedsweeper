# qedsweeper architecture

**qedsweeper**: exhaustive state sweeps on the GPU, confirmed by a checker proven in Isabelle.

License: Apache-2.0 or MIT. Status: research prototype on a model of a VM manager's page handling (17 December 2026).

## 1. The idea

A system is a state machine with a small, fixed set of commands. To show that something bad can never happen, qedsweeper visits every reachable state, on the GPU, and stops each branch at a state it has already seen. Values of any size are handled by **classes**: one class stands for many real states, and Isabelle proves once per command that the classes match every real step. The sweep itself is not trusted. It produces a **certificate**, the list of states it found, and a **checker generated from Isabelle** accepts or rejects it.

![Overview: Isabelle side, untrusted sweep, certificate, checker, three results](images/overview.svg)

Every run ends in one of three results:

| Result | Meaning | Evidence |
|---|---|---|
| **Proven** | no reachable state breaks the property | certificate accepted by the generated checker |
| **Refuted** | a real run breaks the property | the run, replayed step by step with real values |
| **Undecided** | the limits were reached, or the classes are too coarse | a bad class whose path does not replay; the classes are then split |

## 2. What is trusted

| Part | Status | Why |
|---|---|---|
| Model (`step`), properties, what a pod sees (`view`) | specification | written once in Isabelle; must say what is meant |
| Edge theorems, soundness theorems | **proven** in Isabelle | checked by the Isabelle kernel |
| Checker | **proven**, runs as generated code | `certificate_sound`, `pair_certificate_sound` |
| Isabelle kernel, code generator, Poly/ML | trusted | standard trusted base of Isabelle |
| Glue (`isabelle/check.sml`, `check_pairs.sml`, about 20 lines each) | trusted, small | passes the settings and the list unchanged |
| Sweep on GPU and CPU, reductions, packing, decoding | **untrusted** | a fault can only make the checker reject |
| Rust checker (`certify`, `certify_pairs`) | untrusted | fast cross-check during development |
| Symmetry between pods and slots | **proven** in Isabelle for the memory model | `sym_map`, `sym_unmap`, `sym_write` in `SymClasses.thy`; the VMID model has no such proof |
| Choice of the standard form | **untrusted** | the proven checker tests every renaming itself |

## 3. Two graphs

![The real graph and the class graph](images/two-graphs.svg)

- **Real graph:** one node per state. With page contents of any size it is infinite.
- **Class graph:** one node per class. It is finite, and the sweep explores it completely.
- **Edge theorem:** for every command, every real state in a class steps into the class the graph names. Proven once per command, for any values: renaming values commutes with the step (`edge` in `PageClasses.thy`, `pedge` in `PairClasses.thy`).
- **No invariant written by hand:** the set of reachable classes is the invariant. Finding it is the hard part of a manual proof.

Classes used so far:

| Class | Stands for | Where |
|---|---|---|
| Zero / Nonzero | page contents of any size, for "free pages hold 0" | `PageClasses.thy` |
| Pattern of equal values | pairs of runs with values of any size, for separation | `PairClasses.thy` |
| Constants, one value followed, all others | data that is only copied and compared with constants (DMA, timers, frames of VMs, SR-IOV, messages): the values 0, 1, 2 (and a constant such as 3) stand for all, for invariants and separation | `models/AnyValue.thy` (`inv_any`, `sep_any`), used by `Dma`, `Irq`, `DynVm`, `SrIov`, `Proxy` |
| Standard form under renaming of pods and slots | states that differ only by names | `canon` in `src/packed.rs` |

## 4. Components

| File | Role |
|---|---|
| `isabelle/PageClasses.thy` | model for any values, edge theorems, class graph Zero/Nonzero, checker and `certificate_sound` |
| `isabelle/PairClasses.thy` | pairs of runs, value patterns, `canon_rename`, pair checker and `pair_certificate_sound` |
| `isabelle/SymClasses.thy` | symmetry of pods and slots, checkers for lists reduced by symmetry, `sym_certificate_sound` and `sym_pair_certificate_sound`, code export |
| `isabelle/check.sml`, `check_pairs.sml`, `run_check.sh` | glue: run the generated checkers on a list |
| `gpu/pages.cu` | CUDA: step, properties, sweep kernels, seen set, standard forms |
| `src/packed.rs` | the same in Rust: step, CPU sweep, standard forms, replay, Rust checkers |
| `src/gpu.rs` | Rust interface to the CUDA code |
| `src/bin/gpubench.rs` | runs all cases: GPU, CPU, comparison, checkers, attacks |
| `src/bin/gpubench/campaign.rs` | one comparable table: GPU, CPU, with and without symmetry, all checkers (`--only campaign`) |
| `src/model.rs`, `explore.rs`, `props.rs`, `pair.rs`, `certify.rs`, `abstraction.rs`, `cases.rs` | first CPU prototype: generic models, 15 small cases |
| `tests/cases.rs`, `tests/gpu.rs` | 33 tests |

## 5. One run, step by step

1. **Choose the model and the classes:** sizes (pods, slots, pages), properties, reductions.
2. **Sweep:** the GPU visits every reachable class state, level by level.
3. **Cross-check:** the CPU runs the same algorithm; both sets must be equal.
4. **Bad state found:** replay the path with real values. If the property breaks: **Refuted**. If not: the classes are too coarse; split them and go back to step 2.
5. **No bad state:** write the certificate, the list of states.
6. **Check:** the checker generated from Isabelle reads the list. It checks that the start is in the list, that every command from every listed state leads to a listed state, and that no listed state is bad. If it accepts: **Proven**.
7. **Damaged-list test:** the same list with one state removed must be rejected (a check on the checker setup, run in every benchmark).

## 6. The sweep on the GPU

![One level of the GPU sweep](images/gpu-sweep.svg)

- **State layout:** one 32-bit number per state. 3 bits per slot (0 = not mapped, k + 1 = page k), then the content of each page. A pair of runs is one 64-bit number.
- **Levels:** the frontier holds the states found in the last level. One kernel runs per command; each thread applies the command to one state.
- **Seen set:** a bit array over all 2^32 states (512 MB) for single states, or a hash table with linear probing for pairs. A state is marked with one atomic operation, and only the thread that marks it first appends it to the next frontier. **Every other branch ends there:** this turns the infinite tree of runs into a finite graph.
- **Traces:** each state keeps its parent and command, so a path can be replayed.
- **End:** no new state (complete), a bad state (smallest index wins), or the capacity is reached.
- **CPU twin:** the same algorithm on CPU threads, used as a cross-check and when no GPU is present.

## 7. Reductions

| Reduction | How | Measured |
|---|---|---|
| Seen states end a branch | seen set, see above | makes the sweep finite |
| Symmetry of pods and slots | store the standard form: slots sorted within each pod, then pods sorted; for pairs the observing pod stays in place | 12 to 46 times fewer states with fixed-size values, up to 290 with classes |
| Value classes | Zero / Nonzero instead of the value | infinitely many values in 2 classes |
| Value patterns (pairs) | values renamed in order of first appearance, 0 kept; a write is "a value present" or "a new value" | separation for values of any size |

A counterexample found on reduced states is replayed with real names and values, and every step is checked against the stored state.

## 8. Separation: pairs of runs

![Separation as a check on pairs of runs](images/pairs.svg)

Run 1 does all commands, run 2 only those of the observing pod. Separation holds if the observing pod sees the same in both runs in every reachable pair. This turns separation into a property of single states of the pair graph, so the same sweep and checker apply.

## 9. Place in layered proofs

![qedsweeper inside layered proofs](images/layers.svg)

qedsweeper is meant as one tool per layer in the qed8s proof layers. The classes and what a domain can observe come from the theorems of the layer below, not from hand-written definitions. An accepted certificate becomes part of the basis that the layer above may use.

## 10. Limits and open points

- **Sizes are fixed per run** for most models: pods, slots and pages are fixed; only the values are unbounded. DMA and VMs at runtime are proven for any number of pods and slots, by dropping parts (`Cutoff.thy`) and by a one-slot model (`many/SlotLocal.thy`); each needs a simulation proof by hand. A general cutoff theorem is open.
- **Symmetry is proven for the memory model only.** The VMID model still relies on it, except for isolation in the current code, which was also searched and checked in full (311.7 million states).
- **The certificate check runs outside Isabelle.** The checker is proven, but the result is not yet a theorem inside an Isabelle session; that needs either the code generator in the trusted base (as now) or importing the result.
- **What a pod sees is still defined in the model.** In qed8s it must come from the basis of the layer below.
- **Memory:** single states up to 32 bits, pairs up to 64 bits, on one 8 GB GPU.
- **Checker speed:** about 10 s for 291,793 class states, 2.3 s for 61,783 pairs (balanced tree in Standard ML), on one thread; with symmetry 0.4 s for the first. Still the first thing to speed up.
- **Four models so far:** the page handling of a VM manager (GPU and Isabelle), interrupts of three VMs on one core (CPU only, small values; qed8s OP1), and the pod life cycle, joining of networks and volumes, and pod groups in the qed8s design (CPU only, small sizes).
- **Ending branches by containment:** a later, stronger form ends a branch when its class lies inside a class already explored.

## 11. Results so far

| Check | Size | Time | Result |
|---|---|---|---|
| No page mapped twice, 2-bit values | 54.6 million states | GPU 0.46 s, CPU 9.1 s | Proven |
| Same, with symmetry | 1.2 million standard forms | 14 ms | Proven, 46 times fewer |
| Separation, 3 pods, 2-bit values | 26.2 million pairs with symmetry (stopped at 100 million without) | 0.54 s | Proven |
| Same, all three pods observing, on an H100 | 917 million pairs without symmetry, 78.6 million with | 2.2 s and 0.2 s | Proven both ways |
| Free pages hold 0, values of any size | 291,793 class states | sweep 2 ms, Isabelle checker 10 s | Proven |
| Separation, values of any size, 2 pods x 2 slots, 4 pages | 61,783 pairs per observing pod | Isabelle checker 2.3 s | Proven |
| No wipe, no scrub, allocator bug, too few pages | 2 to 4 steps | milliseconds | Refuted, with real attacks |
| Interrupts of A, B and driver VM D on one core, with the kernel rules and "only interrupts of the running VM" | 1.3 million pairs, CPU | 6.7 s | Proven; each rule left out gives an attack |
| Pod life cycle on the qed8s design (O1, O5, O6, P6): signed actions, log, controller, node agents | 45,621 states, CPU | 0.2 s | Proven; each rule left out gives an attack; found a race between design rule 8 and the old SPEC O5, now fixed by a conditional start |
| Joining another owner's network or volume (qed8s O9): approvals, withdrawal, reconnects | 2,126 states, CPU | 7 ms | Proven; the same race as for starts in the old O9, now fixed by a conditional connect |
| Pod groups on the qed8s design (D12, O13): several pods of one owner in one VM | 336,433 states, CPU | 2.1 s | Proven; each rule left out gives an attack; adding pods to a running VM is safe if the approval is checked again |

Machine: RTX 2070 SUPER (8 GB), 16 CPU threads. Raw output: `gpu-*-results.txt`.

## 12. Related work

Each part is known; the combination is what may be new. GPU explicit-state model checking (GPUexplore), abstraction refinement (CEGAR), data independence and symmetry reduction, self-composition for information flow, and certificate checkers verified in Isabelle (Munta).

## 13. Build and run

On a Linux machine with CUDA 11.3 or later, Rust, and Isabelle2026:

```
isabelle build -e -D isabelle             # checks all proofs, generates the checkers
cargo test --release --features gpu       # 33 tests
cargo run --release --features gpu --bin gpubench -- --only classes   # or inv, sep, sym, pairs
cargo run --release                       # CPU prototype only, no GPU needed
```

To redraw the images: `python docs/images/draw.py`.
