# qedsweeper

**Exhaustive state sweeps on the GPU, confirmed by a checker proven in Isabelle.**

Research prototype, built for [qed8s](https://github.com/coolartifacts/qed8s), a container platform on seL4 whose separation is to be machine-proven end to end. License: Apache-2.0 or MIT, at your choice.

What has been proven so far, in plain words with drawings: [docs/PROOFS.md](docs/PROOFS.md). How it is built: [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md). The paper draft: [paper/main.pdf](paper/main.pdf). This file is the development log, from the first CPU prototype to the GPU version.

## What it does

A model is a finite state machine whose commands are ordinary Rust functions. qedsweeper gives one of three results:

- **Proven:** all reachable states were found, and a separate small checker (`src/certify.rs`) confirmed the set: it contains the start states, no command leads out of it, and the property holds everywhere.
- **Refuted:** a sequence of commands that breaks the property.
- **Undecided:** the model is larger than the limits, or its classes are not right.

Properties are either **invariants** or **separation** between domains (pods, VMs, scheduler, driver VM). Separation is checked in two steps:
1. **Quick test** (unwinding conditions): group the reachable states by what a domain sees and apply each command to each group.
2. **Exact check**, only if the quick test fails: two runs side by side, with and without the other domains' commands (`src/pair.rs`). The quick test is stricter than separation itself, so a failure there may be a false alarm. The exact check gives either a real attack or a proof.

The search applies one command to a whole batch of states (`apply_batch` in `src/explore.rs`), spread over the CPU cores. That loop is the part meant for the GPU.

## Examples

| Model | Code under test | Hypothesis from the layer below |
|---|---|---|
| `counter` | increment with saturation or wrap-around | none |
| `bounds` | array read with a 32-bit index, with right and too coarse classes | none |
| `pages` (layer L2, P4) | VM manager maps and unmaps pages, with or without wipe | none |
| `vtimer` (layer L2) | kernel timer handling on a VM switch | H-timer: the kernel switches a VM's timer off on every switch |
| `dma` (layer L2) | device copies memory | H-smmu: a device reaches only the driver VM's memory |

## Results (16 CPU threads)

```
#   case                                  layer                 property                          expected   result        states       ms certified
1   counter, saturating                   single function       never above 200                   Proven     Proven           201        0 yes      
2   counter, wrapping                     single function       never above 200                   Refuted    Refuted          256        0 -        
3   32-bit counter                        single function       never reaches the maximum (true)  Undecided  Undecided    2000000      489 -        
4   read, every index value               single function       never panics (true)               Undecided  Undecided          0        0 -        
5   read, right classes                   single function       never panics                      Proven     Proven             3        0 yes      
6   read off by one, right classes        single function       never panics                      Refuted    Refuted            3        0 -        
7   read, classes too coarse              single function       never panics (true)               Undecided  Undecided          3        0 -        
8   read off by one, classes too coarse   single function       never panics                      Refuted    Refuted            3        0 -        
9   pages: wipe, fixed memory per pod     L2 VM manager (P4)    pods separated                    Proven     Proven          3344      772 yes      
10  pages: no wipe                        L2 VM manager (P4)    pods separated                    Refuted    Refuted        25408       86 -        
11  pages: wipe, shared memory            L2 VM manager (P4)    pods separated                    Refuted    Refuted         6688       19 -        
12  timer, with H-timer                   L2 on L1 hypothesis   VMs separated                     Proven     Proven            32        0 yes      
13  timer, without H-timer                L2 on L1 hypothesis   VMs separated                     Refuted    Refuted          296        0 -        
14  DMA, with H-smmu                      L2 on L1 hypothesis   pod and driver separated          Proven     Proven             4        0 yes      
15  DMA, without H-smmu                   L2 on L1 hypothesis   pod and driver separated          Refuted    Refuted            8        0 -        

```

Full output with all attack traces: `results.txt`.

What the results show:
- **Cases 3 and 4:** true properties that are too large to check value by value. **Case 5:** the same property is proven with two classes.
- **Case 7:** classes that are too coarse are caught by the class test at the boundary value 8. **Case 8:** the same test finds the real bug, which the coarse classes hid from the search.
- **Case 11:** wiping pages is not enough when the pods share memory. Whether a pod's request succeeds tells it how much memory the other pod uses. Fixed memory per pod, declared in the signed manifest, closes this (case 9).
- **Cases 12 to 15:** removing a hypothesis from the layer below breaks separation, with the attack as the trace.
- **The checker also found an error in a test model:** filtering a shared allocator's choice still leaked through refused requests.

## Interrupt model (qed8s OP1, 17 December 2026)

`src/models/irq.rs`, cases 14 to 18. Pods A and B and the driver VM D on one core; a fixed schedule; per VM a virtual timer, the kernel's mask for the timer interrupt, and list registers for virtual interrupts; D also owns a device interrupt. What a VM sees includes whether the kernel ran during its own turn, which a VM can notice by reading its clock. The scheduler and the clock may reach every VM; the VMs, D included, must not reach each other.

The kernel rules are hypotheses from the layer below, each found in the seL4 source (commit `6afa59f`):

| Hypothesis | seL4 code | Without it (attack found) |
|---|---|---|
| H-timer: switch the timer off and save it, restore the next VM's | `vcpu_save` -> `disable_virt_timer`; `vcpu_enable` -> `restore_virt_timer` | B sets its timer; after the switch A reads B's timer value |
| H-mask: save and restore the timer interrupt mask per VM | `vppi_masked`, restored in `restore_virt_timer` | B's timer fires and stays masked; A's timer then fires only when B did nothing |
| H-lr: save and restore the list registers per VM | `vcpu_save`, `vcpu_restore` | B's virtual timer interrupt shows up in A |
| Design rule: device interrupts only while D runs, otherwise held for D's next turn | not in seL4 today: interrupts are taken at once | D's device interrupt interrupts A's turn; A notices |

| Case | Pairs (all observers) | Time | Result |
|---|---|---|---|
| all rules | 1,298,025 | 6.7 s | **Proven**, certificate checked |
| without H-timer, H-mask, H-lr, or the design rule | 84,000 to 893,000 | 0.3 to 2.4 s | **Refuted**, each with an attack of 1 to 6 steps |

What it means for qed8s:
- The three kernel rules are needed, and the seL4 code has all three. They still need proofs in the kernel layer (the l4v model has the virtual timer; the mask and list registers are to be checked).
- "Only interrupts of the running VM" is needed for device interrupts. seL4 today takes them at any time; its confidentiality theorem avoids the question by allowing no such interrupts. The rule therefore needs a kernel change or a configuration that masks a VM's device interrupts outside its turn.
- Pods send their I/O through D, so B can cause device interrupts. Without the rule, B -> D -> A would be a channel even though D itself is allowed to be untrusted.

Limits: timer values of any size (the values 1 and 2 stand for all nonzero values: `sep_any_sound` in `isabelle/models/Irq.thy`), CPU search only (not yet GPU), timing only as "interrupted during my turn", one core, the VMM runs within its VM's turn.

## Pod life cycle (qed8s O1, O3, O5, O6, P6; 18 December 2026)

`src/models/lifecycle.rs`, cases 19 to 32. This checks the qed8s design (`SPEC.md` sections 5 and 7), not code: one Pod object with its owner and a second owner, the API front end and the log, a controller, the scheduler, and the node agents of two nodes. The network keeps every signed action and may submit it again at any time; the scheduler places instances anywhere; the node VM may kill instances. Hypotheses from below: the log is linearizable (O2), signatures cannot be forged, messages between proven parts are authenticated (O7). All values are labels that are only compared.

**Finding, now fixed in the qed8s SPEC (decision D9).** The old O5 fixed the state the node agent reads when its check *begins*. The model found that a start could then follow a committed delete or update: the check begins, the delete commits, the check finishes and starts the pod. That met the old O5 but broke design rule 8 ("nothing restarts after a committed delete"). Since 18 December 2026 a start is a conditional log entry `Started(p, n)`, accepted only if the instance is still desired; with it, rule 8 is proven.

| Case | States | Result | Attack found |
|---|---|---|---|
| rules of the spec (conditional start) | 45,621 | **Proven**, certified | |
| old O5, as it was stated | 57,305 | Proven, certified | |
| old O5 against design rule 8 | 57,305 | **Refuted** | check begins, an update (or delete) commits, the check finishes and starts the old instance |
| no used-ID check | 57,845 | Refuted | a signed exec request is accepted twice |
| used-ID check only for exec | 45,621 | **Proven**, certified | |
| no version check (used-ID check kept) | 53,577 | **Proven**, certified | |
| no used-ID check and no version check | 161,101 | Refuted | a signed update is replayed and applied twice |
| object IDs reused after delete | 46,527 | Refuted | create, delete, create: the deleted pod is live again |
| no key check | 53,541 | Refuted | the other owner deletes the pod |
| node agent uses a cache | 144,191 | **Proven**, certified | |
| cache, with the old O5 | 214,543 | Refuted | the cache says "desired"; an update commits; the start uses the cache |
| restart keeps the instance ID | 222,477 | Refuted | an exec signed for the first run is delivered to the restarted run |
| delivered requests forgotten | 51,533 | Refuted | one exec request is delivered twice |
| exec not checked in the log | 57,045 | Refuted | an exec request is delivered before it is committed |

Full output with all attack traces: `lifecycle-results.txt` (`qedsweeper --only "life cycle"`).

What else it shows:
- **With the conditional start, the node agent may cache the state:** the log checks every start again, so a stale cache can only delay a start, not cause a wrong one. With the old O5, the same cache broke O5.
- **Which rules carry which weight.** For create, update and delete, the used-ID check is redundant: never-reused object IDs and the version check already stop replays. It is needed for exec (and logs, debug), which have no version. Removing both the used-ID and the version check lets a replayed update apply twice. The version check is still needed for the owner's intent (an action applies to the version the owner saw), which these safety properties do not express.

**Larger size** (4 action IDs, 3 instance IDs; run before the SPEC change): the old rules were proven with 6,613,977 states in 43 s (certified), the conditional start with 4,824,547 states; the variants run had the same verdicts as above.

Limits: one object, 2 nodes, versions 0 to 2, small numbers of action and instance IDs (a cutoff for larger numbers is open); reconnects (O9), liveness (O3) and how fast a deleted pod is stopped are not checked; CPU only.

## Joining networks and volumes (qed8s O9; 18 December 2026)

`src/models/joining.rs`, cases 33 to 40. Owner A's running pod declares resource R (a network or a volume) of owner B. The pod may use R only while a live `UseApproval` signed by B names R and the pod. B approves and withdraws; A can delete the pod; B can delete R; the node agent connects and disconnects. The network replays signed actions at will, and the node VM may break connections. The truth about consent ("a live approval signed by B") is tracked separately from what the platform computes.

**Finding, now fixed in the qed8s SPEC (decision D9).** The old O9 let a check that began before a withdrawal or deletion complete, while the design says the pod cannot be connected again after a committed withdrawal. Since 18 December 2026 a connect is a conditional log entry `Connected(p, r, n)`, accepted only if the pod is still joined, as `Started` is for O5.

| Case | States | Result | Attack found |
|---|---|---|---|
| rules of the spec (conditional connect) | 2,126 | **Proven**, certified | |
| old O9, as it was stated (joined when the check began) | 2,564 | Proven, certified | |
| old O9 against the design ("not connected again after a withdrawal") | 2,564 | **Refuted** | the check begins, the pod's deletion (or B's withdrawal) commits, the check finishes and connects |
| approval not checked for the resource's owner | 4,050 | Refuted | A approves the use of B's resource itself |
| no used-ID check | 2,126 | **Proven**, certified | |
| no used-ID check, approval IDs reused | 2,894 | Refuted | B approves and withdraws; the old approval is replayed and is live again |
| node agent uses a cache | 3,808 | **Proven**, certified | |
| cache, with the old O9 | 5,872 | Refuted | the cache says "joined"; the deletion commits; the connect uses the cache |

Full output: `joining-results.txt` (`qedsweeper --only joining`). At a larger size (5 action IDs, 3 approval IDs; up to 1.4 million states; run before the SPEC change) all verdicts are the same.

What it shows:
- **The same race as for starts**, and the same fix; with it, the node agent may also cache the state.
- **The used-ID check is not needed here:** every approval action has a state guard (a never-reused ID, a live object). Only together with reused approval IDs does a replay bring a withdrawn approval back.

## Pod groups (qed8s D12, O13; 19 December 2026)

`src/models/groups.rs`, cases 43 to 49. A pod group is one VM that holds several pods of one owner; inside it only the untrusted guest kernel keeps them apart, so the platform can stop the whole VM but not one pod in it. One PodGroup of owner A, two Pods that name it (signed by A or by B), a volume R of owner B and B's approval for R (naming one pod or the group). The controller makes group instances with a member list; the node agent starts and connects them (conditional entries), the node VM may kill them, and the guest may ignore a request to stop one pod. Owner actions are atomic steps here: O1 is proven by the life cycle model.

| Case | States | Result | Attack found |
|---|---|---|---|
| rules of the spec | 336,433 | **Proven**, certified | |
| pods join running VMs (conditional entry `Member`) | 336,433 | **Proven**, certified | |
| join without checking the approval again | 391,841 | Refuted | the VM is connected to R; B withdraws; a new pod joins and reaches R |
| no owner check | 1,361,320 | Refuted | B's pod names A's group and runs in A's VM |
| start checks only the group | 610,040 | Refuted | a member is deleted after the instance was made; the VM starts with it |
| approval for one pod | 556,069 | Refuted | B approves R for pod 0; the group VM is connected and pod 1 reaches R too |
| guest stops removed pods | 945,748 | Refuted | the node agent removes a pod from the member list; the guest keeps it running, unknown to the log |

Full output: `groups-results.txt` (`qedsweeper --only "pod groups" --max-states 30000000`).

What it shows:
- **A pod is never removed from a running group VM**: the VM is stopped and started again with the current members.
- **Adding pods to a running VM is safe**, if the entry checks the approval again: scaling up needs no restart. Both proven cases reach the same states, since a pod that joined later gives the same state as one that was there from the start.
- **Approvals must name the group**, not one pod in it.

## GPU version (17 December 2026)

The page model, packed into one 32-bit number per state (`src/packed.rs`), with the same step function in CUDA (`gpu/pages.cu`). The property: no physical page is mapped into two slots. The search runs entirely on the card: a bit array with one bit per possible state (512 MB for 32 bits), and one kernel launch per command over the whole frontier.

Every GPU result is accepted only if:
- the same algorithm on all 16 CPU threads finds exactly the same set of states, and
- the small CPU checker (`packed::certify`) confirms it: start state included, no command leads out, property holds everywhere.

Results on the test machine (RTX 2070 SUPER, 40 multiprocessors; CPU 16 threads):

```
case                                   bits cmds expected   result          states levels    GPU ms    CPU ms speed-up same  certified check ms
same as pages test case 9                16   16 Proven     Proven            3344     13        92       413     4.5x yes   yes              0
2 pods x 3 slots, 6 pages, 1 bit         24   24 Proven     Proven          852928     19         3       579   186.1x yes   yes             38
2 pods x 3 slots, 6 pages, 2 bits        30   36 Proven     Proven        54587392     19       456      9126    20.0x yes   yes           5402
3 pods x 2 slots, 6 pages, 2 bits        30   36 Proven     Proven        54587392     19       452      9114    20.1x yes   yes           5505
same, allocator checks own pod only      30   36 Refuted    Refuted             43      2         5       411    73.0x yes   -                -
2 pods x 3 slots, 7 pages, 2 bits        32   36 Proven     Proven        54587392     19       459      9168    19.9x yes   yes           5406
2 pods x 3 slots, 6 pages, 2 bits, cap 20M   30   36 Undecided  Undecided     20000000     12       178      3557    20.0x yes   -                -
3 pods x 3 slots, 7 pages, 1 bit         34   36 Undecided  Undecided  a state needs 34 bits, more than 32
```

Full output with the counterexample: `gpu-results.txt`.

What the results show:
- **About 20 times faster** than the same algorithm on 16 CPU threads for 54.6 million states (0.46 s against 9.1 s). The 186x for 0.85 million states is partly cache luck. The first case is slower only because of the GPU's one-time start.
- **The checker is now the slowest part:** 5.4 s to confirm what the GPU found in 0.46 s. That is intended: the checker is small and simple, and it is the part to be trusted.
- **The buggy allocator** (it checks only the requesting pod's pages) is refuted in 2 steps: B and A both get page 0.
- **The checker corrected my expectation:** with 6 slots and "lowest free page first", a seventh page is never used, so the "7 pages" model has exactly the same 54.6 million states. I had expected it to be larger.
- **Limits:** a model that needs more than 32 bits per state does not fit the bit array; then the result is undecided. Larger models need a hash table on the GPU instead.

### Symmetry

Pods are interchangeable, and so are the slots within a pod. With `Params::with_sym()`, every state is replaced by its standard form: the slots of each pod sorted, then the pods sorted (`canon` in `src/packed.rs`, `pc_canon` in CUDA). For separation, the observing pod keeps its place and both runs are renamed together; and because pods are interchangeable, pod A observing covers every pod.

```
invariant: 2 pods x 3 slots, 6 pages, 2 bits Proven     Proven        54587392      553     1196032       14   45.6x yes      yes   yes       passed   
invariant: 3 pods x 2 slots, 6 pages, 2 bits Proven     Proven        54587392      442     1462272       16   37.3x yes      yes   yes       passed   
invariant: same, allocator checks own pod    Refuted    Refuted             43        1           7        4    6.1x -        yes   -         passed   
separation: 2 pods x 3 slots, 6 pages, wipe  Proven     Proven         8348960      133      365232       17   22.9x yes      yes   yes       passed   
separation: 3 pods x 2 slots, 6 pages, wipe  Proven     Proven         2566912       47      203680       14   12.6x yes      yes   yes       passed   
separation: 3 pods x 2 slots, 5 pages, wipe  Refuted    Refuted          16430        8        1425        9   11.5x -        yes   -         passed   
separation: 3 pods x 2 slots, 6 pages, 2 bits Proven     Proven       100000000     1924    26211328      542    3.8x -        yes   yes       passed   
```

Full output with both replayed counterexamples: `gpu-symmetry-results.txt`. "full" is the search without symmetry; "expands" means that the standard forms, each counted with the number of real states it stands for, add up exactly to the full search.

What the results show:
- **12 to 46 times fewer states and pairs** for the complete cases, with the same verdicts.
- **The case that stayed undecided is now proven:** 3 pods, 6 pages, 2-bit values. Without symmetry the search stopped at the limit of 100 million pairs; with it, 26.2 million pairs were enough (0.54 s), confirmed by the checker. (Its "3.8x" compares with the stopped search, so the real factor is larger.) Only pod A had to observe, instead of all three.
- **Counterexamples stay readable:** the stored states are standard forms, but the run is replayed without renaming, with every step checked.

**The symmetry is proven** in `isabelle/SymClasses.thy`, once per command, for any number of pods, slots and pages and any values. The proven checkers for reduced lists (`PC_SYM=1 isabelle/run_check.sh`) do not trust the sorting in the search: they test every renaming themselves. The fixed-size cases above are still confirmed by the Rust checker, which is not proven; `packed::symmetry_test` tests its sorting on 100,000 random states and renamings per case.

### Comparable measurements on an H100

`cargo run --release --features gpu --bin gpubench -- --only campaign` measures every case with and without symmetry: GPU search, CPU search, Rust checker on one and on all threads, and the checker generated from Isabelle. Full output for an H100 PCIe with 20 CPU threads: `h100-campaign-results.txt`. Seconds:

| Case | Symmetry | States or pairs | GPU | CPU, 20 threads | Rust checker, 20 threads | Isabelle checker |
|---|---|---|---|---|---|---|
| Free pages hold 0, any values, 3 x 3 slots | no | 769,051 | 0.0028 | 0.29 | 0.071 | 45.1 |
| | yes | 2,651 | 0.0026 | 0.044 | 0.0016 | 0.32 |
| Separation, 3 x 2 slots, 2 bits, all pods observing | no | 917,151,744 | 2.2 | 295 | 138 | - |
| | yes | 78,633,984 | 0.20 | 34 | 17.7 | - |
| VMID allocator, current code | no | 311,709,913 | 2.1 | 1,415 | 241 | - |
| | yes | 25,982,307 | 0.84 | 112 | 20.1 | - |

The standard forms stand for exactly the number of states the full search found, in every case.

### Class graph with Isabelle edge theorems

Page contents of **any size** (any natural number) are replaced by classes. The GPU explores the class graph; Isabelle proves that it covers the real model, and a checker generated from Isabelle confirms the result.

| Part | Where | Trusted? |
|---|---|---|
| The model, written once for any type of values | `isabelle/PageClasses.thy`, `step` | it is the specification |
| One edge theorem per command (Map, Unmap, Write): renaming the values commutes with the step | `edge_map`, `edge_unmap`, `edge_write`, `edge` | proven |
| Every real run has a matching run in the class graph | `reach_rename`, `classes_cover` | proven |
| Checker: if it accepts a list of class states, the properties hold in every reachable real state | `check`, `certificate_sound` | proven; runs as code generated by Isabelle (`isabelle/run_check.sh`) |
| The search (GPU and CPU), the reading of packed states | `src/packed.rs`, `gpu/pages.cu`, `decode` | **not trusted**: a wrong search or reading can only make the checker reject |

Properties: no page mapped twice, and every free page holds 0 (the VM manager clears pages on unmap, "scrub").

```
2 pods x 2 slots, 4 pages, scrub:
    1 class (any value)            1 states     77 ms  GPU=CPU: yes  Undecided  bad class reached in 0 steps, but not with real values: classes too coarse, refine
    2 classes (0, not 0)        1473 states      1 ms  GPU=CPU: yes  Proven     Rust checker: accepted; Isabelle checker: ACCEPTED 1473 states in 10 ms; damaged: REJECTED
    result: Proven, expected Proven
3 pods x 2 slots, 6 pages, scrub:
    1 class (any value)            1 states      1 ms  GPU=CPU: yes  Undecided  bad class reached in 0 steps, but not with real values: classes too coarse, refine
    2 classes (0, not 0)      291793 states      2 ms  GPU=CPU: yes  Proven     Rust checker: accepted; Isabelle checker: ACCEPTED 291793 states in 10586 ms; damaged: REJECTED
    result: Proven, expected Proven
2 pods x 3 slots, 6 pages, scrub:
    1 class (any value)            1 states      9 ms  GPU=CPU: yes  Undecided  bad class reached in 0 steps, but not with real values: classes too coarse, refine
    2 classes (0, not 0)      291793 states      2 ms  GPU=CPU: yes  Proven     Rust checker: accepted; Isabelle checker: ACCEPTED 291793 states in 10201 ms; damaged: REJECTED
    result: Proven, expected Proven
3 pods x 2 slots, 6 pages, no scrub:
    1 class (any value)            1 states     10 ms  GPU=CPU: yes  Undecided  bad class reached in 0 steps, but not with real values: classes too coarse, refine
    2 classes (0, not 0)         230 states      1 ms  GPU=CPU: yes  Refuted    bad class reached in 3 steps; replayed with real values: property broken
    result: Refuted, expected Refuted
```

What it shows:
- **Refinement:** one class ("any value") is too coarse. The bad class is reached, but the path does not break the property with real values, so the result is Undecided and the classes are split (0 / not 0). Then the result is final.
- **Proven for any values:** 291,793 class states stand for infinitely many real states. The checker generated from Isabelle accepts them in about 10 s, and rejects the list with one state removed.
- **Refuted with a real run:** without scrub, Map, Write 1, Unmap leaves a free page holding 1.

What is still trusted: the Isabelle kernel, its code generator, Poly/ML, and `isabelle/check.sml` (about 20 lines that pass the settings and the list). The size of the model (pods, slots, pages) is still fixed for each run; only the values are unbounded.

Build the proofs and the checker: `isabelle build -e -D isabelle` (Isabelle2026). Run: `gpubench --only classes`.

### Separation on value patterns

Separation as before (run 1 does all commands, run 2 only those of the observing pod), now with page contents of **any size**. A pair is stored by its pattern of equal values: values renamed in order of first appearance, 0 kept (`canon_values`, `pc_canon_values`, `with_vcanon()`). Proven in `isabelle/PairClasses.thy`:

| Theorem | Meaning |
|---|---|
| `pedge` | renaming values commutes with every pair step (from the edge theorems) |
| `canon_rename` | pairs with the same pattern have the same standard form |
| `pair_certificate_sound` | if the generated checker accepts the list, the observing pod sees the same in both runs in every reachable pair, for values of any size |

The checker tries writes of every label in use plus one new label: the proof shows that this covers every real value.

```
2 pods x 1 slot, 2 pages, wipe       pod A         55 pairs     94 ms  GPU=CPU: yes  Proven     Rust checker: accepted; Isabelle checker: ACCEPTED 55 items in 2 ms; damaged: REJECTED
2 pods x 1 slot, 2 pages, wipe       pod B         55 pairs      8 ms  GPU=CPU: yes  Proven     Rust checker: accepted; Isabelle checker: ACCEPTED 55 items in 0 ms; damaged: REJECTED
                                     result: Proven, expected Proven
3 pods x 1 slot, 3 pages, wipe       pod A        917 pairs      8 ms  GPU=CPU: yes  Proven     Rust checker: accepted; Isabelle checker: ACCEPTED 917 items in 10 ms; damaged: REJECTED
3 pods x 1 slot, 3 pages, wipe       pod B        917 pairs      8 ms  GPU=CPU: yes  Proven     Rust checker: accepted; Isabelle checker: ACCEPTED 917 items in 13 ms; damaged: REJECTED
3 pods x 1 slot, 3 pages, wipe       pod C        917 pairs      8 ms  GPU=CPU: yes  Proven     Rust checker: accepted; Isabelle checker: ACCEPTED 917 items in 23 ms; damaged: REJECTED
                                     result: Proven, expected Proven
2 pods x 2 slots, 4 pages, wipe      pod A      61783 pairs     12 ms  GPU=CPU: yes  Proven     Rust checker: accepted; Isabelle checker: ACCEPTED 61783 items in 2357 ms; damaged: REJECTED
2 pods x 2 slots, 4 pages, wipe      pod B      61783 pairs     12 ms  GPU=CPU: yes  Proven     Rust checker: accepted; Isabelle checker: ACCEPTED 61783 items in 2308 ms; damaged: REJECTED
                                     result: Proven, expected Proven
2 pods x 2 slots, 4 pages, no wipe   pod A        265 pairs      8 ms  GPU=CPU: yes  Refuted    attack in 4 steps, replayed with real values
2 pods x 2 slots, 4 pages, no wipe   pod B        265 pairs      8 ms  GPU=CPU: yes  Refuted    attack in 4 steps, replayed with real values
                                     result: Refuted, expected Refuted
2 pods x 2 slots, 3 pages, wipe      pod A        251 pairs      8 ms  GPU=CPU: yes  Refuted    attack in 4 steps, replayed with real values
2 pods x 2 slots, 3 pages, wipe      pod B        251 pairs      7 ms  GPU=CPU: yes  Refuted    attack in 4 steps, replayed with real values
                                     result: Refuted, expected Refuted
```

Full output with the attacks: `gpu-pairs-results.txt`. The leaks are shown with real values: without wipe, B writes 1, unmaps, and A maps the same page and reads 1 only in run 1; with 3 pages, B's pages change which page A gets, so A sees a difference. The 4-page case is proven with 61,783 patterns per observing pod; the Isabelle checker needs about 2.3 s for each.

Build and run with the GPU (needs CUDA):

```
cargo test --release --features gpu
cargo run --release --features gpu --bin gpubench -- [--cap N] [--threads N]
```

`build.rs` compiles the CUDA file with nvcc from CUDA 11.3 and GCC 9 (`CUDA_HOME`, `NVCC_CCBIN`, `CUDA_ARCH` to change).

GPU tests (`tests/gpu.rs`): the CUDA and Rust step functions agree on every command for every reachable state of two models; GPU and CPU find the same states; the GPU counterexample replays correctly on the CPU; reaching the capacity is reported.

### Separation on the GPU

The exact check (two runs side by side, `src/pair.rs`), packed: a pair of states is one 64-bit number, and the GPU keeps the pairs found in an open hash table whose slots are claimed by compare-and-swap (`k_pair` in `gpu/pages.cu`). Each pod observes in turn. What a pod sees: for each of its slots, whether it is mapped and the content. The CPU runs the same algorithm; every certificate is confirmed by a separate checker that uses a sorted list instead of a hash table (`packed::certify_pairs`).

```
same as pages case 9: wipe, fixed memory     16 Proven     Proven           20256       100      3085    30.8x yes   yes              2
same as pages case 10: no wipe               16 Refuted    Refuted            253         7      1523   209.9x yes   -                -
same as pages case 11: shared memory         15 Refuted    Refuted            239         7      1529   211.4x yes   -                -
2 pods x 3 slots, 6 pages, 1 bit, wipe       24 Proven     Proven        16697920       266      7866    29.5x yes   yes           2071
3 pods x 2 slots, 6 pages, 1 bit, wipe       24 Proven     Proven         7700736       139      6981    50.3x yes   yes            891
3 pods x 2 slots, 5 pages, 1 bit, wipe       23 Refuted    Refuted          16430         8      1534   204.4x yes   -                -
3 pods x 2 slots, 6 pages, 2 bits, wipe      30 Undecided  Undecided    100000000      1930     33811    17.5x yes   -                -
2 pods x 3 slots, 6 pages, 2 bits, no wipe   30 Refuted    Refuted           2311        20      1517    75.3x yes   -                -
```

Full output with the four attacks: `gpu-separation-results.txt`.

What the results show:
- **Same results as the generic prototype** for its three page cases (9, 10, 11), and the same attacks: old data seen after "no wipe", and a refused page request revealing the other pod's memory use.
- **With three pods, shared memory leaks too:** with 5 pages for 6 slots, pod A learns that B and C have mapped pages.
- **Speed-up:** about 30 to 50 times for the proven cases with 7.7 and 16.7 million pairs, and 17.5 times for 100 million pairs (1.9 s against 33.8 s). **Ignore the speed-ups of the small cases:** both sides set up tables for 100 million pairs, which takes the CPU about 1.5 s.
- **Limit (solved later by symmetry, see below):** the 2-bit model with three pods has more than 100 million pairs and stays undecided. More pairs need more GPU memory (8 GB here), or symmetry between pods, which would reduce the pairs by up to a factor of 6 for three pods.

## Run

With Rust installed:

```
cargo test --release
cargo run --release -- [--max-states N] [--threads N] [--verbose]
```

## Not yet done

See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md), section 10. In short: sizes are fixed per run, except for DMA and VMs at runtime, which are proven for any number of pods and slots (below), symmetry is tested but not proven, the certificate check runs as generated code outside Isabelle, and what a pod sees is still defined in the model instead of coming from the layer below.

## Any number of pods and slots

Two arguments, both proven in Isabelle, carry a checked small model to any number of parts. The checker still runs only on the small model.

- **Dropping parts** (`isabelle/models/Cutoff.thy`, locale `cutoff`, theorem `run_proj`): if the parts a property does not mention can be dropped, and a step of a dropped part leaves the kept parts unchanged, a big run seen through the kept parts is a run of the small model. `DmaMany.sep_many_sound`: DMA separation for any number of pods, from the two lists of the one-pod model.
- **One slot and its surroundings** (`isabelle/models/many/SlotLocal.thy`, theorem `slot_local`): if every big step, seen from any slot, is either no change or a step of a one-slot model, whenever every slot is in a reachable state of that model, then every slot of every reachable big state is. Used for VMs at runtime, where the node VM copies between slots and dropping fails.

| Theory | Result | One-slot lists (proven checker) |
|---|---|---|
| `many/DynVmMany.thy` | shared node VM, padding: separation (`sep_many_sound`) and P2 (`struct_many`), any number of slots and owners | `dynvm-slot/owner` 801, `/n` 189, `/c` 108 states |
| `many/DynVmGroupMany.thy` | a node VM per security group, no padding: separation (`sep_group_sound`) and P2 (`struct_group`), any number of slots, owners and groups | `dynvm-gslot/group` 567, `/c` 108 states |

Build: the `Many` session in `isabelle/ROOT`. Check the one-slot lists: `isacheck --only dynvm-slot` and `--only dynvm-gslot`. Rust tests in `src/models/dynvm_slot.rs` show that the one-slot model finds the padding leak, and the leak when a group's node VM may copy from another group's slot.

Limits: the big models are hand-written generalizations of the two-slot model, reviewed, not derived; written values are 0 to 2 there; only the correct designs are generalized; the simulation proofs are by hand (about 900 lines each).

## Assumptions

**Tested, by switching them on and off:** H-timer and H-smmu (hypotheses from the layer below); wipe and fixed memory (code variants); the classes of `bounds` (tested on 10,009 values, not proven).

**Not tested; every result rests on them.** Following [qed8s `SPEC.md`](https://github.com/coolartifacts/qed8s/blob/main/docs/SPEC.md) 8.3, rule 5, each must become a theorem of a lower layer. Only those marked L0 may stay unproven.

| # | Assumption | Must become |
|---|---|---|
| 1 | The models are faithful miniatures (2 pods, 2 slots, 4 pages, values 0 and 1); the functions are not the real code | A theorem that the real component refines the model (layer of the component) |
| 2 | Small numbers suffice | Done for DMA (`Cutoff.thy`, `DmaMany.thy`) and for VMs at runtime (`many/`, one-slot method); open for the other models |
| 3 | Memory starts as zeros | A theorem of the boot step |
| 4 | Commands are deterministic (lowest free page) | Not needed if commands may have several results; otherwise a theorem about the component |
| 5 | What a domain can observe is defined by hand | A theorem of the layer below: the domain's behaviour depends only on its projection (rule 4) |
| 6 | A refused command changes nothing | Part of 5 |
| 7 | Who issues each command (a timer interrupt counts as its owner's action) | A theorem of the layer below |
| 8 | The policy (who may influence whom) | Not an assumption: it is the property being checked. The exact check needs a transitive policy |
| 9 | The checker is correct | A proof of the checker (condition 3) |
| 10 | The checker confirms completeness for the model, not faithfulness | Covered by 1 |
| 11 | Compiler, standard library and hardware are correct | **L0** (X1, X5) |
| 12 | Timing is excluded | **L0**, a scope decision |
| 13 | "Undecided" depends on the limits chosen | Not an assumption: only affects which result is reported |

The tested hypotheses H-timer and H-smmu must also become theorems of the kernel layer: H-timer from seL4's VCPU code, H-smmu from the planned SMMU proof (G1).

**Next step for assumption 5:** models take their views from a basis object of the layer below ("domain d can read locations L"), instead of defining them. Within the model, the quick test already checks that a domain's own commands depend only on its view (step consistency where observer and actor are the same).
