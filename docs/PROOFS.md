# What qedsweeper has proven, in plain words

This document explains every check qedsweeper has run so far: what was checked, what the result means, and, for each attack, what an attacker would do. It is written for readers who do not use model checkers or Isabelle. The technical details are in [ARCHITECTURE.md](ARCHITECTURE.md), the development log in the [README](../README.md), and the method in the [paper draft](../paper/main.pdf).

Status: 18 December 2026. All numbers come from the result files in the repository root (`*-results.txt`).

## 1. How to read the results

Every check is about a **model**: a small, exact description of a component, written as a set of commands (for example "map a page", "delete a pod", "switch to the next VM"). qedsweeper tries **every possible order of every command**, up to the sizes chosen, and gives one of three answers:

| Answer | What it means | What you can rely on |
|---|---|---|
| **Proven** | No order of commands, however unlucky or hostile, breaks the property | The list of all reachable states was confirmed by a separate checker. Where marked *for values of any size*, the checker itself is proven correct in Isabelle |
| **Refuted** | qedsweeper found an order of commands that breaks it: an **attack** | The attack is replayed step by step and shown below |
| **Undecided** | The model is larger than the limits, or the classes of values are too coarse | Nothing; the model must be reduced or refined |

### How a "Proven" is obtained

The search (on the GPU or the CPU) is fast but not trusted. It hands over a list of all the states it found. A small checker then confirms three things: the start state is in the list; every command applied to every listed state leads to a listed state; and the property holds in every listed state. If all three hold, no reachable state can break the property, whatever the search did.

![The checker catches a missing state](images/checker-gap.svg)

If the search missed a state, as `s2` here, the checker finds it as a successor of a listed state and rejects the list. The checker never searches, it only checks, so it can be small. For the page model it is proven correct in Isabelle and runs as code generated from that proof.

### What "separation" means

Many results are about **separation**: nothing a pod (or VM) can see depends on what another pod did. qedsweeper checks this with two runs side by side: run 1 does all commands, run 2 skips those of the other pods. If the observing pod ever sees a difference, the other pods can signal to it, and that difference is the attack.

![A page leak, found as a difference between two runs](images/page-leak.svg)

### What is not covered

- The models are small, exact copies of the design, not the real code. Faithfulness to the code still needs its own proof.
- Sizes are fixed for each run (for example 2 pods with 3 page slots each). For DMA and for VMs created at runtime there is a proof that the small size suffices: the results hold for any number of pods, slots and owners. For the other models this is open.
- Timing is outside the models, except where noted ("was I interrupted during my turn?").

## 2. VM manager: memory pages

**The component.** The VM manager gives physical memory pages to the page slots of pods. Commands: map a page into a slot (the lowest free page), unmap it, write a value into it.

**Proven:**

| Property | Size | Evidence |
|---|---|---|
| No page is ever mapped into two slots | 2 pods x 3 slots, 6 pages, 2-bit values: 54,587,392 states | GPU sweep in 0.46 s (CPU: 9.1 s), checker accepted |
| The same, with symmetry between pods | 1,196,032 standard forms (46 times fewer) | checker accepted |
| Every free page holds 0 (the manager clears pages on unmap) | 3 pods x 2 slots, 6 pages, **values of any size** | 291,793 class states, accepted by the checker proven in Isabelle in 10.6 s |
| Separation: no pod sees anything of another pod's actions (with wipe) | 3 pods x 2 slots, 6 pages, 2-bit values | 26.2 million pairs of runs with symmetry, checker accepted |
| Separation, **values of any size** | 2 pods x 2 slots, 4 pages | 61,783 value patterns per observing pod, accepted by the checker proven in Isabelle in 2.3 s |

**Attacks found when a rule is left out:**

| Rule left out | Attack |
|---|---|
| Wipe a page before giving it to another pod | B writes 1 into its page and returns it; A gets the same page and reads 1 (drawing above) |
| Scrub on unmap | map, write 1, unmap: a free page holds 1 |
| Fixed memory per pod (pods share one pool) | whether A's request for a page succeeds tells A how much memory B uses |
| Allocator checks all pods' pages | the allocator only checks the requesting pod's pages, so A and B get the same page |

## 3. Interrupts on seL4 (three VMs on one core)

**The component.** Pods A and B and the driver VM D take turns on one core. Each has a virtual timer, the kernel's mask for the timer interrupt, and registers holding interrupts for the guest; D also owns a device. A VM may notice whether the kernel ran during its turn.

**Proven:** with the kernel's three save-and-restore rules and the design rule "device interrupts only while their VM runs", no VM can see anything of another VM's actions: 1,298,025 pairs of runs, all VMs observing, checker accepted (timer values 1 and 2, which stand for every nonzero value: `Irq.sep_any_sound`).

**Attacks found when a rule is left out** (each rule was found in the seL4 source, commit `6afa59f`, except the last):

| Rule left out | Attack |
|---|---|
| The kernel switches off and saves the timer on a VM switch | B sets its timer; after the switch, A reads B's value |
| The kernel saves the timer interrupt mask per VM | B's timer fires and stays masked; A's timer then fires only if B did nothing |
| The kernel saves the interrupt registers per VM | B's virtual interrupt appears in A |
| Device interrupts only while their VM runs (not in seL4 today) | the drawing below |

![Device interrupts must wait for their VM](images/irq-device.svg)

## 4. qed8s design: the pod life cycle

**The component.** Signed owner actions (create, update, delete, exec), the log that records them, a controller that creates pod instances, an untrusted scheduler, and the node agents that start pods. The network may resend any signed action at any time, and the node VM may kill pods. This checks the qed8s specification (`SPEC.md`), not code.

**Proven** (45,621 states, checker accepted; the older rules also at a larger size, 6.6 million states):
- each signed action is accepted at most once;
- a deleted pod never comes back;
- only the owner's key changes a pod;
- no pod starts unless it is wanted in the log at that moment, even right after a delete;
- an exec request is delivered only after it is in the log, at most once, and only to the run of the pod it names.

**Finding 1: a pod could start after its deletion.** The old rule let the node agent read the log, check, and start later. A delete committed in between did not stop the start. qed8s now makes each start a log entry `Started(p, n)` that the log refuses if the pod is no longer wanted (decision D9). With it, the property is proven.

![Race: a pod starts after its deletion was committed](images/race-start.svg)

**Attacks found when a rule is left out:**

| Rule left out | Attack |
|---|---|
| Each action ID is used once | a signed exec request is accepted twice |
| Object IDs are never reused | create, delete, create: the deleted pod is live again |
| Only the object's owner may change it | another owner deletes your pod |
| A new instance ID for every start | the drawing below |
| The node agent remembers delivered requests | one exec request is delivered twice |
| Exec requests are checked against the log | a request is delivered before it is recorded |

![Exec requests name one run of a pod](images/exec-runs.svg)

**Which rule protects what** (also proven): for create, update and delete, the "each action ID once" rule is not needed, because the version check and never-reused IDs already stop replays; only exec, logs and debug need it. With the conditional start, the node agent may even cache the log: the log checks every start again.

## 5. qed8s design: using another owner's network or volume

**The component.** Owner A's pod wants to use network or volume R of owner B. It may do so only while an approval signed by B is live. B can withdraw it; A can delete the pod; B can delete R. The node agent connects and disconnects the pod.

**Proven** (2,126 states, checker accepted; the same verdicts at a larger size, up to 1.4 million states): a pod is connected only while B's approval is live, and never again after a committed withdrawal without a new approval; a withdrawn approval never comes back.

**Finding 2: the same race for connects.** The old rule let a check that began before a withdrawal finish and connect the pod afterwards. qed8s now makes each connect a log entry `Connected(p, r, n)`, refused if the pod is no longer joined (decision D9).

![Race: a pod is connected after the approval was withdrawn](images/race-connect.svg)

**Attacks found when a rule is left out:**

| Rule left out | Attack |
|---|---|
| The approval must be signed by the resource's owner | A approves the use of B's network itself |
| Each action ID once, together with never-reused approval IDs | B approves and withdraws; the old approval is replayed and is live again |
| The conditional connect, with a node agent that caches the log | the cache says "approved" after the withdrawal |

## 6. Small examples

These show the three answers on tiny models.

| Model | Result |
|---|---|
| A counter that saturates at 200 | Proven (201 states) |
| A counter that wraps around | Refuted: it passes 200 |
| A 32-bit counter, value by value | Undecided: too many states |
| An array read, with the right classes of indices | Proven with 3 classes; the off-by-one version is Refuted |
| An array read with classes that are too coarse | Undecided, and the class test finds the boundary value 8 |
| A VM's timer on a switch, with and without the kernel switching it off | Proven / Refuted |
| A device copying memory, with and without the SMMU confining it | Proven / Refuted |

## 7. Re-running the checks

```
cargo run --release                          # all CPU cases, with attack traces
cargo run --release -- --only "life cycle"   # one group
cargo run --release --features gpu --bin gpubench   # GPU cases (needs CUDA)
isabelle build -e -D isabelle                # the Isabelle proofs and the proven checkers
```

To redraw the pictures in this document: `python docs/images/draw_proofs.py`.
