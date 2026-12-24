# Plan: validating the missing seL4 conditions for dynamic VMs

Goal: find, on a model at the level of seL4's abstract specification, the conditions that must
replace the assumptions of seL4's confidentiality theorem that qed8s breaks (qed8s
`docs/platform-coverage.md`, gap G5):

1. a fixed policy (qed8s creates and destroys pods at runtime);
4. transitive policy rules (a shared node VM merges all pods).

Reasons 2 and 3 (interrupts) are covered by the interrupt model (`src/models/irq.rs`).

This validates a model, not seL4. The result is a tested list of conditions: what layer L1 must
export, and the questions for the seL4 proof experts.

## Model (`src/models/dynvm.rs`)

Domains: two owners X and Y, the node VM N, and the control plane C (the VM manager acting on
signed requests). Two pod slots; a pod of either owner can be created in either slot and
destroyed, so one slot hosts different owners over time (the dynamic part).

State, at the level of seL4 objects:
- physical frames, each free or allocated to a slot, with a content (0 = zeroed, 1 and 2 = values
  written, 3 = garbage written by N);
- per slot: the owner, the frames allocated (base, an optional growth frame, the virtio page) and
  the mappings of the pod (which can differ from the allocation in broken variants);
- the node VM's mapping of each slot's virtio page;
- per slot: whether the last growth request failed.

Commands:
- C: create a pod of owner o in slot s (retype frames, map them, map the virtio page to N),
  destroy the pod in slot s (unmap, revoke, free);
- owner o: write a value to its base frame, growth frame or virtio page; ask for one more frame
  (grow); give the growth frame back (shrink);
- N: write to a slot's virtio page.

What each domain observes comes from its mappings: a pod sees the frames it maps, and whether its
growth request failed; N sees the virtio pages it maps (with the crypto component, only whether a
message is there); C sees which owner runs in which slot.

## Properties

1. **Separation, transitive.** Policy: every domain may influence itself, C may influence every
   domain, and N may influence the pods. An owner may influence neither the other owner nor N, so
   there is no path between owners, direct or indirect. Checked with the unwinding conditions, and
   where they fail with the exact check (two runs). The first version used an intransitive
   policy; see Results.
2. **Content secrecy (P5 with the crypto component).** Two runs with the same commands, where
   owner Y writes different values: nobody else sees a difference, also not through N. It says
   nothing about whether or when Y sends.
3. **Memory structure (P2, P3).** Every frame a pod maps is allocated to its slot; no frame is
   mapped by two slots; N maps only virtio pages of running pods.

## Conditions to test, one variant each

| Condition | Expected without it |
|---|---|
| retype zeroes frames | the next owner of a slot reads the previous owner's data |
| a fixed memory region per slot | a refused growth request tells X how much Y uses |
| revoke the pod's mapping on shrink | a pod keeps a mapping to a freed frame (P2) |
| revoke N's mapping on destroy | N maps the next owner's own memory (P2, secrecy) |
| N gets only the virtio page | N maps pod memory (P2, secrecy) |
| crypto component on pod I/O | N reads the owners' data (secrecy) |

The transitive check also finds a message relayed through N. That is a real indirect flow, not a
false attack: the intransitive check accepts it only because its policy allows the relay.

## New in qedsweeper

- `IPair`: exact intransitive check. The second run executes the ipurge of the first run's
  commands; whether a command is kept is guessed and checked forward (a command of a domain that
  may not influence the observer is dropped only if no later kept command could pass it on).
- `Secrets`: two runs with the same commands where the commands of one domain carry other values.

## Result

A table of conditions, each with the attack that shows it is needed, mapped to the seL4 result
that would provide it (functional correctness, integrity, retype zeroing) or marked as a gap.

## Results (16 CPU threads, limit 30 million states)

**Policy.** Separation between owners must be transitive: X must not influence Y by any chain.
N is untrusted and shared, so it may work with Y and counts as Y's side: X may not influence N
either. N may influence the pods (that hurts only their availability), and C everyone. A first
version used an intransitive policy (owners may reach each other through N); it accepted a real
channel and was dropped. The ipurge check stays in qedsweeper for policies where an
intransitive rule is intended.

**The channel the first version missed.** With encryption but without padding: X sends a message
or not, N sees whether a message is there and forwards it, and Y sees a message arrive or not
(trace: Create Y's pod; X writes its virtio page, only in the first run; Create X's pod; N
copies). Encryption hides the content, not the existence, size and time of a message.

With all conditions, separation, secrecy of Y's data and memory structure are proven and
certified (22,032 and 72,772 states, about a minute).

| Condition left out | Result |
|---|---|
| padding (fixed-size messages on a fixed schedule) | Separation refuted: X signals Y through N by sending or not |
| crypto on pod I/O | Separation and secrecy refuted: N reads the messages |
| retype zeroes frames | Refuted: X is created in the slot Y used and reads Y's base frame |
| a region per slot | Refuted: Y grows, X's growth request is refused |
| revoke on shrink | Structure refuted: the pod keeps a mapping to a freed frame. Separation proven: the frame stays in the pod's own region |
| revoke N's mapping on destroy | Structure and secrecy refuted: N still reads the virtio page after the pod is gone |
| N gets only the virtio page | Secrecy refuted: N reads Y's own memory |
| pods hold only their interface capabilities (SPEC 8.3 rule 8 (b)) | Structure refuted (Y maps a frame of X's region) and separation refuted (Y takes X's free frame, X's growth request is refused) |

Conditions L1 and L2 must export, from these results:

1. Retype returns zeroed memory (seL4: functional correctness of retype).
2. Each pod's memory comes from untyped memory reserved for its slot, and allocation results
   depend only on that region (VM manager, L2).
3. Revoke removes every mapping derived from a capability, both the pod's and N's (seL4:
   functional correctness of revoke and of unmapping).
4. N is given only virtio pages, and loses them when the pod is destroyed (VM manager, L2; P2).
5. Components hold only the capabilities of their interface, and gain no others (an invariant on
   capability distribution, L2; SPEC 8.3 rule 8 (b)).
6. All pod I/O to N is encrypted and padded by the crypto component, so that what N sees does not
   depend on the pod (P5). Without padding, the existence, size and time of messages is a channel
   between owners through N. This is a design decision for qed8s: pad, or state the channel.

Not modeled yet: timing as such (excluded by L0), storage that outlives a pod, and old blocks sent
again by N (D3).

Questions for seL4 proof experts (X4): do functional correctness and integrity, as proven, give
1 and 3 for a system whose capability distribution changes at runtime, and is 5 best stated as an
invariant over the abstract specification's capability derivation tree?

## A node VM per security group, without padding

For devices without SR-IOV. Each security group has its own node VM. A pod's virtio page is mapped
only to the node VM of its owner's group, and unmapped when the pod is destroyed. Policy: free flow
inside a group, C reaches everyone, nothing else. Switch `n_per_group` in `src/models/dynvm.rs`
(`DynVm::per_group()`), two owners in two groups, observers X, N, NY and C.

| Version | Separation | Secrecy | Structure (P2) |
|---|---|---|---|
| N per group, no padding | Proven | Proven | Proven |
| N keeps its mapping after destroy | Refuted: Y's pod in slot 0 is destroyed, X's pod gets slot 0, Y's node VM writes into X's virtio page | | |
| No encryption | Proven | Refuted: the group's own node VM reads its pods' data (P5) | |

So condition 6 above becomes: pod I/O to a node VM is encrypted (P5), and padded only if the node VM
is shared by several groups. Condition 4 (N loses the virtio page on destroy) is what keeps the
groups apart. Still open: below the node VMs, the device must be split by the hardware or by a proven
multiplexer, and the groups share its bandwidth (a timing channel, excluded by L0). The cost is one
node VM per group on each node.

## Any number of slots and owners

The correct designs are proven for any number of slots, owners and groups, from a one-slot model
checked by the proven checker (theorem `slot_local`, `isabelle/models/many/SlotLocal.thy`):

| Design | Theorems | One-slot lists |
|---|---|---|
| Shared node VM, with padding | `DynVmMany.sep_many_sound`, `struct_many` | 801 (owner), 189 (N), 108 (C) states |
| Node VM per group, no padding | `DynVmGroupMany.sep_group_sound`, `struct_group` | 567 (group), 108 (C) states |

The broken variants are already refuted with two slots and are not generalized. The big models are
written by hand from the two-slot model; written values are 0 to 2 there.

## The proxy: pseudonyms instead of padding alone (`src/models/proxy.rs`)

Run with `./target/release/qedsweeper --only proxy`: all 7 cases gave the expected result, and the
proven ones are certified by the Rust checker (10,080, 101,331 and 45,960 states).

The crypto component becomes a proxy that holds the mapping between pods and messages. It
replaces the sender by a pseudonym before N sees a message and restores it on delivery. A pod
shares no page with N. The model has three owners, because a pod that works with N can subtract
its own messages: with two owners, whatever is left comes from the other one.

| Version | Who sent it? (N and Y together) | Separation (transitive) |
|---|---|---|
| 1. A fixed pseudonym per pod | Refuted: N can follow a pod | Refuted |
| 2. A fresh pseudonym per message, random order in the batch | Proven: only the total is visible | Refuted: N sees the total and can act on it |
| 2 without the random order | Refuted: the position gives the sender away | not checked |
| 3. Version 2 at a fixed rate, with dummies | follows from separation | Proven |

Secrecy of the content is also checked for version 2 (Proven).

Version 2 leaves one channel: the total number of messages. qed8s must either state it or use
version 3. Not in the model: readable addresses of outside networks, the access pattern of volumes,
message sizes (assumed equal) and time between batches. The random order is handled by matching each
order with an equally likely one in the second run; that step is argued, not checked.

## SR-IOV virtual functions (qed8s D11, P8, X11, X12)

After these results qed8s chose SR-IOV: each pod gets its own virtual functions, and the node VM
only proposes configuration commands for the physical function, which a proven checker accepts
against the binding table. Model: `src/models/sriov.rs`, 14 cases, all as expected.

| Configuration | Separation | Secrecy |
|---|---|---|
| All conditions (binding invariant P8 also proven) | proven | proven |
| No binding check | refuted | proven |
| ... and the key follows the proposed binding | | refuted |
| ... and no encryption in the device | | refuted |
| No DMA check | | refuted |
| Physical function may attach a pod's namespace | refuted | |
| Binding kept after destroy | | refuted |
| No reset before reassignment | | refuted |
| No encryption in the device | proven | |
| Device counter visible to functions (against X11) | refuted | |
| Physical function shows statistics to N | refuted | |

Finding: in the first version the crypto component loaded the key of whatever namespace N bound.
Then a wrong binding also gave the other owner's key, and Y read X's data in plain text. P8b now
says the key comes from the binding table, never from a proposed command; with that, secrecy holds
even without the binding check. Encryption in the device is needed by nothing in the model; it
protects the medium outside the device, which the model leaves out.
