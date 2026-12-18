//! Orchestrator layer: the life cycle of a pod in qed8s (`SPEC.md` sections 5 and 7:
//! O1, O3 safety, O5, O6, P6), checked on the design.
//!
//! One Pod object, its owner and a second owner, the API front end with the log, one
//! controller, the scheduler, and the node agents of two nodes. Hypotheses from below:
//! the log is linearizable (O2), signatures cannot be forged, and messages between proven
//! parts are authenticated (O7). Everything else may be hostile: the network keeps every
//! signed action and may submit it again at any time, in any order; the scheduler places
//! instances anywhere; the node VM may kill a running instance.
//!
//! All values are labels that are only compared: keys, action IDs, versions, instance IDs.
//!
//! Properties (ghost fields record what happened):
//! * O1a: no action ID is accepted twice.
//! * O1b: a deleted object never becomes live again.
//! * O1c: the object changes only through actions signed with its owner's key.
//! * O5 (SPEC since 18 December 2026): a start is a conditional log entry `Started(p, n)`,
//!   accepted only if the instance is still desired; so no instance starts while it is not
//!   desired in the current committed state, e.g. after the deletion of its pod was
//!   committed (`late_start`).
//! * Old O5 (before 18 December 2026): every start is justified by `desired` in the state its
//!   check read when it began (`bad_o5`). This model found that it allows a start after a
//!   committed delete or update, which led to the change.
//! * O6/P6: an exec request is delivered only after it is committed, at most once, and only
//!   to the run of the instance it names.

use crate::Model;

/// Action IDs available to the signers.
pub const NA: usize = 3;
/// Instance IDs available to the controller.
pub const NI: usize = 2;
/// Highest object version.
pub const VMAX: u8 = 2;
/// Nodes.
pub const NN: usize = 2;

pub const OWNER: u8 = 0;
pub const OTHER: u8 = 1;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    Create,
    Update,
    Delete,
    /// Exec, naming one instance.
    Exec(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Action {
    pub signer: u8,
    pub op: Op,
    /// The object version the signer saw (update, delete).
    pub ver: u8,
    /// Ghost: for exec, which run of the instance the owner saw (number of starts).
    pub run: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Obj {
    pub owner: u8,
    pub live: bool,
    pub ver: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Inst {
    /// Version of the pod this instance was created from.
    pub ver: u8,
    pub retired: bool,
    /// 0 = not placed, n + 1 = node n.
    pub node: u8,
    /// A node reported that this instance stopped.
    pub crashed: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Check {
    pub inst: u8,
    /// What the node agent decided from what it read.
    pub ok: bool,
    /// Ghost: `desired` in the committed state when the check began.
    pub truth: bool,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct State {
    pub obj: Option<Obj>,
    /// Signed actions, filled in order of action ID.
    pub signed: [Option<Action>; NA],
    /// The log's set of used action IDs (bit per ID).
    pub used: u8,
    pub inst: [Option<Inst>; NI],
    /// Per node: running instances, instances ever started, delivered actions (bits).
    pub running: [u8; NN],
    pub started: [u8; NN],
    pub delivered: [u8; NN],
    /// Per node: a check in progress.
    pub check: [Option<Check>; NN],
    /// Per node: cached `desired` bits (only used without a fresh read).
    pub cache: [u8; NN],
    // ---- ghost ----
    pub accepted: [u8; NA],
    pub deliveries: [u8; NA],
    pub starts: [u8; NI],
    pub was_deleted: bool,
    pub bad_key: bool,
    pub bad_o5: bool,
    pub bad_uncommitted: bool,
    pub bad_run: bool,
    pub late_start: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cmd {
    /// A signer signs an action with the next free action ID.
    Sign(u8, Op),
    /// The network submits signed action `a` to the API front end (any number of times).
    Submit(u8),
    /// The controller creates an instance from the live, current pod (one replica).
    CtrlCreate,
    /// The controller retires an instance whose pod is deleted or changed, or that stopped.
    CtrlRetire(u8),
    /// The scheduler places an instance on a node.
    Place(u8, u8),
    /// The node agent begins its check for starting an instance.
    Begin(u8, u8),
    /// The node agent finishes the check and starts the instance if it decided so.
    Finish(u8),
    /// The node VM kills a running instance.
    Crash(u8, u8),
    /// The node agent delivers exec request `a`.
    Deliver(u8, u8),
    /// The node agent refreshes its cache (only without a fresh read).
    Refresh(u8),
}

/// The rules under test. `Lifecycle::spec()` follows `SPEC.md`.
#[derive(Clone, Copy, Debug)]
pub struct Lifecycle {
    /// O1: an action ID is accepted only once.
    pub used_check: bool,
    /// Apply the used-ID check only to exec (update and delete rely on the version check).
    pub used_check_exec_only: bool,
    /// O1: update and delete apply only to the current version.
    pub version_check: bool,
    /// SPEC 5.1: object IDs are never reused (create needs an ID never seen).
    pub no_id_reuse: bool,
    /// O1: update and delete must be signed by the object's owner.
    pub key_check: bool,
    /// O5: the node agent reads the current committed state for each check.
    pub fresh_read: bool,
    /// SPEC 5.3: each start uses a new instance ID.
    pub new_instance_ids: bool,
    /// P6: the node agent remembers delivered requests.
    pub remember_delivered: bool,
    /// O6: deliver only committed requests.
    pub exec_committed: bool,
    /// O5: a start is a conditional log entry, accepted only if the instance is still
    /// desired at that moment. Off = the old O5: checked only when the check begins.
    pub conditional_start: bool,
}

impl Lifecycle {
    pub fn spec() -> Lifecycle {
        Lifecycle {
            used_check: true,
            used_check_exec_only: false,
            version_check: true,
            no_id_reuse: true,
            key_check: true,
            fresh_read: true,
            new_instance_ids: true,
            remember_delivered: true,
            exec_committed: true,
            conditional_start: true,
        }
    }

    /// The rules before 18 December 2026: the start checked when the check began.
    pub fn old_spec() -> Lifecycle {
        Lifecycle { conditional_start: false, ..Lifecycle::spec() }
    }

    /// O1a-c, O6, P6.
    fn common_ok(s: &State) -> bool {
        s.accepted.iter().all(|&n| n <= 1)
            && s.deliveries.iter().all(|&n| n <= 1)
            && !(s.was_deleted && s.obj.map_or(false, |o| o.live))
            && !s.bad_key
            && !s.bad_uncommitted
            && !s.bad_run
    }

    /// The properties of the specification: O1a-c, O5 (no start unless desired at that
    /// moment, which also gives design rule 8), O6, P6.
    pub fn spec_ok(s: &State) -> bool {
        Lifecycle::common_ok(s) && !s.late_start
    }

    /// The properties as the old O5 stated them: desired when the check began.
    pub fn old_o5_ok(s: &State) -> bool {
        Lifecycle::common_ok(s) && !s.bad_o5
    }
}

fn bit(i: u8) -> u8 {
    1 << i
}

/// SPEC 5.3: instance `i` is desired on node `n`.
fn desired(s: &State, n: u8, i: u8) -> bool {
    match (s.inst[i as usize], s.obj) {
        (Some(p), Some(o)) => !p.retired && p.node == n + 1 && o.live && p.ver == o.ver,
        _ => false,
    }
}

fn desired_bits(s: &State, n: u8) -> u8 {
    (0..NI as u8).filter(|&i| desired(s, n, i)).fold(0, |b, i| b | bit(i))
}

impl Lifecycle {
    /// SPEC 5.2, `accept`, for the rules switched on.
    fn submit(&self, s: &mut State, id: u8) -> Option<()> {
        let a = s.signed[id as usize]?;
        let check_used = self.used_check && (!self.used_check_exec_only || matches!(a.op, Op::Exec(_)));
        if check_used && s.used & bit(id) != 0 {
            return None;
        }
        match a.op {
            Op::Create => {
                let free = match s.obj {
                    None => true,
                    Some(o) => !self.no_id_reuse && !o.live,
                };
                if !free {
                    return None;
                }
                s.obj = Some(Obj { owner: a.signer, live: true, ver: 0 });
            }
            Op::Update | Op::Delete => {
                let o = s.obj.filter(|o| o.live)?;
                if self.version_check && a.ver != o.ver {
                    return None;
                }
                if self.key_check && a.signer != o.owner {
                    return None;
                }
                if a.signer != o.owner {
                    s.bad_key = true;
                }
                let mut o = o;
                if a.op == Op::Update {
                    if o.ver >= VMAX {
                        return None;
                    }
                    o.ver += 1;
                } else {
                    o.live = false;
                    s.was_deleted = true;
                }
                s.obj = Some(o);
            }
            Op::Exec(i) => {
                let o = s.obj.filter(|o| o.live)?;
                s.inst[i as usize]?;
                if self.key_check && a.signer != o.owner {
                    return None;
                }
            }
        }
        s.used |= bit(id);
        s.accepted[id as usize] = (s.accepted[id as usize] + 1).min(2);
        Some(())
    }
}

impl Model for Lifecycle {
    type State = State;
    type Cmd = Cmd;

    fn init(&self) -> Vec<State> {
        vec![State {
            obj: None,
            signed: [None; NA],
            used: 0,
            inst: [None; NI],
            running: [0; NN],
            started: [0; NN],
            delivered: [0; NN],
            check: [None; NN],
            cache: [0; NN],
            accepted: [0; NA],
            deliveries: [0; NA],
            starts: [0; NI],
            was_deleted: false,
            bad_key: false,
            bad_o5: false,
            bad_uncommitted: false,
            bad_run: false,
            late_start: false,
        }]
    }

    fn commands(&self) -> Vec<Cmd> {
        let mut v = vec![
            Cmd::Sign(OWNER, Op::Create),
            Cmd::Sign(OWNER, Op::Update),
            Cmd::Sign(OWNER, Op::Delete),
            Cmd::Sign(OTHER, Op::Delete),
            Cmd::CtrlCreate,
        ];
        for i in 0..NI as u8 {
            v.push(Cmd::Sign(OWNER, Op::Exec(i)));
            v.push(Cmd::CtrlRetire(i));
        }
        for a in 0..NA as u8 {
            v.push(Cmd::Submit(a));
        }
        for n in 0..NN as u8 {
            v.push(Cmd::Finish(n));
            if !self.fresh_read {
                v.push(Cmd::Refresh(n));
            }
            for i in 0..NI as u8 {
                v.push(Cmd::Place(i, n));
                v.push(Cmd::Begin(n, i));
                v.push(Cmd::Crash(n, i));
            }
            for a in 0..NA as u8 {
                v.push(Cmd::Deliver(n, a));
            }
        }
        v
    }

    fn step(&self, s0: &State, c: &Cmd) -> Option<State> {
        let mut s = s0.clone();
        match *c {
            Cmd::Sign(signer, op) => {
                let id = s.signed.iter().position(|a| a.is_none())?;
                let ver = s.obj.map_or(0, |o| o.ver);
                let run = match op {
                    // The owner asks for exec only on a run it can see.
                    Op::Exec(i) => {
                        let r = s.starts[i as usize];
                        let running = (0..NN).any(|n| s.running[n] & bit(i) != 0);
                        if r == 0 || !running {
                            return None;
                        }
                        r
                    }
                    _ => 0,
                };
                s.signed[id] = Some(Action { signer, op, ver, run });
            }
            Cmd::Submit(id) => self.submit(&mut s, id)?,
            Cmd::CtrlCreate => {
                let o = s.obj.filter(|o| o.live)?;
                if s.inst.iter().flatten().any(|p| !p.retired) {
                    return None;
                }
                let i = s.inst.iter().position(|p| p.is_none())?;
                s.inst[i] = Some(Inst { ver: o.ver, retired: false, node: 0, crashed: false });
            }
            Cmd::CtrlRetire(i) => {
                let mut p = s.inst[i as usize].filter(|p| !p.retired)?;
                let stale = match s.obj {
                    Some(o) => !o.live || o.ver != p.ver,
                    None => true,
                };
                if !(stale || p.crashed) {
                    return None;
                }
                p.retired = true;
                s.inst[i as usize] = Some(p);
            }
            Cmd::Place(i, n) => {
                let mut p = s.inst[i as usize].filter(|p| !p.retired && p.node == 0)?;
                p.node = n + 1;
                s.inst[i as usize] = Some(p);
            }
            Cmd::Begin(n, i) => {
                let k = n as usize;
                if s.check[k].is_some() || s.running[k] & bit(i) != 0 {
                    return None;
                }
                s.inst[i as usize].filter(|p| p.node == n + 1)?;
                let truth = desired(&s, n, i);
                let read = if self.fresh_read { truth } else { s.cache[k] & bit(i) != 0 };
                let fresh_id = !self.new_instance_ids || s.started[k] & bit(i) == 0;
                s.check[k] = Some(Check { inst: i, ok: read && fresh_id, truth });
            }
            Cmd::Finish(n) => {
                let k = n as usize;
                let ch = s.check[k].take()?;
                let i = ch.inst;
                let now = desired(&s, n, i);
                if ch.ok && (!self.conditional_start || now) {
                    s.running[k] |= bit(i);
                    s.started[k] |= bit(i);
                    s.starts[i as usize] = (s.starts[i as usize] + 1).min(2);
                    if !ch.truth {
                        s.bad_o5 = true;
                    }
                    if !now {
                        s.late_start = true;
                    }
                }
            }
            Cmd::Crash(n, i) => {
                let k = n as usize;
                if s.running[k] & bit(i) == 0 {
                    return None;
                }
                s.running[k] &= !bit(i);
                let mut p = s.inst[i as usize]?;
                p.crashed = true;
                s.inst[i as usize] = Some(p);
            }
            Cmd::Deliver(n, id) => {
                let k = n as usize;
                let a = s.signed[id as usize]?;
                let Op::Exec(i) = a.op else { return None };
                if s.running[k] & bit(i) == 0 {
                    return None;
                }
                let committed = s.accepted[id as usize] > 0;
                if self.exec_committed && !committed {
                    return None;
                }
                if self.remember_delivered && s.delivered[k] & bit(id) != 0 {
                    return None;
                }
                s.delivered[k] |= bit(id);
                s.deliveries[id as usize] = (s.deliveries[id as usize] + 1).min(2);
                if !committed {
                    s.bad_uncommitted = true;
                }
                if s.starts[i as usize] != a.run {
                    s.bad_run = true;
                }
            }
            Cmd::Refresh(n) => {
                s.cache[n as usize] = desired_bits(&s, n);
            }
        }
        if s == *s0 {
            return None;
        }
        Some(s)
    }
}
