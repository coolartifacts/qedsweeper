//! Orchestrator layer: connecting a pod to another owner's network or volume in qed8s
//! (`SPEC.md` sections 5 and 7: O1, O9), checked on the design.
//!
//! Owner A has a running pod whose spec declares resource R (a network or a volume) of
//! owner B. The pod may use R only while a live `UseApproval` signed by B names R and the
//! pod (`joined`). B can give approvals and withdraw them (delete them); A can delete the
//! pod; B can delete R. The node agent of the pod's node connects and disconnects it.
//! The network keeps every signed action and may submit it again at any time; the node
//! VM may break a connection. Hypotheses from below as in `lifecycle.rs` (O2, O7,
//! unforgeable signatures).
//!
//! Properties (ghost fields record what happened):
//! * O1a: no action ID is accepted twice; O1b: a withdrawn approval never becomes live again.
//! * O9 (SPEC since 18 December 2026): a connect is a conditional log entry
//!   `Connected(p, r, n)`, accepted only if still joined; so after a withdrawal is committed
//!   the pod is not connected again without a new approval (`late_connect`).
//! * Old O9 (before 18 December 2026): every connect is justified by `joined` in the state its
//!   check read when it began (`bad_old`). This model found that it allows a connect after a
//!   committed withdrawal, which led to the change.
//! * Consent: `joined` holds only through an approval signed by B, the resource's owner
//!   (checked with the truth, independently of what the platform computes).

use crate::Model;

/// Action IDs available to the signers.
pub const NA: usize = 3;
/// Object IDs for approvals.
pub const NAP: usize = 2;

pub const A: u8 = 0;
pub const B: u8 = 1;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    /// Create an approval with the next free approval ID.
    CreateApproval,
    /// Withdraw approval `i`.
    DeleteApproval(u8),
    DeletePod,
    DeleteRes,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Action {
    pub signer: u8,
    pub op: Op,
    /// For `CreateApproval`: the approval ID it creates (fixed when signed).
    pub obj: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Approval {
    pub signer: u8,
    pub live: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Check {
    /// What the node agent decided from what it read.
    pub ok: bool,
    /// Ghost: really joined in the committed state when the check began.
    pub truth: bool,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct State {
    pub pod_live: bool,
    pub res_live: bool,
    pub approvals: [Option<Approval>; NAP],
    pub signed: [Option<Action>; NA],
    pub used: u8,
    pub check: Option<Check>,
    pub connected: bool,
    /// The node agent's cached view of `joined` (only without a fresh read).
    pub cache: bool,
    // ---- ghost ----
    pub accepted: [u8; NA],
    pub withdrawn: u8,
    pub bad_old: bool,
    pub late_connect: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cmd {
    Sign(u8, Op),
    Submit(u8),
    /// The node agent begins its check for connecting the pod to R.
    Begin,
    /// The node agent finishes the check and connects if it decided so.
    Finish,
    /// The pod is disconnected (node agent, or the node VM breaking the connection).
    Disconnect,
    Refresh,
}

#[derive(Clone, Copy, Debug)]
pub struct Joining {
    /// O1: an action ID is accepted only once.
    pub used_check: bool,
    /// SPEC 5.1: object IDs are never reused.
    pub no_id_reuse: bool,
    /// SPEC 5.2: a `UseApproval` must be signed by the resource's owner.
    pub owner_check: bool,
    /// The node agent reads the current committed state for each check.
    pub fresh_read: bool,
    /// O9: a connect is a conditional log entry, accepted only if still joined.
    /// Off = the old O9: checked only when the check begins.
    pub conditional_connect: bool,
}

impl Joining {
    /// The SPEC: a connect is a conditional log entry.
    pub fn spec() -> Joining {
        Joining { used_check: true, no_id_reuse: true, owner_check: true, fresh_read: true, conditional_connect: true }
    }

    /// The rules before 18 December 2026: the connect checked when the check began.
    pub fn old_spec() -> Joining {
        Joining { conditional_connect: false, ..Joining::spec() }
    }

    fn common_ok(s: &State) -> bool {
        s.accepted.iter().all(|&n| n <= 1)
            && (0..NAP).all(|i| !(s.withdrawn & (1 << i) != 0 && s.approvals[i].map_or(false, |a| a.live)))
    }

    /// O1 and the old O9: joined when the check began.
    pub fn old_ok(s: &State) -> bool {
        Joining::common_ok(s) && !s.bad_old
    }

    /// O1 and O9: never connected while not joined.
    pub fn spec_ok(s: &State) -> bool {
        Joining::common_ok(s) && !s.late_connect
    }
}

/// Really joined: the pod and R are live and a live approval signed by B exists.
fn joined_truth(s: &State) -> bool {
    s.pod_live && s.res_live && s.approvals.iter().flatten().any(|a| a.live && a.signer == B)
}

/// What the platform computes: any live approval counts (the owner check happens on accept).
fn joined_computed(s: &State) -> bool {
    s.pod_live && s.res_live && s.approvals.iter().flatten().any(|a| a.live)
}

impl Joining {
    fn submit(&self, s: &mut State, id: u8) -> Option<()> {
        let a = s.signed[id as usize]?;
        if self.used_check && s.used & (1 << id) != 0 {
            return None;
        }
        match a.op {
            Op::CreateApproval => {
                let i = a.obj as usize;
                let free = match s.approvals[i] {
                    None => true,
                    Some(x) => !self.no_id_reuse && !x.live,
                };
                if !free || !s.res_live {
                    return None;
                }
                if self.owner_check && a.signer != B {
                    return None;
                }
                s.approvals[i] = Some(Approval { signer: a.signer, live: true });
            }
            Op::DeleteApproval(i) => {
                let mut x = s.approvals[i as usize].filter(|x| x.live)?;
                if a.signer != x.signer {
                    return None;
                }
                x.live = false;
                s.approvals[i as usize] = Some(x);
                s.withdrawn |= 1 << i;
            }
            Op::DeletePod => {
                if a.signer != A || !s.pod_live {
                    return None;
                }
                s.pod_live = false;
            }
            Op::DeleteRes => {
                if a.signer != B || !s.res_live {
                    return None;
                }
                s.res_live = false;
            }
        }
        s.used |= 1 << id;
        s.accepted[id as usize] = (s.accepted[id as usize] + 1).min(2);
        Some(())
    }
}

impl Model for Joining {
    type State = State;
    type Cmd = Cmd;

    fn init(&self) -> Vec<State> {
        vec![State {
            pod_live: true,
            res_live: true,
            approvals: [None; NAP],
            signed: [None; NA],
            used: 0,
            check: None,
            connected: false,
            cache: false,
            accepted: [0; NA],
            withdrawn: 0,
            bad_old: false,
            late_connect: false,
        }]
    }

    fn commands(&self) -> Vec<Cmd> {
        let mut v = vec![
            Cmd::Sign(B, Op::CreateApproval),
            Cmd::Sign(A, Op::CreateApproval),
            Cmd::Sign(A, Op::DeletePod),
            Cmd::Sign(B, Op::DeleteRes),
            Cmd::Begin,
            Cmd::Finish,
            Cmd::Disconnect,
        ];
        for i in 0..NAP as u8 {
            v.push(Cmd::Sign(B, Op::DeleteApproval(i)));
        }
        for a in 0..NA as u8 {
            v.push(Cmd::Submit(a));
        }
        if !self.fresh_read {
            v.push(Cmd::Refresh);
        }
        v
    }

    fn step(&self, s0: &State, c: &Cmd) -> Option<State> {
        let mut s = s0.clone();
        match *c {
            Cmd::Sign(signer, op) => {
                let id = s.signed.iter().position(|a| a.is_none())?;
                let obj = match op {
                    // The signer names the next approval ID it has not yet used in a signature.
                    Op::CreateApproval => {
                        let taken = |i: usize| {
                            s.approvals[i].is_some()
                                || s.signed.iter().flatten().any(|x| x.op == Op::CreateApproval && x.obj as usize == i)
                        };
                        let i = (0..NAP).find(|&i| !taken(i));
                        // Without the no-reuse rule, a withdrawn ID may be named again.
                        let i = i.or_else(|| {
                            if self.no_id_reuse {
                                None
                            } else {
                                (0..NAP).find(|&i| s.approvals[i].map_or(false, |x| !x.live))
                            }
                        })?;
                        i as u8
                    }
                    _ => 0,
                };
                s.signed[id] = Some(Action { signer, op, obj });
            }
            Cmd::Submit(id) => self.submit(&mut s, id)?,
            Cmd::Begin => {
                if s.check.is_some() || s.connected {
                    return None;
                }
                let truth = joined_truth(&s);
                let read = if self.fresh_read { joined_computed(&s) } else { s.cache };
                s.check = Some(Check { ok: read, truth });
            }
            Cmd::Finish => {
                let ch = s.check.take()?;
                if ch.ok && (!self.conditional_connect || joined_computed(&s)) {
                    s.connected = true;
                    if !ch.truth {
                        s.bad_old = true;
                    }
                    if !joined_truth(&s) {
                        s.late_connect = true;
                    }
                }
            }
            Cmd::Disconnect => {
                if !s.connected {
                    return None;
                }
                s.connected = false;
            }
            Cmd::Refresh => s.cache = joined_computed(&s),
        }
        if s == *s0 {
            return None;
        }
        Some(s)
    }
}
