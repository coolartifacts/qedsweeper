//! Orchestrator layer: pod groups in qed8s (`SPEC.md` D12), the life cycle of a group and
//! of the pods in it, checked on the design. Extends the pod life cycle model
//! (`lifecycle.rs`) to groups.
//!
//! A pod group is one VM that holds several pods of one owner. Inside the VM, the pods are
//! kept apart only by the guest kernel, which is untrusted: the platform can start and stop
//! the whole VM, but it cannot stop one pod inside it.
//!
//! The model: one PodGroup object of OWNER, two Pod objects that name it, one volume `r` of
//! OTHER, and OTHER's approval for `r`. The controller makes group instances (one VM each)
//! with a list of member pods; the node agent starts, connects and stops them. Hypotheses
//! from below: O1 (accepted actions follow `accept`, proven by the life cycle model and in
//! Isabelle), so owner actions are single atomic steps here; O2 (conditional entries are
//! checked and appended in one step); the VM manager stops a VM when told to (P2). The guest
//! kernel may do anything: asked to stop one pod, it may ignore the request. The node VM
//! may kill a group VM at any time.
//!
//! Properties (ghost fields record what happened):
//! * O13a, rule 8 for groups: whenever the platform starts a group VM or adds a pod to one,
//!   every pod alive in it is desired at that moment (`late_start`).
//! * O13b, one owner per VM: every pod alive in a group VM has the group's owner key
//!   (`bad_owner`).
//! * O13c, joining (O9): whenever a group VM gets the keys of `r`, or a pod joins a VM that
//!   holds them, every pod alive in it is a current member that `r`'s owner approved
//!   (`bad_join`).
//! * O13d, the log knows who runs: every pod alive in a group VM is in that VM's member list
//!   in the log (`hidden`).

use crate::Model;

/// Pods.
pub const NP: usize = 2;
/// Group instances (VMs) the controller may make.
pub const NG: usize = 3;
/// Highest version of the group and of the pods.
pub const VMAX: u8 = 1;

pub const OWNER: u8 = 0;
pub const OTHER: u8 = 1;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Obj {
    pub owner: u8,
    pub live: bool,
    pub ver: u8,
}

/// What OTHER's `UseApproval` for volume `r` names.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Target {
    Pod(u8),
    Group,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GInst {
    /// Group version this instance was made from.
    pub ver: u8,
    /// Member list in the log (bit per pod) and the pod versions it was made from.
    pub members: u8,
    pub mver: [u8; NP],
    pub retired: bool,
    /// `Started` was accepted (each instance is started at most once).
    pub started: bool,
    pub running: bool,
    /// `Connected(g, r)` was accepted.
    pub connected: bool,
    /// Ghost: pods actually alive in the VM (bit per pod).
    pub alive: u8,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct State {
    pub group: Option<Obj>,
    pub pods: [Option<Obj>; NP],
    /// OTHER's approval for `r`: what it names, and whether it is live.
    pub approval: Option<(Target, bool)>,
    pub ginst: [Option<GInst>; NG],
    // ---- ghost ----
    pub late_start: bool,
    pub bad_owner: bool,
    pub bad_join: bool,
    pub hidden: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cmd {
    // Accepted owner actions (O1).
    CreateGroup,
    UpdateGroup,
    DeleteGroup,
    /// A signer creates pod `j`, naming the group.
    CreatePod(u8, u8),
    UpdatePod(u8),
    DeletePod(u8),
    /// OTHER approves `r` for a pod or for the group.
    Approve(Target),
    Withdraw,
    /// The controller makes a group instance with these members (bits).
    CtrlCreate(u8),
    /// The controller retires a group instance whose group or a member changed, or that stopped.
    CtrlRetire(u8),
    /// The node agent starts a group instance (conditional entry `Started`).
    Start(u8),
    /// The node agent connects a group instance to `r` (conditional entry `Connected`).
    Connect(u8),
    /// The VM is stopped: by the node agent through the VM manager, or killed by the node VM.
    Stop(u8),
    /// Only with `add_members`: pod `j` joins a running group instance (conditional entry).
    AddMember(u8, u8),
    /// Only without `restart_on_change`: the node agent removes pod `j` from the member list
    /// and asks the guest to stop it; the guest obeys or not.
    RemoveMember(u8, u8, bool),
}

/// The rules under test. `Groups::spec()` follows `SPEC.md` D12.
#[derive(Clone, Copy, Debug)]
pub struct Groups {
    /// A pod may name only a group with its own owner key.
    pub owner_check: bool,
    /// `Started(g)` checks every member, not only the group.
    pub start_checks_members: bool,
    /// `Connected(g, r)` needs an approval naming the group; off: one naming any member pod.
    pub group_consent: bool,
    /// A change of a member ends the whole group instance; off: the node agent asks the guest
    /// to stop that pod and the instance goes on.
    pub restart_on_change: bool,
    /// Pods may join a running group instance.
    pub add_members: bool,
    /// Joining a connected instance checks the approval again.
    pub add_rechecks_join: bool,
}

impl Groups {
    pub fn spec() -> Groups {
        Groups {
            owner_check: true,
            start_checks_members: true,
            group_consent: true,
            restart_on_change: true,
            add_members: false,
            add_rechecks_join: true,
        }
    }

    /// The spec, plus pods joining running group instances.
    pub fn with_add() -> Groups {
        Groups { add_members: true, ..Groups::spec() }
    }

    pub fn ok(s: &State) -> bool {
        !s.late_start && !s.bad_owner && !s.bad_join && !s.hidden
    }
}

fn bit(i: u8) -> u8 {
    1 << i
}

fn bits(m: u8) -> impl Iterator<Item = u8> {
    (0..NP as u8).filter(move |&j| m & bit(j) != 0)
}

/// Pod `j` at version `v` is a desired member of the group.
fn pod_desired(s: &State, j: u8, v: u8) -> bool {
    matches!((s.group, s.pods[j as usize]), (Some(g), Some(p)) if g.live && p.live && p.ver == v)
}

/// Pod `j` is a current member: live, at its current version, and its group is live.
fn pod_current(s: &State, j: u8) -> bool {
    s.pods[j as usize].map_or(false, |p| pod_desired(s, j, p.ver))
}

impl Groups {
    /// The group instance is desired: group live at the version used, not retired, and
    /// (with `start_checks_members`) every member desired at the version used.
    fn desired(&self, s: &State, g: &GInst) -> bool {
        let group_ok = s.group.map_or(false, |o| o.live && o.ver == g.ver) && !g.retired;
        group_ok && (!self.start_checks_members || bits(g.members).all(|j| pod_desired(s, j, g.mver[j as usize])))
    }

    /// `joined(S, g, r)`: the approval for `r` is live and names the group (or, without
    /// `group_consent`, one of the instance's members).
    fn joined(&self, s: &State, g: &GInst) -> bool {
        match s.approval {
            Some((Target::Group, true)) => true,
            Some((Target::Pod(j), true)) => !self.group_consent && g.members & bit(j) != 0,
            _ => false,
        }
    }

    /// What `r`'s owner actually agreed to for pod `j`: a live approval for the group or for `j`.
    fn approved(s: &State, j: u8) -> bool {
        matches!(s.approval, Some((Target::Group, true))) || s.approval == Some((Target::Pod(j), true))
    }

    /// Record the properties after the VM of instance `gi` changed.
    fn ghosts(s: &mut State, gi: usize, decision: bool) {
        let g = s.ginst[gi].unwrap();
        let owner = s.group.map(|o| o.owner);
        for j in bits(g.alive) {
            if s.pods[j as usize].map(|p| p.owner) != owner {
                s.bad_owner = true;
            }
            if g.members & bit(j) == 0 {
                s.hidden = true;
            }
            if decision && !pod_current(s, j) {
                s.late_start = true;
            }
            if decision && g.connected && !(pod_current(s, j) && Groups::approved(s, j)) {
                s.bad_join = true;
            }
        }
    }
}

impl Model for Groups {
    type State = State;
    type Cmd = Cmd;

    fn init(&self) -> Vec<State> {
        vec![State {
            group: None,
            pods: [None; NP],
            approval: None,
            ginst: [None; NG],
            late_start: false,
            bad_owner: false,
            bad_join: false,
            hidden: false,
        }]
    }

    fn commands(&self) -> Vec<Cmd> {
        let mut v = vec![
            Cmd::CreateGroup,
            Cmd::UpdateGroup,
            Cmd::DeleteGroup,
            Cmd::Approve(Target::Group),
            Cmd::Withdraw,
        ];
        for j in 0..NP as u8 {
            v.push(Cmd::CreatePod(j, OWNER));
            v.push(Cmd::CreatePod(j, OTHER));
            v.push(Cmd::UpdatePod(j));
            v.push(Cmd::DeletePod(j));
            v.push(Cmd::Approve(Target::Pod(j)));
        }
        for m in 1..(1u8 << NP) {
            v.push(Cmd::CtrlCreate(m));
        }
        for g in 0..NG as u8 {
            v.push(Cmd::CtrlRetire(g));
            v.push(Cmd::Start(g));
            v.push(Cmd::Connect(g));
            v.push(Cmd::Stop(g));
            for j in 0..NP as u8 {
                if self.add_members {
                    v.push(Cmd::AddMember(g, j));
                }
                if !self.restart_on_change {
                    v.push(Cmd::RemoveMember(g, j, true));
                    v.push(Cmd::RemoveMember(g, j, false));
                }
            }
        }
        v
    }

    fn step(&self, s0: &State, c: &Cmd) -> Option<State> {
        let mut s = s0.clone();
        match *c {
            Cmd::CreateGroup => {
                if s.group.is_some() {
                    return None;
                }
                s.group = Some(Obj { owner: OWNER, live: true, ver: 0 });
            }
            Cmd::UpdateGroup | Cmd::DeleteGroup => {
                let mut o = s.group.filter(|o| o.live)?;
                if *c == Cmd::UpdateGroup {
                    if o.ver >= VMAX {
                        return None;
                    }
                    o.ver += 1;
                } else {
                    o.live = false;
                }
                s.group = Some(o);
            }
            Cmd::CreatePod(j, signer) => {
                if s.pods[j as usize].is_some() {
                    return None;
                }
                let g = s.group.filter(|o| o.live)?;
                if self.owner_check && g.owner != signer {
                    return None;
                }
                s.pods[j as usize] = Some(Obj { owner: signer, live: true, ver: 0 });
            }
            Cmd::UpdatePod(j) | Cmd::DeletePod(j) => {
                let mut p = s.pods[j as usize].filter(|p| p.live)?;
                if matches!(c, Cmd::UpdatePod(_)) {
                    if p.ver >= VMAX {
                        return None;
                    }
                    p.ver += 1;
                } else {
                    p.live = false;
                }
                s.pods[j as usize] = Some(p);
            }
            Cmd::Approve(t) => {
                if s.approval.is_some() {
                    return None;
                }
                if let Target::Pod(j) = t {
                    s.pods[j as usize].filter(|p| p.live)?;
                }
                s.approval = Some((t, true));
            }
            Cmd::Withdraw => {
                let (t, live) = s.approval?;
                if !live {
                    return None;
                }
                s.approval = Some((t, false));
            }
            Cmd::CtrlCreate(m) => {
                // O3 safety for groups: from the live group, with live member pods at their
                // current versions; at most one active instance.
                let o = s.group.filter(|o| o.live)?;
                if s.ginst.iter().flatten().any(|g| !g.retired) {
                    return None;
                }
                let mut mver = [0; NP];
                for j in bits(m) {
                    let p = s.pods[j as usize].filter(|p| p.live)?;
                    mver[j as usize] = p.ver;
                }
                let i = s.ginst.iter().position(|g| g.is_none())?;
                s.ginst[i] = Some(GInst {
                    ver: o.ver,
                    members: m,
                    mver,
                    retired: false,
                    started: false,
                    running: false,
                    connected: false,
                    alive: 0,
                });
            }
            Cmd::CtrlRetire(gi) => {
                let mut g = s.ginst[gi as usize].filter(|g| !g.retired)?;
                let group_stale = s.group.map_or(true, |o| !o.live || o.ver != g.ver);
                let member_stale = bits(g.members).any(|j| !pod_desired(&s, j, g.mver[j as usize]));
                let stopped = g.started && !g.running;
                // Without restart_on_change, a changed member does not end the instance.
                if !(group_stale || (self.restart_on_change && member_stale) || stopped) {
                    return None;
                }
                g.retired = true;
                s.ginst[gi as usize] = Some(g);
            }
            Cmd::Start(gi) => {
                let mut g = s.ginst[gi as usize].filter(|g| !g.started)?;
                if !self.desired(&s, &g) {
                    return None;
                }
                g.started = true;
                g.running = true;
                g.alive = g.members;
                s.ginst[gi as usize] = Some(g);
                Groups::ghosts(&mut s, gi as usize, true);
            }
            Cmd::Connect(gi) => {
                let mut g = s.ginst[gi as usize].filter(|g| g.running && !g.connected)?;
                if !self.desired(&s, &g) || !self.joined(&s, &g) {
                    return None;
                }
                g.connected = true;
                s.ginst[gi as usize] = Some(g);
                Groups::ghosts(&mut s, gi as usize, true);
            }
            Cmd::Stop(gi) => {
                let mut g = s.ginst[gi as usize].filter(|g| g.running)?;
                g.running = false;
                g.connected = false;
                g.alive = 0;
                s.ginst[gi as usize] = Some(g);
            }
            Cmd::AddMember(gi, j) => {
                let mut g = s.ginst[gi as usize].filter(|g| g.running && g.members & bit(j) == 0)?;
                let p = s.pods[j as usize].filter(|p| p.live)?;
                if !self.desired(&s, &g) || !pod_desired(&s, j, p.ver) {
                    return None;
                }
                g.members |= bit(j);
                g.mver[j as usize] = p.ver;
                if g.connected && self.add_rechecks_join && !self.joined(&s, &g) {
                    return None;
                }
                g.alive |= bit(j);
                s.ginst[gi as usize] = Some(g);
                Groups::ghosts(&mut s, gi as usize, true);
            }
            Cmd::RemoveMember(gi, j, obeys) => {
                let mut g = s.ginst[gi as usize].filter(|g| g.running && g.members & bit(j) != 0)?;
                g.members &= !bit(j);
                if obeys {
                    g.alive &= !bit(j);
                }
                s.ginst[gi as usize] = Some(g);
                Groups::ghosts(&mut s, gi as usize, false);
            }
        }
        // Forget what no later step reads: a retired, stopped instance only takes its slot;
        // a deleted object's version and a withdrawn approval's target are never read again.
        for g in s.ginst.iter_mut().flatten() {
            if g.retired && !g.running {
                *g = GInst { ver: 0, members: 0, mver: [0; NP], retired: true, started: true, running: false, connected: false, alive: 0 };
            }
        }
        for o in s.pods.iter_mut().chain(std::iter::once(&mut s.group)).flatten() {
            if !o.live {
                o.ver = 0;
            }
        }
        if let Some((_, false)) = s.approval {
            s.approval = Some((Target::Group, false));
        }
        if s == *s0 {
            return None;
        }
        Some(s)
    }
}
