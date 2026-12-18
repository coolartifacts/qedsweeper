use crate::pair::Pair;
use crate::{certify, explore, Domains, Limits, Model};
use std::collections::HashMap;
use std::time::Instant;

/// The three possible results.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The certificate is complete and the separate checker accepted it.
    Proven,
    /// A sequence of commands breaks the property.
    Refuted,
    /// The model is too large for the limits, or its classes are not right.
    Undecided,
}

#[derive(Clone, Debug)]
pub struct Report {
    pub kind: Kind,
    pub states: usize,
    /// For proven results: did the separate checker accept the certificate?
    pub certified: Option<bool>,
    pub detail: String,
    pub trace: Vec<String>,
    pub millis: u128,
}

impl Report {
    fn new(kind: Kind, states: usize, detail: impl Into<String>, t0: Instant) -> Report {
        Report { kind, states, certified: None, detail: detail.into(), trace: Vec::new(), millis: t0.elapsed().as_millis() }
    }
}

/// Checks that a property holds in every reachable state.
pub fn check_invariant<M: Model>(m: &M, pred: impl Fn(&M::State) -> bool, lim: &Limits) -> Report {
    let t0 = Instant::now();
    let r = explore(m, lim);
    // States are in search order, so the first violation has a shortest trace.
    if let Some(i) = r.states.iter().position(|s| !pred(s)) {
        let mut rep = Report::new(Kind::Refuted, r.states.len(), "the property is broken in a reachable state", t0);
        rep.trace = r.trace(i);
        return rep;
    }
    if !r.complete {
        let why = r.stop.clone().unwrap_or_default();
        return Report::new(Kind::Undecided, r.states.len(), format!("no counterexample found, but stopped: {why}"), t0);
    }
    certified(m, Report::new(Kind::Proven, r.states.len(), "", t0), certify::invariant(m, &r.states, &pred), t0)
}

/// Checks separation between domains in two steps.
///
/// 1. Quick test, the unwinding conditions, on the reachable states:
///    * step consistency: if two states look the same to `u` and to the actor of `c`,
///      they still look the same to `u` after `c`;
///    * local respect: a command whose actor may not influence `u` does not change what `u` sees.
///    A command that is not enabled leaves the state unchanged. If both hold, separation is proven.
/// 2. The conditions are stricter than separation itself, so a failure may be a false alarm.
///    Then the exact check runs: two runs side by side, with and without the commands of
///    the other domains (`pair.rs`). It gives either a real attack or a proof.
pub fn check_separation<M: Domains>(m: &M, lim: &Limits) -> Report {
    let t0 = Instant::now();
    let r = explore(m, lim);
    let quick = find_violation(m, &r.states, &r.cmds);
    if quick.is_none() && r.complete {
        return certified(m, Report::new(Kind::Proven, r.states.len(), "", t0), certify::separation(m, &r.states), t0);
    }
    let first_note = match &quick {
        Some((why, _, _)) => format!("quick test failed ({why}); "),
        None => format!("quick test stopped ({}); ", r.stop.clone().unwrap_or_default()),
    };
    let mut total = 0;
    let mut undecided = None;
    for u in m.domains() {
        let pair = Pair { m, observer: u };
        let rep = check_invariant(&pair, |p| pair.same_view(p), lim);
        total += rep.states;
        match rep.kind {
            Kind::Refuted => {
                let mut out = Report::new(
                    Kind::Refuted,
                    total,
                    format!(
                        "{u:?} can tell whether other domains acted: it sees a difference between the first run \
                         and the second, which skips the OnlyFirst commands"
                    ),
                    t0,
                );
                out.trace = rep.trace;
                return out;
            }
            Kind::Undecided => undecided = Some(rep.detail),
            Kind::Proven if rep.certified != Some(true) => undecided = Some(rep.detail),
            Kind::Proven => {}
        }
    }
    let mut out = match undecided {
        Some(why) => Report::new(Kind::Undecided, total, format!("{first_note}exact check: {why}"), t0),
        None => Report::new(Kind::Proven, total, format!("{first_note}the exact check proved separation"), t0),
    };
    if out.kind == Kind::Proven {
        out.certified = Some(true);
    }
    out
}

fn certified<M: Model>(_m: &M, mut rep: Report, cert: Result<(), String>, t0: Instant) -> Report {
    match cert {
        Ok(()) => rep.certified = Some(true),
        Err(e) => {
            rep.kind = Kind::Undecided;
            rep.certified = Some(false);
            rep.detail = format!("the checker rejected the certificate: {e}");
        }
    }
    rep.millis = t0.elapsed().as_millis();
    rep
}

/// Grouped by projection: states with the same views go into one group, and the
/// command is applied to the whole group. No pairs of states are listed.
fn find_violation<M: Domains>(m: &M, states: &[M::State], cmds: &[M::Cmd]) -> Option<(String, usize, usize)> {
    for u in m.domains() {
        for c in cmds {
            let a = m.actor(c);
            let after = |s: &M::State| m.step(s, c).unwrap_or_else(|| s.clone());
            let local = !m.may_flow(a, u);
            let mut groups: HashMap<(M::View, M::View), (usize, M::View)> = HashMap::new();
            for (i, s) in states.iter().enumerate() {
                let next = m.view(&after(s), u);
                if local && next != m.view(s, u) {
                    return Some((format!("{c:?}, issued by {a:?}, changes what {u:?} sees"), i, i));
                }
                let key = (m.view(s, u), m.view(s, a));
                match groups.get(&key) {
                    Some((j, seen)) if *seen != next => {
                        let who = if u == a { format!("{u:?}") } else { format!("{u:?} and {a:?}") };
                        return Some((
                            format!("two states look the same to {who}, but look different to {u:?} after {c:?}"),
                            *j,
                            i,
                        ));
                    }
                    Some(_) => {}
                    None => {
                        groups.insert(key, (i, next));
                    }
                }
            }
        }
    }
    None
}
