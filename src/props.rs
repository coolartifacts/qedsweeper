use crate::pair::{IPair, Pair, Secrets};
use crate::{certify, explore, Domains, Limits, Model, Reach};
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
///    the other domains (`pair.rs`). It gives either a real attack or a proof. For an
///    intransitive policy, the second run is the ipurge of the first (`IPair`); the quick test
///    is sound for it as well (Rushby's unwinding theorem). A proof for an intransitive policy
///    does not exclude indirect flows: it allows those relayed along allowed steps.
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
    // For an intransitive policy, try the transitive rule first: it explores far fewer states,
    // and if it proves separation, the intransitive property follows (purge security implies
    // ipurge security: ipurge drops only commands that purge drops too, so the purge of the
    // ipurge is the purge). An attack it finds is a real flow, perhaps an indirect one;
    // the ipurge check then tells whether the intransitive policy allows it.
    let ipurge = crate::pair::intransitive(m);
    if ipurge {
        let mut total = 0;
        let mut all = true;
        for u in m.domains() {
            let pair = Pair { m, observer: u };
            let rep = check_invariant(&pair, |p| pair.same_view(p), lim);
            total += rep.states;
            if rep.kind != Kind::Proven || rep.certified != Some(true) {
                all = false;
                break;
            }
        }
        if all {
            let mut out = Report::new(
                Kind::Proven,
                total,
                format!("{first_note}the transitive exact check proved it, which implies the intransitive property"),
                t0,
            );
            out.certified = Some(true);
            return out;
        }
    }
    for u in m.domains() {
        let rep = if ipurge {
            let pair = IPair::new(m, u);
            check_invariant(&pair, |p| pair.same_view(p), lim)
        } else {
            let pair = Pair { m, observer: u };
            check_invariant(&pair, |p| pair.same_view(p), lim)
        };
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

/// A model whose states that break `pred` have no successors: the search stops where the
/// property first breaks, so it can finish even when the broken runs would go on forever.
struct StopAtBreak<'a, M, P> {
    m: &'a M,
    pred: P,
}

impl<'a, M: Model, P: Fn(&M::State) -> bool + Sync> Model for StopAtBreak<'a, M, P> {
    type State = M::State;
    type Cmd = M::Cmd;
    fn init(&self) -> Vec<M::State> {
        self.m.init()
    }
    fn commands(&self) -> Vec<M::Cmd> {
        self.m.commands()
    }
    fn step(&self, s: &M::State, c: &M::Cmd) -> Option<M::State> {
        if (self.pred)(s) {
            self.m.step(s, c)
        } else {
            None
        }
    }
    fn command_count(&self) -> u128 {
        self.m.command_count()
    }
}

/// The search of `all_counterexamples` alone: states where `pred` is broken are not expanded.
pub fn explore_until_break<M: Model>(m: &M, pred: &(impl Fn(&M::State) -> bool + Sync), lim: &Limits) -> Reach<M::State, M::Cmd> {
    explore(&StopAtBreak { m, pred }, lim)
}

/// Finds every way a property breaks: every step from a reachable state where it holds to a
/// state where it does not. The steps are grouped by `kind(before, command, after)`; for each
/// group the report gives the number of such steps and a shortest trace. If the property never
/// breaks, this is the same as `check_invariant`.
pub fn all_counterexamples<M: Model>(
    m: &M,
    pred: impl Fn(&M::State) -> bool + Sync,
    kind: impl Fn(&M::State, &M::Cmd, &M::State) -> String + Sync,
    lim: &Limits,
) -> Report {
    let t0 = Instant::now();
    let r = explore_until_break(m, &pred, lim);
    if r.states.iter().all(|s| pred(s)) {
        if !r.complete {
            let why = r.stop.clone().unwrap_or_default();
            return Report::new(Kind::Undecided, r.states.len(), format!("no counterexample found, but stopped: {why}"), t0);
        }
        return certified(m, Report::new(Kind::Proven, r.states.len(), "", t0), certify::invariant(m, &r.states, &pred), t0);
    }
    group_breaks(m, &r, &pred, &kind, lim.threads, t0)
}

/// The second half of `all_counterexamples`, for a search that stopped where the property
/// first breaks (also one made on the GPU): every step from a state where `pred` holds to one
/// where it does not, grouped by `kind`, with a shortest trace for each group.
pub fn group_breaks<M: Model>(
    m: &M,
    r: &Reach<M::State, M::Cmd>,
    pred: &(impl Fn(&M::State) -> bool + Sync),
    kind: &(impl Fn(&M::State, &M::Cmd, &M::State) -> String + Sync),
    threads: usize,
    t0: Instant,
) -> Report {
    // Every breaking step, in parallel over the good states. States are in search order, so
    // the first example of each group has a shortest trace.
    let threads = threads.max(1);
    let chunk = r.states.len().div_ceil(threads);
    let groups: Vec<HashMap<String, (usize, usize, usize)>> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads)
            .map(|k| {
                let (r, pred, kind) = (r, pred, kind);
                sc.spawn(move || {
                    let mut g: HashMap<String, (usize, usize, usize)> = HashMap::new();
                    let lo = (k * chunk).min(r.states.len());
                    let hi = ((k + 1) * chunk).min(r.states.len());
                    for i in lo..hi {
                        let s = &r.states[i];
                        if !pred(s) {
                            continue;
                        }
                        for (ci, c) in r.cmds.iter().enumerate() {
                            if let Some(t) = m.step(s, c) {
                                if !pred(&t) {
                                    let e = g.entry(kind(s, c, &t)).or_insert((0, i, ci));
                                    e.0 += 1;
                                }
                            }
                        }
                    }
                    g
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut all: HashMap<String, (usize, usize, usize)> = HashMap::new();
    for g in groups {
        for (k, (n, i, ci)) in g {
            let e = all.entry(k).or_insert((0, i, ci));
            e.0 += n;
            if i < e.1 {
                e.1 = i;
                e.2 = ci;
            }
        }
    }
    let mut list: Vec<_> = all.into_iter().collect();
    list.sort_by_key(|(_, (n, i, _))| (*i, usize::MAX - *n));
    let total: usize = list.iter().map(|(_, (n, _, _))| n).sum();
    let bad = r.states.iter().filter(|s| !pred(s)).count();
    let scope = if r.complete { "all of them" } else { "the search stopped early, so there may be more" };
    let mut rep = Report::new(
        Kind::Refuted,
        r.states.len(),
        format!("the property breaks in {} kinds of step ({total} steps into {bad} broken states; {scope})", list.len()),
        t0,
    );
    for (n, (k, (count, i, ci))) in list.iter().enumerate() {
        rep.trace.push(format!("kind {}: {k} ({count} steps). A shortest trace:", n + 1));
        for line in r.trace(*i) {
            rep.trace.push(format!("  {line}"));
        }
        let c = &r.cmds[*ci];
        rep.trace.push(format!("  {:?}  ->  {:?}", c, m.step(&r.states[*i], c).unwrap()));
    }
    rep
}

/// The exact check alone, without the quick test: for each observer, the pair search, with the
/// ipurge rule if `intransitive_rule` is set and the transitive rule otherwise. Used to compare
/// the two rules on the same model.
pub fn check_separation_exact<M: Domains>(m: &M, intransitive_rule: bool, lim: &Limits) -> Report {
    let t0 = Instant::now();
    let mut total = 0;
    for u in m.domains() {
        let rep = if intransitive_rule {
            let pair = IPair::new(m, u);
            check_invariant(&pair, |p| pair.same_view(p), lim)
        } else {
            let pair = Pair { m, observer: u };
            check_invariant(&pair, |p| pair.same_view(p), lim)
        };
        total += rep.states;
        if rep.kind != Kind::Proven || rep.certified != Some(true) {
            let mut out = Report::new(rep.kind, total, format!("observer {u:?}: {}", rep.detail), t0);
            out.trace = rep.trace;
            return out;
        }
    }
    let mut out = Report::new(Kind::Proven, total, "the exact check proved separation for every observer", t0);
    out.certified = Some(true);
    out
}

/// Checks that `observers` see nothing of the values that `vary` changes in the commands:
/// two runs with the same commands, the second with the varied values.
pub fn check_secret<M: Domains>(
    m: &M,
    vary: impl Fn(&M::Cmd) -> M::Cmd + Sync,
    observers: Vec<M::Dom>,
    lim: &Limits,
) -> Report {
    let pair = Secrets { m, vary, observers };
    check_invariant(&pair, |p| pair.same_views(p), lim)
}
