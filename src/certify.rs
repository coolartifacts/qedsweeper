//! The small checker. It shares no code with the search: it only receives a set of
//! states (the certificate) and confirms it. This is the part that would be proven.

use crate::{Domains, Model};
use std::collections::{HashMap, HashSet};

/// The set contains every start state, and no command leads out of it.
pub fn closed<M: Model>(m: &M, states: &[M::State]) -> Result<(), String> {
    let set: HashSet<&M::State> = states.iter().collect();
    for s in m.init() {
        if !set.contains(&s) {
            return Err(format!("start state {s:?} is missing"));
        }
    }
    let cmds = m.commands();
    for s in states {
        for c in &cmds {
            if let Some(t) = m.step(s, c) {
                if !set.contains(&t) {
                    return Err(format!("{c:?} leads from {s:?} to {t:?}, which is missing"));
                }
            }
        }
    }
    Ok(())
}

/// Closed, and the property holds in every state of the set.
pub fn invariant<M: Model>(m: &M, states: &[M::State], pred: &impl Fn(&M::State) -> bool) -> Result<(), String> {
    closed(m, states)?;
    match states.iter().find(|s| !pred(s)) {
        Some(s) => Err(format!("the property is broken in {s:?}")),
        None => Ok(()),
    }
}

/// As `invariant`, on several threads. Each state is checked on its own, so the list is only
/// split; every thread reads the same set.
pub fn invariant_par<M: Model + Sync>(m: &M, states: &[M::State], pred: &(impl Fn(&M::State) -> bool + Sync), threads: usize) -> Result<(), String>
where
    M::State: Sync,
    M::Cmd: Sync,
{
    let set: HashSet<&M::State> = states.iter().collect();
    for s in m.init() {
        if !set.contains(&s) {
            return Err(format!("start state {s:?} is missing"));
        }
    }
    let cmds = m.commands();
    let (set, cmds) = (&set, &cmds);
    let chunk = states.len().div_ceil(threads.max(1)).max(1);
    std::thread::scope(|sc| {
        let parts: Vec<_> = states
            .chunks(chunk)
            .map(|part| {
                sc.spawn(move || {
                    for s in part {
                        if !pred(s) {
                            return Err(format!("the property is broken in {s:?}"));
                        }
                        for c in cmds {
                            if let Some(t) = m.step(s, c) {
                                if !set.contains(&t) {
                                    return Err(format!("{c:?} leads from {s:?} to {t:?}, which is missing"));
                                }
                            }
                        }
                    }
                    Ok(())
                })
            })
            .collect();
        parts.into_iter().try_for_each(|h| h.join().unwrap())
    })
}

/// Closed, and the unwinding conditions hold, checked pair by pair within each group
/// of states that look the same to the observer.
pub fn separation<M: Domains>(m: &M, states: &[M::State]) -> Result<(), String> {
    closed(m, states)?;
    let cmds = m.commands();
    for u in m.domains() {
        let mut groups: HashMap<M::View, Vec<&M::State>> = HashMap::new();
        for s in states {
            groups.entry(m.view(s, u)).or_default().push(s);
        }
        for c in &cmds {
            let a = m.actor(c);
            let after = |s: &M::State| m.view(&m.step(s, c).unwrap_or_else(|| s.clone()), u);
            for group in groups.values() {
                for (k, s) in group.iter().enumerate() {
                    if !m.may_flow(a, u) && after(s) != m.view(s, u) {
                        return Err(format!("{c:?} by {a:?} changes what {u:?} sees in {s:?}"));
                    }
                    for t in &group[k + 1..] {
                        if m.view(s, a) == m.view(t, a) && after(s) != after(t) {
                            return Err(format!("{c:?} separates {s:?} and {t:?} for {u:?}"));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}
