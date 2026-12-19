//! The exact separation check, as a model of two runs side by side.
//!
//! For an observer `u`, both runs start in the same state. Commands of domains that may
//! influence `u` run in both; commands of other domains run only in the first. If `u`
//! ever sees a difference between the two runs, the other domains influenced `u`:
//! a real leak, with the attack as the trace. This rule is right for policies where
//! `may_flow` is transitive; for intransitive policies, `IPair` below runs the second run on
//! the ipurge of the first run's commands instead. The ipurge rule accepts every flow relayed
//! along allowed steps, so it shows only that nothing bypasses the relay. If a relay is
//! untrusted and no owner may reach another by any path, use a transitive policy.
//!
//! Because the pair is itself a model, the same search and the same checker apply.

use crate::{Domains, Model};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Run {
    /// The command runs in both runs.
    Both,
    /// The command runs only in the first run.
    OnlyFirst,
}

pub struct Pair<'a, M: Domains> {
    pub m: &'a M,
    pub observer: M::Dom,
}

impl<M: Domains> Model for Pair<'_, M> {
    type State = (M::State, M::State);
    type Cmd = (Run, M::Cmd);

    fn init(&self) -> Vec<Self::State> {
        self.m.init().into_iter().map(|s| (s.clone(), s)).collect()
    }

    fn commands(&self) -> Vec<Self::Cmd> {
        self.m
            .commands()
            .into_iter()
            .map(|c| {
                let run = if self.m.may_flow(self.m.actor(&c), self.observer) { Run::Both } else { Run::OnlyFirst };
                (run, c)
            })
            .collect()
    }

    fn step(&self, (s, t): &Self::State, (run, c): &Self::Cmd) -> Option<Self::State> {
        match run {
            Run::OnlyFirst => self.m.step(s, c).map(|s2| (s2, t.clone())),
            Run::Both => match (self.m.step(s, c), self.m.step(t, c)) {
                (None, None) => None,
                (a, b) => Some((a.unwrap_or_else(|| s.clone()), b.unwrap_or_else(|| t.clone()))),
            },
        }
    }

    fn command_count(&self) -> u128 {
        self.m.command_count()
    }
}

impl<M: Domains> Pair<'_, M> {
    /// The property: the observer sees the same in both runs.
    pub fn same_view(&self, (s, t): &(M::State, M::State)) -> bool {
        self.m.view(s, self.observer) == self.m.view(t, self.observer)
    }
}

// ---- Intransitive policies ----

/// Whether a command runs in the second run (`Keep`) or only in the first (`Drop`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Keep,
    Drop,
}

/// The exact check for intransitive policies (Rushby's ipurge). For the observer `u`, a
/// command of domain `d` stays in the second run if `d` is `u`, or if `d` may influence the
/// domain of a later command that stays, or `u` itself. Otherwise it is dropped. Because this
/// depends on the commands that follow, the choice is guessed and checked forward:
///
/// * `dropped` holds the domains of dropped commands. A later command of a domain that one of
///   them may influence must be dropped too (else the dropped command would be a source).
/// * `owed` holds the domains of kept commands that may not influence `u` directly. Each needs
///   a later kept command of a domain it may influence; until then, the pair is not compared.
///
/// A state with nothing owed stands for a run and its ipurge, and there the observer must see
/// the same. Every run has exactly one sequence of choices that ends with nothing owed: its
/// ipurge. Domains are numbered by their place in `domains()` (at most 8).
pub struct IPair<'a, M: Domains> {
    pub m: &'a M,
    pub observer: M::Dom,
    doms: Vec<M::Dom>,
}

impl<'a, M: Domains> IPair<'a, M> {
    pub fn new(m: &'a M, observer: M::Dom) -> Self {
        let doms = m.domains();
        assert!(doms.len() <= 8, "at most 8 domains");
        IPair { m, observer, doms }
    }

    fn index(&self, d: M::Dom) -> usize {
        self.doms.iter().position(|x| *x == d).expect("unknown domain")
    }

    /// The domains (as a bit mask) that may influence `d`.
    fn sources_of(&self, d: M::Dom) -> u8 {
        self.doms.iter().enumerate().filter(|(_, x)| self.m.may_flow(**x, d)).fold(0, |a, (i, _)| a | 1 << i)
    }

    /// The property: where nothing is owed, the observer sees the same in both runs.
    pub fn same_view(&self, (s, t, _, owed): &(M::State, M::State, u8, u8)) -> bool {
        *owed != 0 || self.m.view(s, self.observer) == self.m.view(t, self.observer)
    }
}

impl<M: Domains> Model for IPair<'_, M> {
    /// Both runs, the dropped domains and the owed domains.
    type State = (M::State, M::State, u8, u8);
    type Cmd = (Choice, M::Cmd);

    fn init(&self) -> Vec<Self::State> {
        self.m.init().into_iter().map(|s| (s.clone(), s, 0, 0)).collect()
    }

    fn commands(&self) -> Vec<Self::Cmd> {
        let mut v = Vec::new();
        for c in self.m.commands() {
            v.push((Choice::Keep, c.clone()));
            if !self.m.may_flow(self.m.actor(&c), self.observer) {
                v.push((Choice::Drop, c));
            }
        }
        v
    }

    fn step(&self, (s, t, dropped, owed): &Self::State, (choice, c): &Self::Cmd) -> Option<Self::State> {
        let d = self.m.actor(c);
        let bit = 1u8 << self.index(d);
        // A dropped domain that may influence d forces this command to be dropped.
        let forced = dropped & self.sources_of(d) != 0;
        match choice {
            Choice::Drop => {
                let s2 = self.m.step(s, c)?;
                Some((s2, t.clone(), dropped | bit, *owed))
            }
            Choice::Keep => {
                if forced {
                    return None;
                }
                let (s2, t2) = match (self.m.step(s, c), self.m.step(t, c)) {
                    (None, None) => return None,
                    (a, b) => (a.unwrap_or_else(|| s.clone()), b.unwrap_or_else(|| t.clone())),
                };
                // This command pays what the domains that may influence d owed.
                let mut owed = owed & !self.sources_of(d);
                if !self.m.may_flow(d, self.observer) {
                    owed |= bit;
                }
                Some((s2, t2, *dropped, owed))
            }
        }
    }

    fn command_count(&self) -> u128 {
        2 * self.m.command_count()
    }
}

/// Is the policy intransitive: may a influence b and b influence c, but a not c?
pub fn intransitive<M: Domains>(m: &M) -> bool {
    let d = m.domains();
    d.iter().any(|a| d.iter().any(|b| d.iter().any(|c| m.may_flow(*a, *b) && m.may_flow(*b, *c) && !m.may_flow(*a, *c))))
}

// ---- Secret values ----

/// Two runs with the same commands, where the second run applies `vary` to each command (for
/// example, to give one domain's writes other values). The observers must see the same in both
/// runs: what they see does not depend on the values that `vary` changes.
pub struct Secrets<'a, M: Domains, F: Fn(&M::Cmd) -> M::Cmd + Sync> {
    pub m: &'a M,
    pub vary: F,
    pub observers: Vec<M::Dom>,
}

impl<M: Domains, F: Fn(&M::Cmd) -> M::Cmd + Sync> Secrets<'_, M, F> {
    pub fn same_views(&self, (s, t): &(M::State, M::State)) -> bool {
        self.observers.iter().all(|u| self.m.view(s, *u) == self.m.view(t, *u))
    }
}

impl<M: Domains, F: Fn(&M::Cmd) -> M::Cmd + Sync> Model for Secrets<'_, M, F> {
    type State = (M::State, M::State);
    type Cmd = M::Cmd;

    fn init(&self) -> Vec<Self::State> {
        self.m.init().into_iter().map(|s| (s.clone(), s)).collect()
    }

    fn commands(&self) -> Vec<M::Cmd> {
        self.m.commands()
    }

    fn step(&self, (s, t): &Self::State, c: &M::Cmd) -> Option<Self::State> {
        match (self.m.step(s, c), self.m.step(t, &(self.vary)(c))) {
            (None, None) => None,
            (a, b) => Some((a.unwrap_or_else(|| s.clone()), b.unwrap_or_else(|| t.clone()))),
        }
    }

    fn command_count(&self) -> u128 {
        self.m.command_count()
    }
}
