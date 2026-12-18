//! The exact separation check, as a model of two runs side by side.
//!
//! For an observer `u`, both runs start in the same state. Commands of domains that may
//! influence `u` run in both; commands of other domains run only in the first. If `u`
//! ever sees a difference between the two runs, the other domains influenced `u`:
//! a real leak, with the attack as the trace. (For policies where `may_flow` is
//! transitive; intransitive policies would need a different rule.)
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
