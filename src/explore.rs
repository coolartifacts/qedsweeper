use crate::Model;
use std::collections::HashMap;
use std::fmt::Debug;

/// Limits of a search. A model that exceeds them is reported as undecided.
#[derive(Clone, Debug)]
pub struct Limits {
    pub max_states: usize,
    pub max_commands: u128,
    pub threads: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            max_states: 2_000_000,
            max_commands: 100_000,
            threads: std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1),
        }
    }
}

/// The states reached by a search, with the command that first reached each state.
pub struct Reach<S, C> {
    pub states: Vec<S>,
    /// For each state: the state it came from and the index of the command, or `None` for start states.
    pub parent: Vec<Option<(usize, usize)>>,
    pub cmds: Vec<C>,
    /// True if no new state can be reached: then `states` is the certificate.
    pub complete: bool,
    /// Why the search stopped early.
    pub stop: Option<String>,
    /// Number of batches, one per command and search level.
    pub batches: usize,
}

impl<S: Debug, C: Debug> Reach<S, C> {
    /// The sequence of commands that leads to state `i`, shortened if long.
    pub fn trace(&self, mut i: usize) -> Vec<String> {
        let mut out = Vec::new();
        loop {
            match self.parent[i] {
                Some((p, ci)) => {
                    out.push(format!("{:?}  ->  {:?}", self.cmds[ci], self.states[i]));
                    i = p;
                }
                None => {
                    out.push(format!("start  {:?}", self.states[i]));
                    break;
                }
            }
        }
        out.reverse();
        if out.len() > 12 {
            let n = out.len();
            let mut short: Vec<String> = out[..5].to_vec();
            short.push(format!("... {} more steps ...", n - 10));
            short.extend_from_slice(&out[n - 5..]);
            return short;
        }
        out
    }
}

/// Breadth-first search, grouped by command: each command is applied to the whole
/// frontier at once. That batch is the unit of work meant for a GPU.
pub fn explore<M: Model>(m: &M, lim: &Limits) -> Reach<M::State, M::Cmd> {
    let n = m.command_count();
    if n > lim.max_commands {
        return Reach {
            states: Vec::new(),
            parent: Vec::new(),
            cmds: Vec::new(),
            complete: false,
            stop: Some(format!("{n} commands, more than the limit of {}", lim.max_commands)),
            batches: 0,
        };
    }
    let cmds = m.commands();
    let mut index: HashMap<M::State, usize> = HashMap::new();
    let mut states: Vec<M::State> = Vec::new();
    let mut parent = Vec::new();
    let mut frontier = Vec::new();
    for s in m.init() {
        if !index.contains_key(&s) {
            index.insert(s.clone(), states.len());
            frontier.push(states.len());
            states.push(s);
            parent.push(None);
        }
    }
    let mut batches = 0;
    while !frontier.is_empty() {
        let mut next = Vec::new();
        for (ci, c) in cmds.iter().enumerate() {
            let results = apply_batch(m, c, &states, &frontier, lim.threads);
            batches += 1;
            for (k, r) in results.into_iter().enumerate() {
                let Some(t) = r else { continue };
                if index.contains_key(&t) {
                    continue;
                }
                if states.len() >= lim.max_states {
                    return Reach {
                        states,
                        parent,
                        cmds,
                        complete: false,
                        stop: Some(format!("more than the limit of {} states", lim.max_states)),
                        batches,
                    };
                }
                index.insert(t.clone(), states.len());
                next.push(states.len());
                parent.push(Some((frontier[k], ci)));
                states.push(t);
            }
        }
        frontier = next;
    }
    Reach { states, parent, cmds, complete: true, stop: None, batches }
}

/// Applies one command to many states. On the CPU the batch is split over threads;
/// on a GPU each state would get its own thread.
pub fn apply_batch<M: Model>(
    m: &M,
    c: &M::Cmd,
    states: &[M::State],
    idx: &[usize],
    threads: usize,
) -> Vec<Option<M::State>> {
    if threads <= 1 || idx.len() < 4096 {
        return idx.iter().map(|&i| m.step(&states[i], c)).collect();
    }
    let chunk = idx.len().div_ceil(threads);
    std::thread::scope(|sc| {
        let handles: Vec<_> = idx
            .chunks(chunk)
            .map(|part| sc.spawn(move || part.iter().map(|&i| m.step(&states[i], c)).collect::<Vec<_>>()))
            .collect();
        handles.into_iter().flat_map(|h| h.join().expect("worker thread")).collect()
    })
}
