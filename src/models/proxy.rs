//! The proxy on pod I/O: messages are pseudonymized before the node VM sees them and restored
//! after it. What can the node VM still learn and pass on? See `docs/plans/dynamic-vms.md`.
//!
//! Domains: three owners X, Y and Z with one pod each, the untrusted node VM N, and the trusted
//! proxy P (part of the crypto component). Three owners, because a pod that works with N can
//! subtract its own messages: with two owners, the rest is always the other one.
//!
//! A pod writes a message into its own outbox, which holds one message. At each tick, P takes
//! the messages from all outboxes, encrypts them, replaces the sender by a pseudonym and hands
//! them to N as one batch. What N has not delivered by the next tick expires. N can deliver or
//! drop each message. On delivery P looks the pseudonym up in its table and puts the message
//! into the inbox of the owner it belongs to.
//!
//! Three versions:
//! 1. a fixed pseudonym for each pod;
//! 2. a fresh pseudonym for each message, in a random order within the batch;
//! 3. the same at a fixed rate: each pod has one message in every batch, a dummy if it sent none.
//!
//! Pseudonyms are only compared. A fixed one is represented by the owner it stands for. Fresh
//! ones all differ, so N sees nothing but that a message is there: a position in the batch.
//!
//! Assumed, not checked here: encryption hides the content, all messages have the same size, N
//! cannot guess a pseudonym, and P accepts each one once. A message that N makes up or sends
//! again therefore has no effect, and there is no command for it. Also left out: readable
//! addresses of outside networks, the access pattern of volumes, and time between ticks.

use crate::{Domains, Model};

pub const NOWN: usize = 3;

/// The orders in which P can put the owners' messages into a batch.
const ORDERS: [[u8; NOWN]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct St {
    /// Per owner: the message waiting in the outbox, and the last one received and not yet read.
    pub outbox: [Option<u8>; NOWN],
    pub inbox: [Option<u8>; NOWN],
    /// The batch N holds: owner and value (0 = dummy) of each message. N does not see these;
    /// together with the position they are P's table.
    pub batch: [Option<(u8, u8)>; NOWN],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cmd {
    /// Owner o puts a message with value v into its outbox (only if it is empty).
    Send(u8, u8),
    /// Owner o reads and clears its inbox.
    Read(u8),
    /// P hands a new batch to N, with the owners in this order.
    Tick([u8; NOWN]),
    /// N delivers or drops the message at a position of the batch.
    Deliver(u8),
    Drop(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Dom {
    X,
    Y,
    Z,
    N,
    P,
}

const OWNERS: [Dom; NOWN] = [Dom::X, Dom::Y, Dom::Z];

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum View {
    /// A pod: its outbox and its inbox.
    Pod(Option<u8>, Option<u8>),
    /// N, for each position: whether a message is there, with the owner if the pseudonym is fixed
    /// (N can follow it over time) and nothing more if it is fresh.
    Node([Option<Option<u8>>; NOWN]),
    /// P's schedule does not depend on what the pods do.
    Proxy,
}

#[derive(Clone, Copy, Debug)]
pub struct Proxy {
    /// A fresh pseudonym for each message; otherwise one for each pod.
    pub fresh: bool,
    /// P puts each batch in a random order; otherwise in the fixed order X, Y, Z.
    pub shuffle: bool,
    /// Each pod has a message in every batch, a dummy if it sent none.
    pub fixed_rate: bool,
    /// Number of different values a message can have (1 or 2).
    pub values: u8,
}

impl Proxy {
    /// Version 1.
    pub fn fixed_pseudonyms() -> Self {
        Proxy { fresh: false, shuffle: true, fixed_rate: false, values: 1 }
    }

    /// Version 2.
    pub fn fresh_pseudonyms() -> Self {
        Proxy { fresh: true, ..Self::fixed_pseudonyms() }
    }

    /// Version 3.
    pub fn fixed_rate() -> Self {
        // Two contents stand for all nonzero ones (isabelle/models/Proxy.thy, sep_any_sound).
        Proxy { fixed_rate: true, values: 2, ..Self::fresh_pseudonyms() }
    }

    /// For the secrecy check (with two values): the second run gives X's messages the other value.
    pub fn vary_x(c: &Cmd) -> Cmd {
        match *c {
            Cmd::Send(0, v) => Cmd::Send(0, 3 - v),
            c => c,
        }
    }
}

impl Model for Proxy {
    type State = St;
    type Cmd = Cmd;

    fn init(&self) -> Vec<St> {
        vec![St { outbox: [None; NOWN], inbox: [None; NOWN], batch: [None; NOWN] }]
    }

    fn commands(&self) -> Vec<Cmd> {
        let mut v = Vec::new();
        for o in 0..NOWN as u8 {
            for x in 1..=self.values {
                v.push(Cmd::Send(o, x));
            }
            v.push(Cmd::Read(o));
            v.push(Cmd::Deliver(o));
            v.push(Cmd::Drop(o));
        }
        let orders = if self.shuffle { &ORDERS[..] } else { &ORDERS[..1] };
        v.extend(orders.iter().map(|o| Cmd::Tick(*o)));
        v
    }

    fn step(&self, s0: &St, c: &Cmd) -> Option<St> {
        let mut s = s0.clone();
        match *c {
            Cmd::Send(o, v) => {
                let out = &mut s.outbox[o as usize];
                if out.is_some() {
                    return None;
                }
                *out = Some(v);
            }
            Cmd::Read(o) => {
                s.inbox[o as usize].take()?;
            }
            Cmd::Tick(order) => {
                s.batch = [None; NOWN];
                let mut n = 0;
                for o in order {
                    let v = match s.outbox[o as usize].take() {
                        Some(v) => v,
                        None if self.fixed_rate => 0,
                        None => continue,
                    };
                    s.batch[n] = Some((o, v));
                    n += 1;
                }
            }
            Cmd::Deliver(i) => {
                let (o, v) = s.batch[i as usize].take()?;
                // P restores the owner from its table and throws dummies away.
                if v != 0 {
                    s.inbox[o as usize] = Some(v);
                }
            }
            Cmd::Drop(i) => {
                s.batch[i as usize].take()?;
            }
        }
        Some(s)
    }
}

impl Domains for Proxy {
    type Dom = Dom;
    type View = View;

    fn domains(&self) -> Vec<Dom> {
        vec![Dom::X, Dom::Y, Dom::Z, Dom::N, Dom::P]
    }

    fn actor(&self, c: &Cmd) -> Dom {
        match *c {
            Cmd::Send(o, _) | Cmd::Read(o) => OWNERS[o as usize],
            Cmd::Tick(_) => Dom::P,
            Cmd::Deliver(_) | Cmd::Drop(_) => Dom::N,
        }
    }

    fn view(&self, s: &St, d: Dom) -> View {
        let pod = |o: usize| View::Pod(s.outbox[o], s.inbox[o]);
        match d {
            Dom::X => pod(0),
            Dom::Y => pod(1),
            Dom::Z => pod(2),
            Dom::N => View::Node(s.batch.map(|m| m.map(|(o, _)| if self.fresh { None } else { Some(o) }))),
            Dom::P => View::Proxy,
        }
    }

    /// Transitive, as in `dynvm.rs`: no owner may influence another owner or N. N may influence
    /// the pods (it can always drop messages), and P everyone.
    fn may_flow(&self, from: Dom, to: Dom) -> bool {
        from == to || from == Dom::P || (from == Dom::N && to != Dom::P)
    }
}

// ---- Who sent it? ----

/// Two runs with the same number of messages but other senders: whenever X or Z sends in one run, X
/// or Z sends in the other, chosen anew each time. N and Y, working together, must see the same
/// in both. If they do, they learn how many messages the others send in total, not who sent them.
///
/// P's order is random, so the second run may use another order that is just as likely: the one
/// that puts each message where its counterpart is in the first run. A fixed order is the same
/// in both runs. X and Z reading their inboxes is left out: it changes nothing that N or Y see.
pub struct Senders {
    pub m: Proxy,
}

#[derive(Clone, Copy, Debug)]
pub enum PairCmd {
    /// The same command in both runs.
    Same(Cmd),
    /// This owner sends in the first run, that owner in the second.
    Sends(u8, u8),
    /// A tick, with the order of the first run.
    Tick([u8; NOWN]),
}

impl Senders {
    pub fn same_views(&self, (s, t): &(St, St)) -> bool {
        [Dom::N, Dom::Y].iter().all(|d| self.m.view(s, *d) == self.m.view(t, *d))
    }
}

impl Model for Senders {
    type State = (St, St);
    type Cmd = PairCmd;

    fn init(&self) -> Vec<(St, St)> {
        self.m.init().into_iter().map(|s| (s.clone(), s)).collect()
    }

    fn commands(&self) -> Vec<PairCmd> {
        let mut v = Vec::new();
        for c in self.m.commands() {
            match c {
                Cmd::Tick(o) => v.push(PairCmd::Tick(o)),
                Cmd::Send(1, _) | Cmd::Read(1) | Cmd::Deliver(_) | Cmd::Drop(_) => v.push(PairCmd::Same(c)),
                Cmd::Send(..) | Cmd::Read(_) => {}
            }
        }
        for a in [0, 2] {
            for b in [0, 2] {
                v.push(PairCmd::Sends(a, b));
            }
        }
        v
    }

    fn step(&self, (s, t): &(St, St), c: &PairCmd) -> Option<(St, St)> {
        match *c {
            PairCmd::Same(c) => match (self.m.step(s, &c), self.m.step(t, &c)) {
                (None, None) => None,
                (a, b) => Some((a.unwrap_or_else(|| s.clone()), b.unwrap_or_else(|| t.clone()))),
            },
            // Both must succeed, so that the totals stay equal.
            PairCmd::Sends(a, b) => Some((self.m.step(s, &Cmd::Send(a, 1))?, self.m.step(t, &Cmd::Send(b, 1))?)),
            PairCmd::Tick(order) => {
                // The totals are equal, so if the senders differ, it is X in one run and Z in
                // the other: exchange their places.
                let differ = s.outbox[0].is_some() != t.outbox[0].is_some();
                let second = if self.m.shuffle && differ { order.map(|o| 2 - o) } else { order };
                Some((self.m.step(s, &Cmd::Tick(order))?, self.m.step(t, &Cmd::Tick(second))?))
            }
        }
    }
}
