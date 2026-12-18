//! The intransitive check (ipurge) on a small model: A may influence N, N may influence B,
//! but A may not influence B directly.

use qedsweeper::{check_separation, check_separation_exact, Domains, Kind, Limits, Model};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum D {
    A,
    N,
    B,
}

#[derive(Clone, Copy, Debug)]
enum C {
    /// A sets its bit.
    ASet,
    /// N copies A's bit into its own, and its own into B's.
    NReadA,
    NWriteB,
    /// A writes B's bit directly (only in the broken model).
    AWriteB,
    /// B clears its bit.
    BClear,
}

/// State: A's bit, N's bit, B's bit.
struct Relay {
    direct: bool,
}

impl Model for Relay {
    type State = (u8, u8, u8);
    type Cmd = C;
    fn init(&self) -> Vec<Self::State> {
        vec![(0, 0, 0)]
    }
    fn commands(&self) -> Vec<C> {
        let mut v = vec![C::ASet, C::NReadA, C::NWriteB, C::BClear];
        if self.direct {
            v.push(C::AWriteB);
        }
        v
    }
    fn step(&self, &(a, n, b): &Self::State, c: &C) -> Option<Self::State> {
        Some(match c {
            C::ASet => (1, n, b),
            C::NReadA => (a, a, b),
            C::NWriteB => (a, n, n),
            C::AWriteB => (a, n, a),
            C::BClear => (a, n, 0),
        })
    }
}

impl Domains for Relay {
    type Dom = D;
    type View = u8;
    fn domains(&self) -> Vec<D> {
        vec![D::A, D::N, D::B]
    }
    fn actor(&self, c: &C) -> D {
        match c {
            C::ASet | C::AWriteB => D::A,
            C::NReadA | C::NWriteB => D::N,
            C::BClear => D::B,
        }
    }
    fn view(&self, &(a, n, b): &Self::State, d: D) -> u8 {
        match d {
            D::A => a,
            D::N => n,
            D::B => b,
        }
    }
    fn may_flow(&self, from: D, to: D) -> bool {
        from == to || matches!((from, to), (D::A, D::N) | (D::N, D::B))
    }
}

fn lim() -> Limits {
    Limits::default()
}

#[test]
fn relay_through_n_is_allowed() {
    let m = Relay { direct: false };
    assert!(qedsweeper::pair::intransitive(&m));
    let r = check_separation_exact(&m, true, &lim());
    assert_eq!(r.kind, Kind::Proven, "{}", r.detail);
    assert_eq!(check_separation(&m, &lim()).kind, Kind::Proven);
}

#[test]
fn the_transitive_rule_gives_a_false_attack() {
    // A's write reaches B only through N, which the policy allows; the transitive rule drops
    // A's command from the second run and so reports a difference.
    let r = check_separation_exact(&Relay { direct: false }, false, &lim());
    assert_eq!(r.kind, Kind::Refuted);
}

#[test]
fn a_direct_write_is_refuted() {
    let m = Relay { direct: true };
    let r = check_separation_exact(&m, true, &lim());
    assert_eq!(r.kind, Kind::Refuted, "{}", r.detail);
    assert!(r.trace.iter().any(|l| l.contains("AWriteB")), "{:?}", r.trace);
    assert_eq!(check_separation(&m, &lim()).kind, Kind::Refuted);
}
