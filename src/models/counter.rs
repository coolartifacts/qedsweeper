//! Trivial examples: counters.

use crate::Model;

pub const LIMIT: u8 = 200;

/// Counts up to LIMIT and stays there.
pub fn inc_saturating(x: u8) -> u8 {
    if x < LIMIT {
        x + 1
    } else {
        x
    }
}

/// Counts up and wraps around from 255 to 0.
pub fn inc_wrapping(x: u8) -> u8 {
    x.wrapping_add(1)
}

#[derive(Clone, Debug)]
pub enum Cmd {
    Inc,
    Reset,
}

/// An 8-bit counter with either increment function.
pub struct Counter {
    pub inc: fn(u8) -> u8,
}

impl Model for Counter {
    type State = u8;
    type Cmd = Cmd;
    fn init(&self) -> Vec<u8> {
        vec![0]
    }
    fn commands(&self) -> Vec<Cmd> {
        vec![Cmd::Inc, Cmd::Reset]
    }
    fn step(&self, s: &u8, c: &Cmd) -> Option<u8> {
        Some(match c {
            Cmd::Inc => (self.inc)(*s),
            Cmd::Reset => 0,
        })
    }
}

/// A 32-bit counter that stops one below the maximum. The property "it never passes
/// that point" is true, but has about four billion states.
pub struct Wide;

pub fn inc_wide(x: u32) -> u32 {
    if x < u32::MAX - 1 {
        x + 1
    } else {
        x
    }
}

impl Model for Wide {
    type State = u32;
    type Cmd = Cmd;
    fn init(&self) -> Vec<u32> {
        vec![0]
    }
    fn commands(&self) -> Vec<Cmd> {
        vec![Cmd::Inc, Cmd::Reset]
    }
    fn step(&self, s: &u32, c: &Cmd) -> Option<u32> {
        Some(match c {
            Cmd::Inc => inc_wide(*s),
            Cmd::Reset => 0,
        })
    }
}
