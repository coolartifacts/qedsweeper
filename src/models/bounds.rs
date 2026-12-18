//! A single Rust function with a 32-bit index: values in classes.
//!
//! With one command per index value there are about four billion commands, too many to
//! check one by one. With the classes "in range" and "out of range" there are two.

use crate::quiet::run_quiet;
use crate::Model;

pub const LEN: usize = 8;
pub static BUF: [u8; LEN] = [10, 11, 12, 13, 14, 15, 16, 17];

// ---- The code under test. ----

pub fn read_checked(buf: &[u8; LEN], i: u32) -> Option<u8> {
    if (i as usize) < LEN {
        Some(buf[i as usize])
    } else {
        None
    }
}

/// Off by one: `<=` instead of `<`. Panics for i == LEN.
pub fn read_off_by_one(buf: &[u8; LEN], i: u32) -> Option<u8> {
    if (i as usize) <= LEN {
        Some(buf[i as usize])
    } else {
        None
    }
}

pub type ReadFn = fn(&[u8; LEN], u32) -> Option<u8>;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Outcome {
    Idle,
    Value,
    Rejected,
    Panicked,
}

pub fn outcome(read: ReadFn, i: u32) -> Outcome {
    match run_quiet(|| read(&BUF, i)) {
        Ok(Some(_)) => Outcome::Value,
        Ok(None) => Outcome::Rejected,
        Err(_) => Outcome::Panicked,
    }
}

// ---- Model 1: one command per index value. ----

pub struct Concrete {
    pub read: ReadFn,
}

impl Model for Concrete {
    type State = Outcome;
    type Cmd = u32;
    fn init(&self) -> Vec<Outcome> {
        vec![Outcome::Idle]
    }
    fn command_count(&self) -> u128 {
        u32::MAX as u128 + 1
    }
    fn commands(&self) -> Vec<u32> {
        (0..=u32::MAX).collect()
    }
    fn step(&self, _s: &Outcome, i: &u32) -> Option<Outcome> {
        Some(outcome(self.read, *i))
    }
}

// ---- Model 2: one command per class. ----

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Class {
    InRange,
    OutOfRange,
}

/// The right classes: exactly the values the function accepts.
pub fn class_exact(i: u32) -> Class {
    if (i as usize) < LEN {
        Class::InRange
    } else {
        Class::OutOfRange
    }
}

pub fn rep_exact(k: Class) -> u32 {
    match k {
        Class::InRange => 0,
        Class::OutOfRange => LEN as u32,
    }
}

/// Classes that are too coarse: LEN itself is put into "in range".
pub fn class_too_coarse(i: u32) -> Class {
    if (i as usize) <= LEN {
        Class::InRange
    } else {
        Class::OutOfRange
    }
}

pub fn rep_too_coarse(k: Class) -> u32 {
    match k {
        Class::InRange => 0,
        Class::OutOfRange => LEN as u32 + 1,
    }
}

pub struct Classes {
    pub read: ReadFn,
    pub class_of: fn(u32) -> Class,
    pub representative: fn(Class) -> u32,
}

impl Model for Classes {
    type State = Outcome;
    type Cmd = Class;
    fn init(&self) -> Vec<Outcome> {
        vec![Outcome::Idle]
    }
    fn commands(&self) -> Vec<Class> {
        vec![Class::InRange, Class::OutOfRange]
    }
    fn step(&self, _s: &Outcome, k: &Class) -> Option<Outcome> {
        Some(outcome(self.read, (self.representative)(*k)))
    }
}
