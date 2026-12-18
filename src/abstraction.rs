//! Condition 1: the classes are right. Every value in a class must behave like the
//! class's representative. Here this is only tested, on boundary values and random
//! values; in the real method it is proven once per command.

use std::fmt::Debug;

/// Tests the classes: for each sample, the value and its class must give the same result.
pub fn class_test<V: Copy + Debug, K: Debug, R: PartialEq + Debug>(
    samples: &[V],
    class_of: impl Fn(V) -> K,
    concrete: impl Fn(V) -> R,
    on_class: impl Fn(&K) -> R,
) -> Result<usize, String> {
    for &v in samples {
        let k = class_of(v);
        let (a, b) = (concrete(v), on_class(&k));
        if a != b {
            return Err(format!("value {v:?} is in class {k:?}, which gives {b:?}, but the value gives {a:?}"));
        }
    }
    Ok(samples.len())
}

/// Samples: the values around each boundary, both ends of the range, and random values.
pub fn samples_u32(boundaries: &[u32], random: usize, seed: u64) -> Vec<u32> {
    let mut out = vec![0, 1, u32::MAX - 1, u32::MAX];
    for &b in boundaries {
        for d in 0..=2u32 {
            out.push(b.saturating_sub(d));
            out.push(b.saturating_add(d));
        }
    }
    let mut x = seed | 1;
    for _ in 0..random {
        // xorshift64
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        out.push(x as u32);
    }
    out.sort_unstable();
    out.dedup();
    out
}
