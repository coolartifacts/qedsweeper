//! qedsweeper: CPU prototype of the projection checker.
//!
//! A model is a finite state machine whose commands are ordinary Rust functions.
//! The search applies one command at a time to a whole batch of states: this inner
//! loop is the part meant to move to a GPU later. A separate, small checker then
//! confirms the result (the certificate), independently of the search.

pub mod abstraction;
pub mod cases;
pub mod certify;
pub mod explore;
pub mod model;
pub mod models;
pub mod packed;
#[cfg(feature = "gpu")]
pub mod gpu;
#[cfg(feature = "gpu")]
pub mod gpu_vmid;
pub mod isa;
pub mod pair;
pub mod props;
pub mod quiet;

pub use explore::{explore, Limits, Reach};
pub use model::{Domains, Model};
pub use props::{all_counterexamples, check_invariant, check_secret, check_separation, check_separation_exact, explore_until_break, group_breaks, Kind, Report};
