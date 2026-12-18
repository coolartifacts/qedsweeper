use std::fmt::Debug;
use std::hash::Hash;

/// A finite model: start states, a fixed set of commands (the modificators) and a step function.
///
/// `step` returns `None` when a command is not enabled in a state.
pub trait Model: Sync {
    type State: Clone + Eq + Hash + Debug + Send + Sync;
    type Cmd: Clone + Debug + Send + Sync;

    fn init(&self) -> Vec<Self::State>;
    fn commands(&self) -> Vec<Self::Cmd>;
    fn step(&self, s: &Self::State, c: &Self::Cmd) -> Option<Self::State>;

    /// Number of commands, so that the search can refuse a model before listing them.
    fn command_count(&self) -> u128 {
        self.commands().len() as u128
    }
}

/// A model with domains (pods, the scheduler, the driver VM, ...) for separation checks.
pub trait Domains: Model {
    type Dom: Copy + Eq + Hash + Debug + Send + Sync;
    type View: Clone + Eq + Hash + Debug + Send + Sync;

    fn domains(&self) -> Vec<Self::Dom>;
    /// The domain that issues a command.
    fn actor(&self, c: &Self::Cmd) -> Self::Dom;
    /// The projection: what a domain can see of a state.
    fn view(&self, s: &Self::State, d: Self::Dom) -> Self::View;
    /// The policy: may information flow from one domain to another? Must be reflexive.
    fn may_flow(&self, from: Self::Dom, to: Self::Dom) -> bool;
}
