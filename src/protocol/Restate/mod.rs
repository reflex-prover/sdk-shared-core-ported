//! The Restate service invocation protocol, from the SDK's side (docs/ghost-log/restate/spec.md).
//!
//! One invocation is run by a sequence of attempts. The runtime keeps the journal: commands, which the SDK writes, and
//! notifications, which it delivers. An attempt first replays the journal it is given and then extends it.
//! - `types`: the messages;
//! - `core`: what one attempt holds, and what each message and each call does to it;
//! - `attempt`: the attempts of an invocation, with the history the property speaks of, and the actions;
//! - `point`: a replay is told what the live run was told (R2);
//! - `props`: the property (R1, R2, R3) as predicates of the history;
//! - `inv`, `step`: every action keeps it;
//! - `pair`, `blame`: two attempts at one journal;
//! - `runtime`, `hear`: the journal and the streams, and what an attempt knows of them;
//! - `system`: the runtime and the endpoints over a network;
//! - `outcome`: the property over a whole invocation;
//! - `proto`: the model as a ghost-log protocol, and its theorem;
//! - `example`: three attempts at one invocation, so that the statements above are about something.
pub mod types;
pub mod core;
pub mod attempt;
pub mod point;
pub mod props;
pub mod inv;
pub mod step;
pub mod pair;
pub mod blame;
pub mod runtime;
pub mod hear;
pub mod system;
pub mod outcome;
pub mod proto;
pub mod example;
