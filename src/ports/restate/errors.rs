//! [port, T8, T10] The errors of `vm/errors.rs` by their code. The texts, and the commands and notifications they name, are dropped.
use vstd::prelude::*;
use super::base::*;
use super::messages::ErrorBehavior;
use crate::protocol::Restate::types::Behavior;

verus! {

pub mod codes {
    use vstd::prelude::*;
    verus! {
    pub const INTERNAL: u16 = 500;
    pub const JOURNAL_MISMATCH: u16 = 570;
    pub const PROTOCOL_VIOLATION: u16 = 571;
    pub const UNSUPPORTED_FEATURE: u16 = 573;
    pub const CLOSED: u16 = 598;
    pub const SUSPENDED: u16 = 599;
    }
}

pub struct Error {
    pub code: u16,
    pub message: Octets,
    pub metadata: List<(Octets, Octets)>,
    pub next_retry_delay: Option<u64>,
    pub behavior: ErrorBehavior,
}

pub open spec fn plain(e: Error, code: u16) -> bool { e.m() == (code as nat, Behavior::Retry, None::<nat>) }

impl Error {
    /// What is said to the runtime: the code, what it should do, and in how many milliseconds.
    pub open spec fn m(&self) -> (nat, Behavior, Option<nat>) {
        (self.code as nat, self.behavior.m(), match self.next_retry_delay { Some(d) => Some(d as nat), None => None })
    }

    pub fn new(code: u16) -> (r: Error)
        ensures plain(r, code),
    {
        Error { code, message: Octets::empty(), metadata: List(Vec::new()), next_retry_delay: None, behavior: ErrorBehavior::Retry }
    }

    pub fn clone(&self) -> (r: Error)
        ensures r.code == self.code, r.behavior == self.behavior, r.next_retry_delay == self.next_retry_delay,
    {
        Error { code: self.code, message: self.message.dup(), metadata: self.metadata.dup(), next_retry_delay: self.next_retry_delay, behavior: self.behavior }
    }
}

pub fn unexpected_input_message() -> (r: Error) ensures plain(r, 571) { Error::new(codes::PROTOCOL_VIOLATION) }
pub fn known_entries_is_zero() -> (r: Error) ensures plain(r, 500) { Error::new(codes::INTERNAL) }
pub fn unexpected_entry_message() -> (r: Error) ensures plain(r, 571) { Error::new(codes::PROTOCOL_VIOLATION) }
pub fn input_closed_while_waiting_entries() -> (r: Error) ensures plain(r, 571) { Error::new(codes::PROTOCOL_VIOLATION) }
pub fn empty_idempotency_key() -> (r: Error) ensures plain(r, 500) { Error::new(codes::INTERNAL) }
pub fn empty_limit_key() -> (r: Error) ensures plain(r, 500) { Error::new(codes::INTERNAL) }
pub fn empty_scope() -> (r: Error) ensures plain(r, 500) { Error::new(codes::INTERNAL) }
/// [port, T10] not an error of upstream
pub fn out_of_room() -> (r: Error) ensures plain(r, 500) { Error::new(codes::INTERNAL) }
pub fn suspended() -> (r: Error) ensures plain(r, 599) { Error::new(codes::SUSPENDED) }
pub fn empty_get_eager_state() -> (r: Error) ensures plain(r, 571) { Error::new(codes::PROTOCOL_VIOLATION) }
pub fn empty_get_eager_state_keys() -> (r: Error) ensures plain(r, 571) { Error::new(codes::PROTOCOL_VIOLATION) }
pub fn empty_get_state_ephemeral_notification() -> (r: Error) ensures plain(r, 571) { Error::new(codes::PROTOCOL_VIOLATION) }
pub fn input_closed_while_waiting_ephemeral_notifications() -> (r: Error) ensures plain(r, 500) { Error::new(codes::INTERNAL) }
pub fn ephemeral_command_during_replay() -> (r: Error) ensures plain(r, 570) { Error::new(codes::JOURNAL_MISMATCH) }
/// `UnavailableEntryError`
pub fn unavailable_entry() -> (r: Error) ensures plain(r, 571) { Error::new(codes::PROTOCOL_VIOLATION) }
/// `UnexpectedStateError`
pub fn unexpected_state() -> (r: Error) ensures plain(r, 571) { Error::new(codes::PROTOCOL_VIOLATION) }
/// `ClosedError`
pub fn closed() -> (r: Error) ensures plain(r, 598) { Error::new(codes::CLOSED) }
/// `CommandTypeMismatchError`
pub fn command_type_mismatch() -> (r: Error) ensures plain(r, 570) { Error::new(codes::JOURNAL_MISMATCH) }
/// `CommandMismatchError`
pub fn command_mismatch() -> (r: Error) ensures plain(r, 570) { Error::new(codes::JOURNAL_MISMATCH) }
/// `UncompletedDoProgressDuringReplay`
pub fn uncompleted_do_progress_during_replay() -> (r: Error) ensures plain(r, 570) { Error::new(codes::JOURNAL_MISMATCH) }
/// `BadEagerStateKeyError`
pub fn bad_eager_state_key() -> (r: Error) ensures plain(r, 500) { Error::new(codes::INTERNAL) }
/// `UnsupportedFeatureForNegotiatedVersion`
pub fn unsupported_feature() -> (r: Error) ensures plain(r, 573) { Error::new(codes::UNSUPPORTED_FEATURE) }
/// `BadProposeRunCompletionAck`
pub fn bad_propose_run_completion_ack() -> (r: Error) ensures plain(r, 571) { Error::new(codes::PROTOCOL_VIOLATION) }
/// `EphemeralStateGetWithClosedInput`
pub fn ephemeral_state_get_with_closed_input() -> (r: Error) ensures plain(r, 500) { Error::new(codes::INTERNAL) }
/// `OutOfBoundsDuration`
pub fn out_of_bounds_duration() -> (r: Error) ensures plain(r, 500) { Error::new(codes::INTERNAL) }
/// `DecodingError`, but for `UnexpectedMessageType`
pub fn decoding_error() -> (r: Error) ensures plain(r, 500) { Error::new(codes::INTERNAL) }

} // verus!
