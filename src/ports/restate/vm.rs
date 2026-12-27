use vstd::prelude::*;
use super::async_results_state::*;
use super::base::*;
use super::context::*;
use super::ephemeral_commands::*;
use super::errors::*;
use super::messages::*;
use super::resolve::*;
use super::run_state::*;
use crate::protocol::Restate::types::{mismatch, cancel_handle, cancel_id, Behavior, OutMsg, Opts, Arg, CmdTy, Value};
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// [port, T2] Upstream's variants own the parts of the state. Here they lie next to it, in `CoreVM`.
#[derive(Clone, Copy)]
pub enum State {
    WaitingStart,
    WaitingReplayEntries,
    Replaying,
    Processing,
    Closed,
}

/// `crate::State`: what the host sees of the state.
#[derive(Clone, Copy)]
pub enum VmState {
    WaitingPreFlight,
    Replaying,
    Processing,
    Closed,
}

pub open spec fn state_as(p: Phase) -> VmState {
    match p { Phase::Start | Phase::Loading(_) => VmState::WaitingPreFlight, Phase::Replay => VmState::Replaying, Phase::Live => VmState::Processing, Phase::Over => VmState::Closed }
}

pub struct TrackedInvocationId {
    pub handle: u32,
    pub invocation_id: Option<Octets>,
}

impl Model for TrackedInvocationId {
    type M = Child;
    open spec fn m(&self) -> Child { Child { handle: self.handle as nat, id: self.invocation_id.m() } }
}

impl TrackedInvocationId {
    pub fn is_resolved(&self) -> (r: bool)
        ensures r == (self.m().id is Some),
    {
        self.invocation_id.is_some()
    }
}

#[derive(Clone, Copy)]
pub enum ImplicitCancellationOption {
    Disabled,
    Enabled { cancel_children_calls: bool, cancel_children_one_way_calls: bool },
}

#[derive(Clone, Copy)]
pub enum JournalMismatchRetryBehavior {
    Pause,
    FailTerminally,
    FollowRetryPolicy,
}

/// [port, T8] Without `signal_delivery`: signals are always queued. Payload checks and `awaiting_on_policy` are in the context.
pub struct VMOptions {
    pub implicit_cancellation: ImplicitCancellationOption,
    pub journal_mismatch_retry_behavior: JournalMismatchRetryBehavior,
}

pub const V6: u32 = 6;
pub const V7: u32 = 7;
pub const V8: u32 = 8;
pub const V9: u32 = 9;

pub struct CoreVM {
    pub options: VMOptions,

    // State machine
    pub context: Context,
    pub last_transition: Result<State, Error>,

    // The parts of the state
    pub received_entries: u32,
    pub commands: Queue<RawMessage>,
    pub async_results: AsyncResultsState,
    pub eager_state: EagerState,
    pub run_state: RunState,
    pub ephemeral_commands: EphemeralCommands,
    pub processing_first_entry: bool,

    // Implicit cancellation tracking
    pub tracked_invocation_ids: List<TrackedInvocationId>,
}

/// An attempt of which only the state matters.
pub open spec fn probe(c: Core) -> Attempt { Attempt { core: c, ..new_attempt(0) } }

/// From the state `c`, with `out` written, the event `e` (or nothing) led to `y`.
pub open spec fn told(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, e: Option<Event>) -> bool {
    &&& y.wf() && y.opts() == o
    &&& match e {
            None => y.core() == c && y.out() == out,
            Some(e) => can(o, probe(c), e) && y.core() == core_after(o, c, e) && y.out() == out + outputs(o, probe(c), e),
        }
}

/// The code of a refusal: `why`, if the call itself is at fault; else 598 if the attempt is over, and 571 if it has not begun (source:
/// code, `vm/errors.rs`). `None`: there is nothing to refuse.
pub open spec fn refusal(c: Core, why: Option<nat>) -> Option<nat> {
    if why is Some { why } else if c.phase is Over { Some(598) } else if !runs_code(c) { Some(571) } else { None }
}

/// The call is refused, for the reason `why` or because the program does not run. That ends the attempt, if it was not over.
pub open spec fn refuses(c: Core, e: Option<Event>, why: Option<nat>) -> bool {
    match e {
        None => c.phase is Over,
        Some(Event::Raise { code, behavior, delay }) => !(c.phase is Over) && refusal(c, why) == Some(code) && behavior is Retry && delay is None,
        _ => false,
    }
}

pub open spec fn with_metadata(v: Option<Value>) -> bool { v matches Some(Value::Failure(f)) && f.metadata.len() > 0 }

/// Arguments that no command carries: an empty idempotency key, scope or limit key (source: code).
pub open spec fn void_args(ty: CmdTy, args: Seq<Arg>) -> bool {
    let empty = Arg::Opt(Some(Seq::<u8>::empty()));
    match ty {
        CmdTy::Call | CmdTy::OneWayCall => args[4] == empty || args[5] == empty || args[6] == empty,
        CmdTy::AttachInvocation | CmdTy::GetInvocationOutput => args.len() > 2 && args.last() == empty,
        _ => false,
    }
}

/// Arguments that no command carries in this version of the protocol: a scope or a limit key before version 7, a deployment before 9
/// (`ServiceProtocolVersion` in `protocol.proto`). The metadata of a failure, before 6, is in the payload.
pub open spec fn unfit_args(ver: nat, ty: CmdTy, args: Seq<Arg>) -> bool {
    let none = Arg::Opt(None);
    match ty {
        CmdTy::Call | CmdTy::OneWayCall => ver < 7 && (args[5] != none || args[6] != none) || ver < 9 && args[7] != Arg::Num(0),
        CmdTy::AttachInvocation | CmdTy::GetInvocationOutput => args.len() > 2 && ver < 7 && args.last() != none,
        _ => false,
    }
}

/// Why a call is refused for what it asks, whatever the journal holds. All others are compared with the journal, or written.
pub open spec fn bar(o: Opts, c: Core, ask: Ask) -> Option<nat> {
    match ask {
        // there is no input to give once the journal has been matched
        Ask::Input => if c.phase is Live { Some(571) } else { None },
        Ask::Issue { cmd, .. } =>
            if void_args(cmd.ty, cmd.args) { Some(500) }
            else if unfit_args(o.ver, cmd.ty, cmd.args) || o.ver < 6 && with_metadata(cmd.payload) { Some(573) }
            else if cmd.time > u64::MAX { Some(500) }
            else { None },
        _ => None,
    }
}

/// The error `x` as it is said to the runtime: from version 7 on, the options decide what it should do about a mismatch.
pub open spec fn rated(o: Opts, x: Error) -> (nat, Behavior, Option<nat>) { (x.m().0, if x.code == 570 && o.ver >= 7 { o.on_mismatch } else { x.m().1 }, x.m().2) }

/// The host's error `x`, as the attempt takes it. To ask for more than a retry needs version 7, and is refused before.
pub open spec fn taken_as(o: Opts, x: Error) -> (nat, Behavior, Option<nat>) {
    if o.ver < 7 && !(x.behavior.m() is Retry) { (573, Behavior::Retry, None) } else { rated(o, x) }
}

/// The host reports the error `x` of its own.
pub open spec fn reported(o: Opts, c: Core, x: Error, e: Option<Event>) -> bool {
    if c.phase is Over { e is None } else if o.ver < 7 && !(x.behavior.m() is Retry) { e == Some(Event::Raise { code: 573, behavior: Behavior::Retry, delay: None }) }
    else { e == Some(Event::Raise { code: x.m().0, behavior: x.m().1, delay: x.m().2 }) }
}

/// The error that was sent last.
pub open spec fn last_error(out: Seq<OutMsg>) -> Option<(nat, Behavior, Option<nat>)> {
    if out.len() > 0 { match out.last() { OutMsg::Error { code, behavior, delay } => Some((code, behavior, delay)), _ => None } } else { None }
}

/// An attempt that is over without an error has the room that it had: a call is refused for want of room only if there was none before the end.
pub open spec fn same_room(x: CoreVM, y: CoreVM) -> bool { y.phase() is Over && y.ending() is None ==> y.room() == x.room() }

/// An attempt ends once: with the error that it sends, if it sends one. It keeps its error.
pub open spec fn ends_once(x: CoreVM, y: CoreVM) -> bool {
    &&& x.ending() is Some ==> y.ending() == x.ending()
    &&& !(x.phase() is Over) && y.phase() is Over ==> y.out().len() > 0 && y.ending() == last_error(y.out())
    &&& same_room(x, y)
}

/// The caller is told how the attempt ended. A call fails only if the attempt is over, with the error that the attempt ended with; and no call
/// succeeds once there is one. After an end without an error a call fails for a reason of its own (`why`), or because the attempt is over.
pub open spec fn tells_end<T>(x: CoreVM, y: CoreVM, r: Result<T, Error>, why: Option<nat>) -> bool {
    &&& ends_once(x, y)
    &&& match r {
            Ok(_) => x.ending() is None && y.ending() is None,
            Err(e) => y.phase() is Over && y.ending() == Some(e.m())
                && (x.phase() is Over && x.ending() is None ==> e.m() == (refusal(x.core(), why)->Some_0, Behavior::Retry, None::<nat>)),
        }
}

/// The call `ask` was made. It succeeded (`ok`), or the attempt is over.
pub open spec fn asks(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, ask: Ask, lax: bool, ok: bool) -> bool {
    exists|e: Option<Event>| #[trigger] told(o, c, out, y, e) && ask_done(o, c, ask, lax, ok, e)
}

/// The same, with what the caller is told.
pub open spec fn made<T>(x: CoreVM, y: CoreVM, ask: Ask, lax: bool, r: Result<T, Error>) -> bool {
    tells_end(x, y, r, bar(x.opts(), x.core(), ask)) && asks(x.opts(), x.core(), x.out(), y, ask, lax, r is Ok)
}

pub open spec fn ask_done(o: Opts, c: Core, ask: Ask, lax: bool, ok: bool, e: Option<Event>) -> bool {
    if ok { bar(o, c, ask) is None && (e matches Some(Event::Ask { ask: a, lax: l, used: Some(_) }) && a == ask && l == lax) }
    else { refuses(c, e, bar(o, c, ask)) || bar(o, c, ask) is None && e == Some(Event::Ask { ask, lax, used: None }) }
}

impl CoreVM {
    pub open spec fn phase(&self) -> Phase {
        match self.last_transition {
            Err(_) => Phase::Over,
            Ok(State::WaitingStart) => Phase::Start,
            Ok(State::WaitingReplayEntries) => Phase::Loading((self.context.start_info->Some_0.entries_to_replay - self.received_entries) as nat),
            Ok(State::Replaying) => Phase::Replay,
            Ok(State::Processing) => Phase::Live,
            Ok(State::Closed) => Phase::Over,
        }
    }

    /// The error that ended the attempt, if one did.
    pub open spec fn ending(&self) -> Option<(nat, Behavior, Option<nat>)> { match self.last_transition { Err(e) => Some(e.m()), Ok(_) => None } }

    pub open spec fn parts(&self) -> Core {
        Core {
            phase: self.phase(),   // [code]
            replay: self.commands.m(),   // [code]
            queue: self.async_results.to_process.m(),   // [code]
            ready: self.async_results.ready.m(),   // [code]
            handles: self.async_results.handle_mapping.m(),   // [code]
            next_handle: self.async_results.next_notification_handle as nat,   // [code]
            next_cid: self.context.journal.completion_index as nat,   // [code]
            next_sid: self.context.journal.signal_index as nat,   // [code]
            children: self.tracked_invocation_ids.m(),   // [code]
            eager: self.eager_state.m(),   // [code]
            proposed: self.async_results.cached_run_completions.m(),   // [code]
            runs: self.run_state.0.m(),   // [code]
            reads: self.ephemeral_commands.commands.m(),   // [code]
            next_read: self.ephemeral_commands.last_completion_id as nat + 1,   // [code]
            input_closed: self.context.input_is_closed,   // [code]
            tried: match self.context.start_info { Some(s) if !(self.phase() is Live) || self.processing_first_entry => s.tries(), _ => untried() },   // [code]
        }
    }

    /// The state of the specification.
    pub open spec fn core(&self) -> Core { if self.phase() is Over { over(self.parts()) } else { self.parts() } }

    /// What it has written.
    pub open spec fn out(&self) -> Seq<OutMsg> { self.context.output.buffer.m() }

    pub open spec fn opts(&self) -> Opts {
        Opts {
            ver: self.context.negotiated_protocol_version as nat,
            implicit: self.options.implicit_cancellation is Enabled,
            cancel_calls: self.options.implicit_cancellation matches ImplicitCancellationOption::Enabled { cancel_children_calls: true, .. },
            cancel_sends: self.options.implicit_cancellation matches ImplicitCancellationOption::Enabled { cancel_children_one_way_calls: true, .. },
            lax: self.context.non_deterministic_checks_ignore_payload_equality,
            on_mismatch: match self.options.journal_mismatch_retry_behavior {
                JournalMismatchRetryBehavior::Pause => Behavior::Pause,
                JournalMismatchRetryBehavior::FailTerminally => Behavior::Fail,
                JournalMismatchRetryBehavior::FollowRetryPolicy => Behavior::Retry,
            },
            hints: self.context.awaiting_on_policy.m(),
        }
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.last_transition matches Ok(State::WaitingReplayEntries) ==> self.context.start_info is Some
                && self.received_entries < self.context.start_info->Some_0.entries_to_replay
        &&& self.context.output.is_closed <==> self.phase() is Over
        &&& full(self.async_results.ready.m())
        &&& self.async_results.next_notification_handle >= 17
        &&& !self.run_state.0.m().dom().contains(cancel_handle())
        &&& self.async_results.handle_mapping.m().dom().contains(cancel_handle()) && self.async_results.handle_mapping.m()[cancel_handle()] == cancel_id()
    }

    /// The counters have room for one more call.
    pub open spec fn room(&self) -> bool {
        &&& self.async_results.next_notification_handle < u32::MAX - 2 && self.context.journal.completion_index < u32::MAX - 2
        &&& self.context.journal.signal_index < u32::MAX && self.ephemeral_commands.last_completion_id < u32::MAX
    }

    // [port, T10]
    pub fn has_room(&self) -> (r: bool)
        ensures r == self.room(),
    {
        self.async_results.next_notification_handle < u32::MAX - 2 && self.context.journal.completion_index < u32::MAX - 2
            && self.context.journal.signal_index < u32::MAX && self.ephemeral_commands.last_completion_id < u32::MAX
    }

    // [port, T2, T6, T8]
    pub fn new(version: u32, options: VMOptions, ignore_payload_equality: bool, awaiting_on_policy: AwaitingOnPolicy) -> (r: CoreVM)
        ensures r.wf(), r.core() == fresh(), r.out() == Seq::<OutMsg>::empty(), r.opts().ver == version, r.opts().lax == ignore_payload_equality,
            r.options == options, r.room(), r.opts().hints == awaiting_on_policy.m(), r.ending() is None,
    {
        let r = CoreVM {
            options,
            context: Context {
                input_is_closed: false,
                output: Output::new(),
                start_info: None,
                journal: Journal::default(),
                non_deterministic_checks_ignore_payload_equality: ignore_payload_equality,
                negotiated_protocol_version: version,
                awaiting_on_policy,
            },
            last_transition: Ok(State::WaitingStart),
            received_entries: 0,
            commands: Queue::new(),
            async_results: AsyncResultsState::new(),
            eager_state: EagerState::default(),
            run_state: RunState(Table::new()),
            ephemeral_commands: EphemeralCommands::default(),
            processing_first_entry: false,
            tracked_invocation_ids: List(Vec::new()),
        };
        proof { assert(r.tracked_invocation_ids.m() =~= seq![]); }
        r
    }

    /// The error arm of `do_transition`: the state machine is in error, and says so unless it was closed.
    // [port, T1, T7, T8]
    pub fn fail(&mut self, e: Error) -> (r: Error)
        requires old(self).wf(),
        ensures
            self.wf(), self.opts() == old(self).opts(), self.core() == over(old(self).core()), r.code == e.code, self.context.journal == old(self).context.journal,
            self.async_results == old(self).async_results, self.ephemeral_commands == old(self).ephemeral_commands,
            r.m() == rated(old(self).opts(), e), self.ending() == Some(r.m()),
            self.out() == (if old(self).phase() is Over { old(self).out() } else {
                old(self).out() + seq![OutMsg::Error { code: r.m().0, behavior: r.m().1, delay: r.m().2 }] }),
    {
        let mut e = e;
        // If journal mismatch, apply error policy
        if e.code == codes::JOURNAL_MISMATCH && self.context.negotiated_protocol_version >= V7 {
            e.behavior = match self.options.journal_mismatch_retry_behavior {
                JournalMismatchRetryBehavior::Pause => ErrorBehavior::Pause,
                JournalMismatchRetryBehavior::FailTerminally => ErrorBehavior::Fail,
                JournalMismatchRetryBehavior::FollowRetryPolicy => ErrorBehavior::Retry,
            };
        }
        self.last_transition = Err(e.clone());
        // We write it out only if it wasn't closed before
        self.context.output.send(OutMessage::Error { code: e.code as u32, behavior: e.behavior, next_retry_delay: e.next_retry_delay });
        self.context.output.send_eof();
        proof { assert(self.out() =~= self.out()); }
        e
    }

    /// `do_transition(HitError(e))`, and every transition that ends in an error.
    // [port, T1, T2, T7]
    pub fn hit_error(&mut self, e: Error) -> (r: Error)
        requires old(self).wf(),
        ensures
            old(self).phase() is Over ==> told(old(self).opts(), old(self).core(), old(self).out(), *self, None),
            !(old(self).phase() is Over) ==> told(old(self).opts(), old(self).core(), old(self).out(), *self, Some(Event::Raise { code: e.m().0, behavior: e.m().1, delay: e.m().2 })),
            self.phase() is Over, ends_once(*old(self), *self), self.ending() == Some(r.m()), old(self).ending() is None ==> r.m() == rated(old(self).opts(), e),
            self.room() == old(self).room(),
    {
        match &self.last_transition {
            // The state machine is in error mode, we just propagate back the error
            Err(e) => return e.clone(),
            Ok(_) => {},
        }
        self.fail(e)
    }

    /// The arms of the transitions for a state in which the program does not run.
    // [port, T1]
    pub fn expect_running(&mut self) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures
            r is Ok <==> runs_code(old(self).core()),
            r is Ok ==> *self == *old(self),
            r is Err ==> tells_end(*old(self), *self, r, None) && refused_call(old(self).opts(), old(self).core(), old(self).out(), *self, None),
    {
        let e = match &self.last_transition {
            Err(e) => {
                proof { assert(told(old(self).opts(), old(self).core(), old(self).out(), *self, None)); }
                return Err(e.clone());
            },
            Ok(State::Replaying) | Ok(State::Processing) => return Ok(()),
            Ok(State::Closed) => closed(),
            Ok(_) => unexpected_state(),
        };
        let r = self.hit_error(e);
        Err(r)
    }

    // [port, T8]
    pub fn verify_feature_support(&mut self, minimum_required_protocol: u32) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures
            r is Ok <==> old(self).opts().ver >= minimum_required_protocol,
            r is Ok ==> *self == *old(self),
            r is Err ==> tells_end(*old(self), *self, r, Some(573)) && refused_call(old(self).opts(), old(self).core(), old(self).out(), *self, Some(573)),
    {
        if self.context.negotiated_protocol_version < minimum_required_protocol {
            let r = self.hit_error(unsupported_feature());
            return Err(r);
        }
        Ok(())
    }

    // [port, T6]
    pub fn verify_error_metadata_feature_support(&mut self, value: &NotificationResult) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures
            r is Err <==> old(self).opts().ver < 6 && with_metadata(Some(value.m())),
            r is Ok ==> *self == *old(self),
            r is Err ==> tells_end(*old(self), *self, r, Some(573)) && refused_call(old(self).opts(), old(self).core(), old(self).out(), *self, Some(573)),
    {
        if let NotificationResult::Failure(f) = value {
            if f.metadata.0.len() != 0 {
                self.verify_feature_support(V6)?;
            }
        }
        Ok(())
    }

    /// Tries to transition to Processing when the condition is met.
    // [port, T1, T2]
    pub fn try_transition_to_processing(&mut self)
        requires old(self).phase() is Replay,
        ensures
            self.phase() == (if old(self).commands.m().len() == 0 { Phase::Live } else { Phase::Replay }),
            self.processing_first_entry == (old(self).commands.m().len() == 0 || old(self).processing_first_entry),
            *self == (CoreVM { last_transition: self.last_transition, processing_first_entry: self.processing_first_entry, ..*old(self) }),
    {
        if self.commands.is_empty() {
            self.last_transition = Ok(State::Processing);
            self.processing_first_entry = true;
        }
    }

    // [port, T1, T2]
    pub fn is_processing(&self) -> (r: bool)
        ensures r == (self.phase() is Live),
    {
        matches!(&self.last_transition, Ok(State::Processing))
    }

    /// Whether the program can start. Once the attempt is over, the error it ended with.
    // [port, T1, T2]
    pub fn is_ready_to_execute(&self) -> (r: Result<bool, Error>)
        ensures
            !(self.phase() is Over) ==> r == Ok::<bool, Error>(runs_code(self.core())),
            self.phase() is Over ==> (r matches Err(e) && e.m() == (match self.ending() { Some(e) => e, None => (598nat, Behavior::Retry, None::<nat>) })),
    {
        match &self.last_transition {
            Ok(State::WaitingStart) | Ok(State::WaitingReplayEntries) => Ok(false),
            Ok(State::Processing) | Ok(State::Replaying) => Ok(true),
            Ok(State::Closed) => Err(closed()),
            Err(e) => Err(e.clone()),
        }
    }

    // [port, T1, T2]
    pub fn state(&self) -> (r: VmState)
        ensures r == state_as(self.phase()),
    {
        match &self.last_transition {
            Ok(State::WaitingStart) | Ok(State::WaitingReplayEntries) => VmState::WaitingPreFlight,
            Ok(State::Replaying) => VmState::Replaying,
            Ok(State::Processing) => VmState::Processing,
            Ok(State::Closed) | Err(_) => VmState::Closed,
        }
    }

    pub fn is_implicit_cancellation_enabled(&self) -> (r: bool)
        ensures r == self.opts().implicit,
    {
        matches!(self.options.implicit_cancellation, ImplicitCancellationOption::Enabled { .. })
    }

    // [port, T1, T2]
    pub fn _is_completed(&self, handle: u32) -> (r: bool)
        ensures r == (runs_code(self.core()) && !(state_of(self.core(), handle as nat) is Pending)),
    {
        match &self.last_transition {
            Ok(State::Replaying) | Ok(State::Processing) => self.async_results.is_handle_completed(handle, Ghost(self.parts())),
            _ => false,
        }
    }

    /// [fix F1] The program has not been told of a cancellation: it sees no result before it is.
    pub fn has_cancel_pending(&self) -> (r: bool)
        requires self.wf(),
        ensures r == (runs_code(self.core()) && cancelling(self.opts(), self.core())),
    {
        self.is_implicit_cancellation_enabled() && self._is_completed(CANCEL_NOTIFICATION_HANDLE)
    }
}

/// The host's error ended the attempt.
pub open spec fn reported_error(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, x: Error) -> bool {
    exists|e: Option<Event>| #[trigger] told(o, c, out, y, e) && reported(o, c, x, e)
}

/// The call was refused before it did anything.
pub open spec fn refused_call(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, why: Option<nat>) -> bool {
    exists|e: Option<Event>| #[trigger] told(o, c, out, y, e) && refuses(c, e, why)
}

} // verus!
