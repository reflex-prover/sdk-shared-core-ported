//! Runs (`transitions/journal.rs`), ephemeral reads (`transitions/ephemeral.rs`), taking results, and the end.
use vstd::prelude::*;
use super::async_results_state::*;
use super::base::*;
use super::calls::*;
use super::context::*;
use super::errors::*;
use super::journal::*;
use super::messages::*;
use super::resolve::*;
use super::run_state::*;
use super::vm::*;
use crate::protocol::Restate::types::{cancel_handle, cancel_id, mismatch, Behavior, Bytes, Cmd, CmdTy, NoteId, OutMsg, Opts, Value};
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub struct RunHandle {
    pub replayed: bool,
    pub handle: u32,
}

/// `attempt_duration` in milliseconds.
pub enum RunExitResult {
    Success(Octets),
    TerminalFailure(Failure),
    RetryableFailure { attempt_duration: u64, error: Error },
}

pub enum NextRetry {
    Retry(Option<u64>),
    Pause,
    FailAsTerminal,
}

/// [port, T6] `RetryPolicy`: its arithmetic on durations is the host's. It may decide anything, but the same for the same tries.
pub trait RetryPolicy {
    /// What it decides after so many tries.
    spec fn decides(&self, retry_info: EntryRetryInfo) -> NextRetry;

    /// Whether it may decide to pause.
    spec fn pauses(&self) -> bool;

    // [port, T6]
    fn next_retry(&self, retry_info: EntryRetryInfo) -> (r: NextRetry)
        ensures r == self.decides(retry_info);

    // [port, T6]
    fn should_pause_on_max_attempts(&self) -> (r: bool)
        ensures r == self.pauses();
}

/// What the closure's outcome says of the value proposed.
pub open spec fn outcome_of(x: RunExitResult, v: Value) -> bool {
    match x {
        RunExitResult::Success(s) => v == Value::Bytes(s.m()),
        RunExitResult::TerminalFailure(f) => v == Value::Failure(f.m()),
        RunExitResult::RetryableFailure { error, .. } => v == Value::Failure(crate::protocol::Restate::types::Failure {
            code: error.code as nat, message: error.message.m(), metadata: error.metadata.m() }),
    }
}

pub open spec fn failure_metadata(x: RunExitResult) -> bool {
    match x {
        RunExitResult::Success(_) => false,
        RunExitResult::TerminalFailure(f) => f.metadata.m().len() > 0,
        RunExitResult::RetryableFailure { error, .. } => error.metadata.m().len() > 0,
    }
}

/// The run `h` executes.
pub open spec fn executes(c: Core, h: nat) -> bool { c.runs.dom().contains(h) && c.runs[h] && c.handles.dom().contains(h) && c.handles[h] is Completion }

/// Why the outcome of a closure is refused: the version lacks what it asks for, the metadata of a failure (6) or a pause (7); or no run with this
/// handle executes.
pub open spec fn propose_bar(o: Opts, c: Core, h: nat, x: RunExitResult, pauses: bool) -> Option<nat> {
    if o.ver < 6 && failure_metadata(x) || o.ver < 7 && pauses { Some(573) } else if c.phase is Live && !executes(c, h) { Some(571) } else { None }
}

pub open spec fn at_most(n: nat, max: nat) -> nat { if n < max { n } else { max } }

/// The tries that the policy is asked about: those of the entry that comes next, if the attempt has not added one, and the one that has just
/// failed, which took `spent` milliseconds. The time since the last entry counts only if there were tries (source: code).
pub open spec fn tries_with(c: Core, spent: u64) -> EntryRetryInfo {
    EntryRetryInfo {
        retry_count: at_most(c.tried.count + 1, u32::MAX as nat) as u32,
        retry_loop_duration: at_most((if c.tried.count == 0 { 0nat } else { c.tried.time }) + spent as nat, u64::MAX as nat) as u64,
    }
}

/// What becomes of the outcome of the run `h`: it is proposed; or the attempt ends, to be tried again or paused, as the policy decides.
pub open spec fn settles_run<P: RetryPolicy>(c: Core, h: nat, x: RunExitResult, p: P, ok: bool, e: Option<Event>) -> bool {
    let proposed = ok && (e matches Some(Event::Propose { handle, value }) && handle == h && outcome_of(x, value));
    match x {
        RunExitResult::RetryableFailure { error, attempt_duration } => match p.decides(tries_with(c, attempt_duration)) {
            NextRetry::Retry(d) => !ok && e == Some(Event::Raise { code: error.m().0, behavior: error.m().1, delay: match d { Some(d) => Some(d as nat), None => None } }),
            NextRetry::Pause => !ok && e == Some(Event::Raise { code: error.m().0, behavior: Behavior::Pause, delay: error.m().2 }),
            NextRetry::FailAsTerminal => proposed,
        },
        _ => proposed,
    }
}

/// The outcome of a closure is handed in: it is refused, ignored because the attempt is not live, or settles the run. `clean`: the attempt has no error.
pub open spec fn proposed_it<P: RetryPolicy>(o: Opts, c: Core, h: nat, x: RunExitResult, p: P, clean: bool, ok: bool, e: Option<Event>) -> bool {
    let why = propose_bar(o, c, h, x, p.pauses());
    if why is Some { !ok && refuses(c, e, why) } else if !(c.phase is Live) { e is None && ok == clean } else { settles_run(c, h, x, p, ok, e) }
}

/// An ephemeral read that ends the attempt: a replay has no place for it, and with the input closed the runtime cannot answer.
pub open spec fn read_ends(c: Core, key: Bytes) -> bool { c.phase is Replay || known_value(c.eager, key) is None && c.input_closed }

/// Ephemeral reads need version 8.
pub open spec fn read_bar(o: Opts) -> Option<nat> { if o.ver < 8 { Some(573) } else { None } }

pub open spec fn read_done(c: Core, key: Bytes, why: Option<nat>, ok: bool, e: Option<Event>) -> bool {
    if why is None && runs_code(c) { e == Some(Event::Read(key)) && ok == !read_ends(c, key) } else { !ok && refuses(c, e, why) }
}

/// Their answers are taken by a live attempt only.
pub open spec fn take_bar(c: Core) -> Option<nat> { if c.phase is Replay { Some(571) } else { None } }

/// The program ended the invocation. After an end without an error (`clean`) it may do so again.
pub open spec fn stopped(c: Core, clean: bool, ok: bool, e: Option<Event>) -> bool {
    if runs_code(c) { e == Some(Event::Stop) && ok == (c.phase is Live) } else if c.phase is Over { e is None && ok == clean } else { !ok && refuses(c, e, None) }
}

pub open spec fn proposal(h: nat, v: Value) -> Option<Event> { Some(Event::Propose { handle: h, value: v }) }

pub open spec fn proposes<P: RetryPolicy>(x: CoreVM, y: CoreVM, h: nat, v: RunExitResult, p: P, ok: bool) -> bool {
    exists|e: Option<Event>| #[trigger] told(x.opts(), x.core(), x.out(), y, e) && proposed_it(x.opts(), x.core(), h, v, p, x.ending() is None, ok, e)
}

impl CoreVM {
    // [port, T1, T2, T6, T7, T8]
    pub fn sys_run(&mut self, name: Octets) -> (r: Result<RunHandle, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::Run, name.m(), seq![], None, 0), false, r),
            r matches Ok(h) ==> h.handle == old(self).core().next_handle && h.replayed == has_note(old(self).core(), NoteId::Completion(old(self).core().next_cid)),
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let result_completion_id = self.context.journal.next_completion_notification_id();
        let mut completion_ids = Vec::new();
        completion_ids.push(result_completion_id);
        proof { lemma_numbered(c.next_cid); }
        let expected = CommandMessage::Run(RunCommandMessage { name, result_completion_id });
        let ghost cmd = asked(expected.cmd());
        let ghost ask = Ask::Issue { cmd, count: 1 };

        let handles = self.completable_entry(expected, completion_ids, false, Ghost(c))?;
        let handle = handles[0];
        let ghost y = *self;
        let ghost used = choose|used: Cmd| #[trigger] answers(o, c, ask, false, used) && y.wf() && y.opts() == o && y.core() == plain_issued(o, c, ask, used)
            && y.out() == out + issued_out(c, used) && used.ty == cmd.ty;

        let notification_id = NotificationId::CompletionId(result_completion_id);
        let mut needs_execution = true;
        if self.async_results.non_deterministic_find_id(&notification_id, Ghost(self.parts())) {
            needs_execution = false;
        }
        proof { assert(has_note(y.parts(), notification_id.m()) == has_note(c, notification_id.m())); }
        if needs_execution {
            self.run_state.insert_run_to_execute(handle);
        }
        proof {
            assert(self.core() == issued(o, c, ask, used));
            assert(told(o, c, out, *self, Some(Event::Ask { ask, lax: false, used: Some(used) })));
        }

        Ok(RunHandle { replayed: !needs_execution, handle })
    }

    // [port, T1, T8]
    pub fn propose_run_completion<P: RetryPolicy>(&mut self, notification_handle: u32, value: RunExitResult, retry_policy: &P) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures
            tells_end(*old(self), *self, r, propose_bar(old(self).opts(), old(self).core(), notification_handle as nat, value, retry_policy.pauses())),
            proposes(*old(self), *self, notification_handle as nat, value, *retry_policy, r is Ok),
    {
        hide(settles_run);
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let ghost (x, v, h) = (*self, value, notification_handle as nat);
        let has_metadata = match &value {
            RunExitResult::TerminalFailure(f) => f.metadata.0.len() != 0,
            RunExitResult::RetryableFailure { error, .. } => error.metadata.0.len() != 0,
            RunExitResult::Success(_) => false,
        };
        if has_metadata {
            self.verify_feature_support(V6)?;
        }
        if retry_policy.should_pause_on_max_attempts() {
            self.verify_feature_support(V7)?;
        }

        match &self.last_transition {
            Err(e) => { proof { assert(told(o, c, out, *self, None)); } return Err(e.clone()); },
            Ok(State::Processing) => {},
            Ok(_) => { proof { assert(told(o, c, out, *self, None)); } return Ok(()); },
        }
        // [port, T10] a handle that is no run that executes: upstream panics, or removes a run that did not start
        let result_completion_id = match self.async_results.handle_mapping.get(&notification_handle) {
            Some(NotificationId::CompletionId(cid)) => *cid,
            _ => { let e = self.hit_error(unexpected_state()); return Err(e); },
        };
        if !self.run_state.is_executing(notification_handle) { let e = self.hit_error(unexpected_state()); return Err(e); }
        proof { assert(executes(c, h)); }
        self.settle(notification_handle, result_completion_id, value, retry_policy)
    }

    /// The rest of `propose_run_completion`: the run executes, and its outcome may be proposed.
    #[verifier::spinoff_prover]
    // [port, T1, T8]
    fn settle<P: RetryPolicy>(&mut self, notification_handle: u32, result_completion_id: u32, value: RunExitResult, retry_policy: &P) -> (r: Result<(), Error>)
        requires
            old(self).wf(), old(self).core().phase is Live, executes(old(self).core(), notification_handle as nat),
            old(self).core().handles[notification_handle as nat] == NoteId::Completion(result_completion_id as nat),
        ensures
            tells_end(*old(self), *self, r, None),
            exists|e: Option<Event>| #[trigger] told(old(self).opts(), old(self).core(), old(self).out(), *self, e)
                && settles_run(old(self).core(), notification_handle as nat, value, *retry_policy, r is Ok, e),
    {
        hide(settles_run);
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let ghost (v, h) = (value, notification_handle as nat);
        let value = match self.resolve_run_exit(value, retry_policy, Ghost(c)) {
            Ok(value) => value,
            Err(e) => {
                let ghost ev = Some(Event::Raise { code: e.m().0, behavior: e.m().1, delay: e.m().2 });
                let e = self.hit_error(e);
                proof { assert(told(o, c, out, *self, ev)); assert(settles_run(c, h, v, *retry_policy, false, ev)); }
                return Err(e);
            },
        };
        self.run_state.notify_execution_completed(notification_handle);
        let ghost ev = proposal(h, value.m());
        self.send_proposal(notification_handle, result_completion_id, value, Ghost(c));
        proof { assert(told(o, c, out, *self, ev)); assert(settles_run(c, h, v, *retry_policy, true, ev)); }
        Ok(())
    }

    /// What `ProposeRunCompletion` makes of the closure's outcome: a value to propose, or an error that ends the attempt.
    // [port, T7]
    fn resolve_run_exit<P: RetryPolicy>(&self, run_exit_result: RunExitResult, retry_policy: &P, Ghost(c): Ghost<Core>) -> (r: Result<NotificationResult, Error>)
        requires self.core() == c, c.phase is Live,
        ensures
            r matches Ok(v) ==> v.m() is Bytes || v.m() is Failure,
            r matches Ok(v) ==> forall|h: nat| settles_run(c, h, run_exit_result, *retry_policy, true, #[trigger] proposal(h, v.m())),
            r matches Err(e) ==> forall|h: nat| #[trigger] settles_run(c, h, run_exit_result, *retry_policy, false, Some(Event::Raise { code: e.m().0, behavior: e.m().1, delay: e.m().2 })),
    {
        match run_exit_result {
            RunExitResult::Success(s) => Ok(NotificationResult::Value(s)),
            RunExitResult::TerminalFailure(f) => Ok(NotificationResult::Failure(f)),
            RunExitResult::RetryableFailure { error, attempt_duration } => {
                let mut error = error;
                let mut retry_info = if self.processing_first_entry {
                    self.context.infer_entry_retry_info()
                } else {
                    EntryRetryInfo { retry_count: 0, retry_loop_duration: 0 }
                };
                retry_info.retry_count = if retry_info.retry_count == u32::MAX { u32::MAX } else { retry_info.retry_count + 1 };
                retry_info.retry_loop_duration = if retry_info.retry_loop_duration > u64::MAX - attempt_duration { u64::MAX } else { retry_info.retry_loop_duration + attempt_duration };

                proof { assert(retry_info == tries_with(c, attempt_duration)); }
                match retry_policy.next_retry(retry_info) {
                    NextRetry::Retry(next_retry_interval) => {
                        error.next_retry_delay = next_retry_interval;
                        // We need to retry!
                        Err(error)
                    },
                    NextRetry::Pause => {
                        error.behavior = ErrorBehavior::Pause;
                        // Returning error here with should_pause.
                        Err(error)
                    },
                    NextRetry::FailAsTerminal => {
                        // We don't retry, but convert the retryable error to actual error,
                        // carrying over code, message and metadata of the last attempt.
                        Ok(NotificationResult::Failure(Failure { code: error.code as u32, message: error.message, metadata: error.metadata }))
                    },
                }
            },
        }
    }

    /// The end of `ProposeRunCompletion`: the value goes out. `c` is the state before the run was removed.
    // [port, T2, T7]
    fn send_proposal(&mut self, notification_handle: u32, result_completion_id: u32, value: NotificationResult, Ghost(c): Ghost<Core>)
        requires
            old(self).wf(), c.phase is Live, old(self).core() == (Core { runs: c.runs.remove(notification_handle as nat), ..c }),
            c.runs.dom().contains(notification_handle as nat) && c.runs[notification_handle as nat], c.handles.dom().contains(notification_handle as nat),
            c.handles[notification_handle as nat] == NoteId::Completion(result_completion_id as nat), value.m() is Bytes || value.m() is Failure,
        ensures told(old(self).opts(), c, old(self).out(), *self, Some(Event::Propose { handle: notification_handle as nat, value: value.m() })),
    {
        let ghost (o, out, v) = (self.opts(), self.out(), value.m());
        if self.context.negotiated_protocol_version >= V7 {
            // Protocol >= 7 we send through the propose run completion message and wait only for the ack back
            self.async_results.cache_run_completion(result_completion_id, value.dup());
            self.context.output.send(OutMessage::ProposeRunCompletion { result_completion_id, result: value, requested_ack: true });
        } else {
            // Protocol <= 6 we just send through the propose run completion message and wait for the whole notification back
            self.context.output.send(OutMessage::ProposeRunCompletion { result_completion_id, result: value, requested_ack: false });
        }
        proof { assert(self.out() =~= out + outputs(o, probe(c), Event::Propose { handle: notification_handle as nat, value: v })); }
    }

    // [port, T1, T2, T6, T7]
    pub fn ephemeral_state_get(&mut self, key: Octets) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures tells_end(*old(self), *self, r, read_bar(old(self).opts())),
            r matches Ok(i) ==> i == old(self).core().next_read,
            exists|e: Option<Event>| #[trigger] told(old(self).opts(), old(self).core(), old(self).out(), *self, e)
                && read_done(old(self).core(), key.m(), read_bar(old(self).opts()), r is Ok, e),
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let ghost read = Some(Event::Read(key.m()));
        self.verify_feature_support(V8)?;
        self.expect_running()?;
        if !self.is_processing() {
            let e = self.fail(ephemeral_command_during_replay());
            proof { assert(self.out() =~= out + error(o, 570)); assert(told(o, c, out, *self, read)); }
            return Err(e);
        }
        match self.eager_state.get(&key) {
            EagerGetState::Value(v) => {
                let completion_id = self.ephemeral_commands.next_completion_id();
                self.ephemeral_commands.register_ready(completion_id, NotificationResult::Value(v));
                proof { assert(out + Seq::<OutMsg>::empty() =~= out); assert(told(o, c, out, *self, read)); }
                Ok(completion_id)
            },
            EagerGetState::Empty => {
                let completion_id = self.ephemeral_commands.next_completion_id();
                self.ephemeral_commands.register_ready(completion_id, NotificationResult::Void);
                proof { assert(out + Seq::<OutMsg>::empty() =~= out); assert(told(o, c, out, *self, read)); }
                Ok(completion_id)
            },
            EagerGetState::Unknown => {
                if self.context.input_is_closed {
                    // The runtime can't answer anymore.
                    let e = self.fail(ephemeral_state_get_with_closed_input());
                    proof { assert(self.out() =~= out + error(o, 500)); assert(told(o, c, out, *self, read)); }
                    return Err(e);
                }
                let completion_id = self.ephemeral_commands.next_completion_id();
                self.ephemeral_commands.register_in_flight(completion_id);
                self.context.output.send(OutMessage::GetStateEphemeralCommand { ephemeral_completion_id: completion_id, key });
                proof { assert(self.out() =~= out + outputs(o, probe(c), Event::Read(key.m()))); assert(told(o, c, out, *self, read)); }
                Ok(completion_id)
            },
        }
    }

    // [port, T1, T7]
    pub fn take_ephemeral_notification(&mut self, completion_id: u32) -> (r: Result<Option<NotificationResult>, Error>)
        requires old(self).wf(),
        ensures tells_end(*old(self), *self, r, take_bar(old(self).core())),
            r matches Ok(v) ==> old(self).core().phase is Live && told(old(self).opts(), old(self).core(), old(self).out(), *self, Some(Event::TakeRead(completion_id as nat)))
                && v.m() == (if old(self).core().reads.dom().contains(completion_id as nat) { old(self).core().reads[completion_id as nat] } else { None }),
            r is Err ==> !(old(self).core().phase is Live) && refused_call(old(self).opts(), old(self).core(), old(self).out(), *self, take_bar(old(self).core())),
    {
        let ghost out = self.out();
        self.expect_running()?;
        if !self.is_processing() {
            let e = self.hit_error(unexpected_state());
            return Err(e);
        }
        let value = self.ephemeral_commands.take_notification(completion_id);
        proof { assert(out + Seq::<OutMsg>::empty() =~= out); }
        Ok(value)
    }

    /// The program ends the invocation.
    // [port, T1, T2, T7]
    pub fn sys_end(&mut self) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures tells_end(*old(self), *self, r, None),
            exists|e: Option<Event>| #[trigger] told(old(self).opts(), old(self).core(), old(self).out(), *self, e) && stopped(old(self).core(), old(self).ending() is None, r is Ok, e),
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        if matches!(&self.last_transition, Ok(State::Closed)) {
            // Tolerate the case where the state machine is already ended/suspended
            proof { assert(told(o, c, out, *self, None)); }
            return Ok(());
        }
        self.expect_running()?;
        if self.is_processing() {
            self.context.output.send(OutMessage::End);
            self.context.output.send_eof();
            self.last_transition = Ok(State::Closed);
            proof { assert(self.out() =~= out + outputs(o, probe(c), Event::Stop)); assert(told(o, c, out, *self, Some(Event::Stop))); }
            return Ok(());
        }
        // [fix F2] the code ends before the journal does: it diverged
        let e = if self.commands.is_empty() { unexpected_state() } else { command_type_mismatch() };
        let e = self.fail(e);
        proof { assert(self.out() =~= out + outputs(o, probe(c), Event::Stop)); assert(told(o, c, out, *self, Some(Event::Stop))); }
        Err(e)
    }

    /// The host ends the attempt with an error of its own.
    // [port, T1, T8]
    pub fn notify_error(&mut self, error: Error)
        requires old(self).wf(),
        ensures reported_error(old(self).opts(), old(self).core(), old(self).out(), *self, error),
            ends_once(*old(self), *self), old(self).ending() is None ==> self.ending() == Some(taken_as(old(self).opts(), error)),
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        if !matches!(error.behavior, ErrorBehavior::Retry) {
            if self.verify_feature_support(V7).is_err() {
                proof { let e = choose|e: Option<Event>| #[trigger] told(o, c, out, *self, e) && refuses(c, e, Some(573)); assert(told(o, c, out, *self, e)); }
                return;
            }
        }
        self.hit_error(error);
        proof {
            if c.phase is Over { assert(told(o, c, out, *self, None)); }
            else { assert(told(o, c, out, *self, Some(Event::Raise { code: error.m().0, behavior: error.m().1, delay: error.m().2 }))); }
        }
    }

    pub fn is_completed(&self, handle: u32) -> (r: bool)
        requires self.wf(),
        ensures
            r == (runs_code(self.core()) && offer(self.opts(), self.core(), handle as nat) is Some),
            runs_code(self.core()) ==> told(self.opts(), self.core(), self.out(), *self, Some(Event::Peek(handle as nat))),
    {
        proof { assert(self.out() + Seq::<OutMsg>::empty() =~= self.out()); }
        // [fix F1]
        !self.has_cancel_pending() && self._is_completed(handle)
    }

    // [port, T1, T7]
    pub fn take_notification(&mut self, handle: u32) -> (r: Result<Option<NotificationResult>, Error>)
        requires old(self).wf(),
        ensures tells_end(*old(self), *self, r, None),
            runs_code(old(self).core()) ==> told(old(self).opts(), old(self).core(), old(self).out(), *self, Some(Event::Take(handle as nat))),
            !runs_code(old(self).core()) ==> r is Err && refused_call(old(self).opts(), old(self).core(), old(self).out(), *self, None),
            r matches Ok(v) ==> v.m() == offer(old(self).opts(), old(self).core(), handle as nat),
            runs_code(old(self).core()) ==> r is Err == (offer(old(self).opts(), old(self).core(), handle as nat) is Some
                && take_fails(old(self).opts(), old(self).core(), handle as nat)),
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let ghost h = handle as nat;
        self.expect_running()?;
        proof { assert(out + Seq::<OutMsg>::empty() =~= out); }
        // [fix F1]
        if self.has_cancel_pending() {
            return Ok(None);
        }
        let value = match self.async_results.take_handle(handle, Ghost(c)) {
            Some(value) => value,
            None => return Ok(None),
        };
        proof { assert(self.core() == take(c, h)); }
        if self.is_implicit_cancellation_enabled() {
            // Let's check if that's one of the tracked invocation ids
            let i = self.find_tracked(handle);
            if i < self.tracked_invocation_ids.0.len() {
                // [fix F3] Reject a completion of a tracked handle that carries no invocation id.
                let invocation_id = match &value {
                    NotificationResult::InvocationId(invocation_id) => invocation_id.dup(),
                    _ => {
                        let e = self.fail(unexpected_state());
                        proof { assert(self.out() =~= out + error(o, 571)); }
                        return Err(e);
                    },
                };
                // Keep track of this invocation id
                self.tracked_invocation_ids.0.set(i, TrackedInvocationId { handle, invocation_id: Some(invocation_id) });
                proof { assert(self.tracked_invocation_ids.m() =~= c.children.update(i as int, Child { handle: h, id: Some(invocation_id.m()) })); }
            }
        }

        Ok(Some(value))
    }

    /// [port, T3] `binary_search_by` over handles that ascend. The length stands for "not found".
    fn find_tracked(&self, handle: u32) -> (r: usize)
        ensures r == child_at(self.tracked_invocation_ids.m(), handle as nat), r <= self.tracked_invocation_ids.0@.len(),
    {
        let ghost cs = self.tracked_invocation_ids.m();
        proof { assert(cs.skip(0) =~= cs); }
        let mut i = 0;
        while i < self.tracked_invocation_ids.0.len()
            invariant
                cs == self.tracked_invocation_ids.m(), i <= cs.len(), cs.len() == self.tracked_invocation_ids.0@.len(),
                child_at(cs, handle as nat) == i + child_at(cs.skip(i as int), handle as nat),
            decreases cs.len() - i,
        {
            proof { assert(cs.skip(i as int)[0] == cs[i as int]); assert(cs.skip(i as int).drop_first() =~= cs.skip(i + 1)); }
            if self.tracked_invocation_ids.0[i].handle == handle {
                return i;
            }
            i += 1;
        }
        i
    }
}

} // verus!
