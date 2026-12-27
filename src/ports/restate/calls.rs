//! The calls of `vm/mod.rs` that ask for a command, and the transitions of `journal.rs` that only one of them uses.
use vstd::prelude::*;
use super::async_results_state::*;
use super::base::*;
use super::context::*;
use super::errors::*;
use super::journal::*;
use super::messages::*;
use super::vm::*;
use crate::protocol::Restate::types::{Arg, Bytes, Cmd, CmdTy, NoteId, OutMsg, Opts, Value};
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// `Option::unwrap_or_default`
// [port, T5, T6]
pub fn unwrap_or_default(o: Option<Octets>) -> (r: Octets)
    ensures r.m() == named(o.m()),
{
    match o { Some(s) => s, None => Octets::empty() }
}

pub open spec fn named(o: Option<Bytes>) -> Bytes { match o { Some(b) => b, None => seq![] } }

pub open spec fn issue(ty: CmdTy, name: Bytes, args: Seq<Arg>, payload: Option<Value>, time: nat) -> Ask {
    Ask::Issue { cmd: Cmd { ty, name, args, ids: seq![], payload, time }, count: results(ty) }
}

pub enum NonEmptyValue {
    Success(Octets),
    Failure(Failure),
}

impl Model for NonEmptyValue {
    type M = Value;
    open spec fn m(&self) -> Value { match *self { NonEmptyValue::Success(s) => Value::Bytes(s.m()), NonEmptyValue::Failure(f) => Value::Failure(f.m()) } }
}

impl NonEmptyValue {
    // [port, T5, T6]
    pub fn into(self) -> (r: NotificationResult)
        ensures r.m() == self.m(),
    {
        match self { NonEmptyValue::Success(s) => NotificationResult::Value(s), NonEmptyValue::Failure(f) => NotificationResult::Failure(f) }
    }
}

/// The target of a call. `affinity` is upstream's `DeploymentAffinity` by its number; 0 is `None`.
pub struct CallTarget {
    pub service: Octets,
    pub handler: Octets,
    pub key: Option<Octets>,
    pub idempotency_key: Option<Octets>,
    pub scope: Option<Octets>,
    pub limit_key: Option<Octets>,
    pub affinity: u32,
    pub headers: List<(Octets, Octets)>,
}

pub open spec fn target_of(t: CallTarget) -> Seq<Arg> {
    seq![Arg::Text(t.service.m()), Arg::Text(t.handler.m()), Arg::Pairs(t.headers.m()), Arg::Text(named(t.key.m())), Arg::Opt(t.idempotency_key.m()),
        Arg::Opt(t.scope.m()), Arg::Opt(t.limit_key.m()), Arg::Num(t.affinity as nat)]
}

// [port, T5, T6]
fn is_empty(o: &Option<Octets>) -> (r: bool)
    ensures r == (o.m() == Some(Seq::<u8>::empty())),
{
    proof { if let Some(s) = o { assert(s.m().len() == 0 ==> s.m() =~= Seq::<u8>::empty()); } }
    match o { Some(s) => s.is_empty(), None => false }
}

impl CoreVM {
    /// The state in which the parts of `eager_state` exist.
    // [port, T1, T2]
    fn has_eager_state(&self) -> (r: bool)
        ensures runs_code(self.core()) ==> r, self.phase() is Over || self.phase() is Start ==> !r,
    {
        matches!(&self.last_transition, Ok(State::WaitingReplayEntries) | Ok(State::Replaying) | Ok(State::Processing))
    }

    // [port, T1, T2, T6, T7]
    pub fn sys_state_set(&mut self, key: Octets, value: Octets, name: Option<Octets>, unstable_serialization: bool) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::SetState, named(name.m()), seq![Arg::Text(key.m())], Some(Value::Bytes(value.m())), 0), unstable_serialization, r),
    {
        let ghost c = self.core();
        if self.has_eager_state() {
            self.eager_state.set(key.dup(), value.dup());
        }
        self.non_completable_entry(CommandMessage::SetState(SetStateCommandMessage { name: unwrap_or_default(name), key, value: Some(value) }),
            unstable_serialization, Ghost(c))
    }

    // [port, T1, T2, T6, T7]
    pub fn sys_state_clear(&mut self, key: Octets, name: Option<Octets>) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::ClearState, named(name.m()), seq![Arg::Text(key.m())], None, 0), false, r),
    {
        let ghost c = self.core();
        if self.has_eager_state() {
            self.eager_state.clear(key.dup());
        }
        self.non_completable_entry(CommandMessage::ClearState(ClearStateCommandMessage { name: unwrap_or_default(name), key }), false, Ghost(c))
    }

    // [port, T1, T2, T6, T7]
    pub fn sys_state_clear_all(&mut self, name: Option<Octets>) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::ClearAllState, named(name.m()), seq![], None, 0), false, r),
    {
        let ghost c = self.core();
        if self.has_eager_state() {
            self.eager_state.clear_all();
        }
        self.non_completable_entry(CommandMessage::ClearAllState(ClearAllStateCommandMessage { name: unwrap_or_default(name) }), false, Ghost(c))
    }

    /// Both times in milliseconds since the epoch.
    // [port, T5, T6, T8]
    pub fn sys_sleep(&mut self, name: Octets, wake_up_time_since_unix_epoch: u128) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::Sleep, name.m(), seq![], None, wake_up_time_since_unix_epoch as nat), false, r),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        let ghost c = self.core();
        if wake_up_time_since_unix_epoch > u64::MAX as u128 {
            let e = self.hit_error(out_of_bounds_duration());
            return Err(e);
        }
        let wake_up_time = wake_up_time_since_unix_epoch as u64;
        let completion_id = self.context.journal.next_completion_notification_id();

        self.simple_completable_entry(CommandMessage::Sleep(SleepCommandMessage { wake_up_time, result_completion_id: completion_id, name }),
            completion_id, false, Ghost(c))
    }

    /// The checks that a call and a send share.
    // [port, T7]
    fn check_target(&mut self, target: &CallTarget) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures
            r is Ok ==> *self == *old(self) && !void_args(CmdTy::Call, target_of(*target)) && !unfit_args(old(self).opts().ver, CmdTy::Call, target_of(*target)),
            r is Err ==> ({
                let why = if void_args(CmdTy::Call, target_of(*target)) { Some(500) } else if unfit_args(old(self).opts().ver, CmdTy::Call, target_of(*target)) { Some(573) } else { None::<nat> };
                why is Some && tells_end(*old(self), *self, r, why) && refused_call(old(self).opts(), old(self).core(), old(self).out(), *self, why)
            }),
    {
        if is_empty(&target.idempotency_key) { let e = self.hit_error(empty_idempotency_key()); return Err(e); }
        if is_empty(&target.scope) { let e = self.hit_error(empty_scope()); return Err(e); }
        if is_empty(&target.limit_key) { let e = self.hit_error(empty_limit_key()); return Err(e); }
        if target.scope.is_some() {
            self.verify_feature_support(V7)?;
        }
        if target.limit_key.is_some() {
            self.verify_feature_support(V7)?;
        }
        if target.affinity != 0 {
            self.verify_feature_support(V9)?;
        }
        Ok(())
    }

    /// Returns the handles of the invocation id and of the result.
    // [port, T5, T6, T8]
    pub fn sys_call(&mut self, target: CallTarget, input: Octets, name: Option<Octets>, unstable_serialization: bool) -> (r: Result<(u32, u32), Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::Call, named(name.m()), target_of(target), Some(Value::Bytes(input.m())), 0), unstable_serialization, r),
            r matches Ok(hs) ==> hs.0 == old(self).core().next_handle && hs.1 == hs.0 + 1,
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        self.check_target(&target)?;

        let call_invocation_id_completion_id = self.context.journal.next_completion_notification_id();
        let result_completion_id = self.context.journal.next_completion_notification_id();
        let mut completion_ids = Vec::new();
        completion_ids.push(call_invocation_id_completion_id);
        completion_ids.push(result_completion_id);
        proof { lemma_numbered(c.next_cid); }

        let expected = CommandMessage::Call(CallCommandMessage {
            service_name: target.service,
            handler_name: target.handler,
            key: unwrap_or_default(target.key),
            idempotency_key: target.idempotency_key,
            scope: target.scope,
            limit_key: target.limit_key,
            affinity: target.affinity,
            headers: target.headers,
            parameter: input,
            invocation_id_notification_idx: call_invocation_id_completion_id,
            name: unwrap_or_default(name),
            result_completion_id,
        });
        let ghost cmd = asked(expected.cmd());
        let handles = self.completable_entry(expected, completion_ids, unstable_serialization, Ghost(c))?;
        let ghost y = *self;

        if matches!(self.options.implicit_cancellation, ImplicitCancellationOption::Enabled { cancel_children_calls: true, .. }) {
            self.tracked_invocation_ids.0.push(TrackedInvocationId { handle: handles[0], invocation_id: None });
        }
        proof {
            assert(self.tracked_invocation_ids.m() =~= (if cancels_callee(o, Ask::Issue { cmd, count: 2 }) { c.children.push(Child { handle: c.next_handle, id: None }) } else { c.children }));
            lemma_entered_child(o, c, out, y, *self, cmd, 2, unstable_serialization);
        }

        Ok((handles[0], handles[1]))
    }

    /// Returns the handle of the invocation id. The delay is in milliseconds.
    // [port, T5, T6, T8]
    pub fn sys_send(&mut self, target: CallTarget, input: Octets, delay: Option<u128>, name: Option<Octets>, unstable_serialization: bool) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::OneWayCall, named(name.m()), target_of(target), Some(Value::Bytes(input.m())), match delay { Some(d) => d as nat, None => 0 }), unstable_serialization, r),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        self.check_target(&target)?;
        let delay = match delay { Some(delay) => delay, None => 0 };
        if delay > u64::MAX as u128 {
            let e = self.hit_error(out_of_bounds_duration());
            return Err(e);
        }
        let invoke_time = delay as u64;
        let call_invocation_id_completion_id = self.context.journal.next_completion_notification_id();
        let mut completion_ids = Vec::new();
        completion_ids.push(call_invocation_id_completion_id);
        proof { lemma_numbered(c.next_cid); }

        let expected = CommandMessage::OneWayCall(OneWayCallCommandMessage {
            service_name: target.service,
            handler_name: target.handler,
            key: unwrap_or_default(target.key),
            idempotency_key: target.idempotency_key,
            scope: target.scope,
            limit_key: target.limit_key,
            affinity: target.affinity,
            headers: target.headers,
            parameter: input,
            invoke_time,
            invocation_id_notification_idx: call_invocation_id_completion_id,
            name: unwrap_or_default(name),
        });
        let ghost cmd = asked(expected.cmd());
        let handles = self.completable_entry(expected, completion_ids, unstable_serialization, Ghost(c))?;
        let invocation_id_notification_handle = handles[0];
        let ghost y = *self;

        if matches!(self.options.implicit_cancellation, ImplicitCancellationOption::Enabled { cancel_children_one_way_calls: true, .. }) {
            self.tracked_invocation_ids.0.push(TrackedInvocationId { handle: invocation_id_notification_handle, invocation_id: None });
        }
        proof {
            assert(self.tracked_invocation_ids.m() =~= (if cancels_callee(o, Ask::Issue { cmd, count: 1 }) { c.children.push(Child { handle: c.next_handle, id: None }) } else { c.children }));
            lemma_entered_child(o, c, out, y, *self, cmd, 1, unstable_serialization);
        }

        Ok(invocation_id_notification_handle)
    }

    /// Returns the signal's index and the handle: the host makes the awakeable's id of the index (`awakeable_id_str`).
    // [port, T7, T8]
    pub fn sys_awakeable(&mut self) -> (r: Result<(u32, u32), Error>)
        requires old(self).wf(), old(self).room(),
        ensures tells_end(*old(self), *self, r, None),
            listens(old(self).opts(), old(self).core(), old(self).out(), *self, None, r is Ok),
            r matches Ok(p) ==> p.0 == old(self).core().next_sid && p.1 == old(self).core().next_handle,
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let signal_id = self.context.journal.next_signal_notification_id();
        match self.expect_running() {
            Ok(()) => {},
            Err(e) => { proof { lemma_refused_listen(o, c, *old(self), out, *self, None); } return Err(e); },
        }
        let handle = self.async_results.create_handle_mapping(NotificationId::SignalId(signal_id));
        proof { assert(out + Seq::<OutMsg>::empty() =~= out); assert(told(o, c, out, *self, Some(Event::Listen(None)))); }
        Ok((signal_id, handle))
    }

    // [port, T1, T2, T6, T7]
    pub fn create_signal_handle(&mut self, signal_name: Octets) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures tells_end(*old(self), *self, r, None),
            listens(old(self).opts(), old(self).core(), old(self).out(), *self, Some(signal_name.m()), r is Ok),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        match self.expect_running() {
            Ok(()) => {},
            Err(e) => { proof { lemma_refused_listen(o, c, *old(self), out, *self, Some(signal_name.m())); } return Err(e); },
        }
        let handle = self.async_results.create_handle_mapping(NotificationId::SignalName(signal_name));
        proof { assert(out + Seq::<OutMsg>::empty() =~= out); assert(told(o, c, out, *self, Some(Event::Listen(Some(signal_name.m()))))); }
        Ok(handle)
    }

    // [port, T5, T6, T8]
    pub fn sys_complete_awakeable(&mut self, id: Octets, value: NonEmptyValue, unstable_serialization: bool) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::CompleteAwakeable, seq![], seq![Arg::Text(id.m())], Some(value.m()), 0), unstable_serialization, r),
    {
        let ghost c = self.core();
        let result = value.into();
        self.verify_error_metadata_feature_support(&result)?;
        self.non_completable_entry(CommandMessage::CompleteAwakeable(CompleteAwakeableCommandMessage { awakeable_id: id, result: Some(result), name: Octets::empty() }),
            unstable_serialization, Ghost(c))
    }

    // [port, T5, T6, T8]
    pub fn sys_complete_signal(&mut self, target_invocation_id: Octets, signal_name: Octets, value: NonEmptyValue) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::SendSignal, seq![], seq![Arg::Text(target_invocation_id.m()), Arg::Text(signal_name.m())], Some(value.m()), 0), false, r),
    {
        let ghost c = self.core();
        let result = value.into();
        self.verify_error_metadata_feature_support(&result)?;
        self.non_completable_entry(CommandMessage::SendSignal(SendSignalCommandMessage {
            target_invocation_id, signal_id: Some(SignalId::Name(signal_name)), result: Some(result), entry_name: Octets::empty() }), false, Ghost(c))
    }

    // [port, T5, T6, T8]
    pub fn sys_cancel_invocation(&mut self, target_invocation_id: Octets) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures made(*old(self), *self, cancel_ask(target_invocation_id.m()), false, r),
            r is Err && runs_code(old(self).core()) ==> told(old(self).opts(), old(self).core(), old(self).out(), *self,
                Some(Event::Ask { ask: cancel_ask(target_invocation_id.m()), lax: false, used: None }))
                && verdict(old(self).opts(), old(self).core(), cancel_ask(target_invocation_id.m()), false) == Some(r->Err_0.code as nat),
    {
        let ghost c = self.core();
        self.non_completable_entry(CommandMessage::SendSignal(SendSignalCommandMessage {
            target_invocation_id, signal_id: Some(SignalId::Idx(CANCEL_NOTIFICATION_HANDLE)), result: Some(NotificationResult::Void), entry_name: Octets::empty() }),
            false, Ghost(c))
    }

    // [port, T5, T6, T8]
    pub fn sys_get_promise(&mut self, key: Octets) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::GetPromise, seq![], seq![Arg::Text(key.m())], None, 0), false, r),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        let ghost c = self.core();
        let result_completion_id = self.context.journal.next_completion_notification_id();
        self.simple_completable_entry(CommandMessage::GetPromise(GetPromiseCommandMessage { key, result_completion_id, name: Octets::empty() }),
            result_completion_id, false, Ghost(c))
    }

    // [port, T5, T6, T8]
    pub fn sys_peek_promise(&mut self, key: Octets) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::PeekPromise, seq![], seq![Arg::Text(key.m())], None, 0), false, r),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        let ghost c = self.core();
        let result_completion_id = self.context.journal.next_completion_notification_id();
        self.simple_completable_entry(CommandMessage::PeekPromise(PeekPromiseCommandMessage { key, result_completion_id, name: Octets::empty() }),
            result_completion_id, false, Ghost(c))
    }

    // [port, T5, T6, T8]
    pub fn sys_complete_promise(&mut self, key: Octets, value: NonEmptyValue, unstable_serialization: bool) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::CompletePromise, seq![], seq![Arg::Text(key.m())], Some(value.m()), 0), unstable_serialization, r),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        let ghost c = self.core();
        let completion = value.into();
        self.verify_error_metadata_feature_support(&completion)?;

        let result_completion_id = self.context.journal.next_completion_notification_id();
        self.simple_completable_entry(CommandMessage::CompletePromise(CompletePromiseCommandMessage {
            key, completion: Some(completion), result_completion_id, name: Octets::empty() }), result_completion_id, unstable_serialization, Ghost(c))
    }

    /// The check of a target's scope.
    // [port, T7]
    fn check_scope(&mut self, target: &Target) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures
            r is Ok ==> *self == *old(self) && !void_args(CmdTy::AttachInvocation, target.m()) && !unfit_args(old(self).opts().ver, CmdTy::AttachInvocation, target.m()),
            r is Err ==> ({
                let why = if void_args(CmdTy::AttachInvocation, target.m()) { Some(500) } else if unfit_args(old(self).opts().ver, CmdTy::AttachInvocation, target.m()) { Some(573) } else { None::<nat> };
                why is Some && tells_end(*old(self), *self, r, why) && refused_call(old(self).opts(), old(self).core(), old(self).out(), *self, why)
            }),
    {
        match target {
            Target::WorkflowTarget { scope: Some(scope), .. } | Target::IdempotentRequestTarget { scope: Some(scope), .. } => {
                proof { assert(scope.m().len() == 0 ==> scope.m() =~= Seq::<u8>::empty()); }
                if scope.is_empty() { let e = self.hit_error(empty_scope()); return Err(e); }
                self.verify_feature_support(V7)?;
            },
            _ => {},
        }
        Ok(())
    }

    // [port, T5, T6, T8]
    pub fn sys_attach_invocation(&mut self, target: Target) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::AttachInvocation, seq![], target.m(), None, 0), false, r),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        let ghost c = self.core();
        self.check_scope(&target)?;

        let result_completion_id = self.context.journal.next_completion_notification_id();
        self.simple_completable_entry(CommandMessage::AttachInvocation(AttachInvocationCommandMessage { target: Some(target), result_completion_id, name: Octets::empty() }),
            result_completion_id, false, Ghost(c))
    }

    // [port, T5, T6, T8]
    pub fn sys_get_invocation_output(&mut self, target: Target) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::GetInvocationOutput, seq![], target.m(), None, 0), false, r),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        let ghost c = self.core();
        self.check_scope(&target)?;

        let result_completion_id = self.context.journal.next_completion_notification_id();
        self.simple_completable_entry(CommandMessage::GetInvocationOutput(GetInvocationOutputCommandMessage { target: Some(target), result_completion_id, name: Octets::empty() }),
            result_completion_id, false, Ghost(c))
    }

    // [port, T5, T6, T8]
    pub fn sys_write_output(&mut self, value: NonEmptyValue, unstable_serialization: bool) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, issue(CmdTy::Output, seq![], seq![], Some(value.m()), 0), unstable_serialization, r),
    {
        let ghost c = self.core();
        let result = value.into();
        self.verify_error_metadata_feature_support(&result)?;
        self.non_completable_entry(CommandMessage::Output(OutputCommandMessage { result: Some(result), name: Octets::empty() }), unstable_serialization, Ghost(c))
    }
}

/// The call for a signal's handle was made, or refused.
pub open spec fn listens(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, name: Option<Bytes>, ok: bool) -> bool {
    if ok { told(o, c, out, y, Some(Event::Listen(name))) } else { refused_call(o, c, out, y, None) }
}

proof fn lemma_refused_listen(o: Opts, c: Core, x: CoreVM, out: Seq<OutMsg>, y: CoreVM, name: Option<Bytes>)
    requires x.wf(), refused_call(o, x.core(), out, y, None) || (exists|d: Core| d.phase == x.core().phase && d.input_closed == x.core().input_closed && (x.core().phase is Over ==> d == x.core()) && #[trigger] refused_call(o, d, out, y, None)),
        c == x.core(), y.phase() is Over,
    ensures refused_call(o, c, out, y, None),
{
    if !refused_call(o, x.core(), out, y, None) {
        let d = choose|d: Core| d.phase == x.core().phase && d.input_closed == x.core().input_closed && (x.core().phase is Over ==> d == x.core()) && #[trigger] refused_call(o, d, out, y, None);
        let e = choose|e: Option<Event>| #[trigger] told(o, d, out, y, e) && refuses(d, e, None);
        assert(told(o, c, out, y, e));
    }
}

/// A call whose callee may be cancelled with the invocation: the child is noted last.
proof fn lemma_entered_child(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, z: CoreVM, cmd: Cmd, count: nat, lax: bool)
    requires
        entered(o, c, out, y, cmd, count, lax), runs_code(c), cmd.ty is Call || cmd.ty is OneWayCall, issuable(Ask::Issue { cmd, count }), bar(o, c, Ask::Issue { cmd, count }) is None,
        y.tracked_invocation_ids.m() == c.children, z.wf(), z.opts() == o, z.out() == y.out(), runs_code(z.core()),
        z == (CoreVM { tracked_invocation_ids: z.tracked_invocation_ids, ..y }),
        z.tracked_invocation_ids.m() == (if cancels_callee(o, Ask::Issue { cmd, count }) { c.children.push(Child { handle: c.next_handle, id: None }) } else { c.children }),
    ensures asks(o, c, out, z, Ask::Issue { cmd, count }, lax, true),
{
    let ask = Ask::Issue { cmd, count };
    let used = choose|used: Cmd| #[trigger] answers(o, c, ask, lax, used) && y.wf() && y.opts() == o && y.core() == plain_issued(o, c, ask, used)
        && y.out() == out + issued_out(c, used) && used.ty == cmd.ty;
    assert(z.core() == issued(o, c, ask, used));
    assert(told(o, c, out, z, Some(Event::Ask { ask, lax, used: Some(used) })));
}

} // verus!
