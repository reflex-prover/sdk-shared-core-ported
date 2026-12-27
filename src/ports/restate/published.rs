//! What each definition of this directory that the claim and the contracts use means, said a second time. If one of them changes,
//! a lemma here fails, so a view cannot be changed along with the code unseen. The specification's own definitions are not
//! repeated, but for `agrees`: what a replay compares is what the documents say in words.
use vstd::prelude::*;
use super::async_results_state::HandleState;
use super::base::*;
use super::calls::*;
use super::context::{AwaitingOnPolicy, EagerGetState, EagerState, EntryRetryInfo, StartInfo};
use super::endpoint::*;
use super::errors::Error;
use super::exec_bridge::*;
use super::input::{late, plainly};
use super::messages::*;
use super::progress::{says_end, says_over, tells_await, AwaitResponse};
use super::run_state::RunStateInner;
use super::runs::{at_most, executes, failure_metadata, outcome_of, propose_bar, proposed_it, read_bar, read_done, read_ends, settles_run, stopped, take_bar, tries_with, NextRetry, RetryPolicy, RunExitResult};
use super::vm::*;
use super::vm_log::*;
use crate::protocol::ghost_log_compose::node_cert_from;
use crate::protocol::ghost_log_core::{fully_closed, log_grows, log_inv_from, replay_from, Entry};
use crate::protocol::ghost_log_crash::{all_pos, CrashRun};
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_local::*;
use crate::protocol::ghost_log_exec::NodeRun;
use crate::protocol::Restate::types::{self as ty, mismatch, cancel_handle, cancel_id, Arg, Behavior, Bytes, Cmd, CmdTy, Fut, Held, InMsg, Note, NoteId, OutMsg, Opts, Tree, Tries, Value};
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;
use crate::protocol::Restate::point::{all_told, follow, told};
use crate::protocol::Restate::props::*;
use crate::protocol::Restate::runtime::Runtime;
use crate::protocol::Restate::outcome::*;
use crate::protocol::Restate::blame::repeats;
use crate::protocol::Restate::system::*;
use crate::protocol::Restate::proto::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

// ---------------------------------------------------------------
// The values
// ---------------------------------------------------------------

pub proof fn values_fixed(n: u32, b: bool, o: Octets, p: (u32, Octets), x: Option<Octets>, xs: List<Octets>, ps: List<(Octets, Octets)>, q: Queue<OutMessage>)
    ensures
        n.m() == n as nat, b.m() == b, o.m() == o.0@, p.m() == (p.0 as nat, p.1.0@),
        x.m() == (match x { Some(y) => Some(y.0@), None => None::<Bytes> }),
        xs.m().len() == xs.0@.len(), forall|i: int| 0 <= i < xs.0@.len() ==> #[trigger] xs.m()[i] == xs.0@[i].0@,
        ps.m().len() == ps.0@.len(), forall|i: int| 0 <= i < ps.0@.len() ==> #[trigger] ps.m()[i] == (ps.0@[i].0.0@, ps.0@[i].1.0@),
        q.m().len() == q.0@.len(), forall|i: int| 0 <= i < q.0@.len() ==> #[trigger] q.m()[i] == q.0@[i].m(),
{
}

pub proof fn results_fixed(f: Failure, r: NotificationResult, i: NotificationId, n: Notification, v: NonEmptyValue, x: Option<Octets>)
    ensures
        f.m() == (ty::Failure { code: f.code as nat, message: f.message.0@, metadata: f.metadata.m() }),
        r.m() == (match r {
            NotificationResult::Void => Value::Void,
            NotificationResult::Value(b) => Value::Bytes(b.0@),
            NotificationResult::Failure(f) => Value::Failure(f.m()),
            NotificationResult::StateKeys(ks) => Value::StateKeys(ks.m()),
            NotificationResult::InvocationId(i) => Value::InvocationId(i.0@),
        }),
        i.m() == (match i {
            NotificationId::CompletionId(k) => NoteId::Completion(k as nat),
            NotificationId::SignalId(k) => NoteId::Signal(k as nat),
            NotificationId::SignalName(s) => NoteId::Named(s.0@),
        }),
        n.m() == (Note { id: n.id.m(), value: n.result.m() }),
        v.m() == (match v { NonEmptyValue::Success(b) => Value::Bytes(b.0@), NonEmptyValue::Failure(f) => Value::Failure(f.m()) }),
        named(x.m()) == (match x { Some(b) => b.0@, None => seq![] }),
{
}

// ---------------------------------------------------------------
// The messages
// ---------------------------------------------------------------

pub proof fn targets_fixed(t: Target, s: SignalId, o: Option<SignalId>, c: CallTarget)
    ensures
        t.m() == (match t {
            Target::InvocationId(i) => seq![Arg::Num(0), Arg::Text(i.0@)],
            Target::IdempotentRequestTarget { service_name, service_key, handler_name, idempotency_key, scope } =>
                seq![Arg::Num(1), Arg::Text(service_name.0@), Arg::Opt(service_key.m()), Arg::Text(handler_name.0@), Arg::Text(idempotency_key.0@), Arg::Opt(scope.m())],
            Target::WorkflowTarget { workflow_name, workflow_key, scope } =>
                seq![Arg::Num(2), Arg::Text(workflow_name.0@), Arg::Text(workflow_key.0@), Arg::Opt(scope.m())],
        }),
        s.m() == (match s { SignalId::Idx(i) => Arg::Num(i as nat), SignalId::Name(n) => Arg::Text(n.0@) }),
        signal_arg(o) == (match o { Some(i) => i.m(), None => Arg::Opt(None) }),
        target_of(c) == seq![Arg::Text(c.service.0@), Arg::Text(c.handler.0@), Arg::Pairs(c.headers.m()), Arg::Text(match c.key { Some(k) => k.0@, None => seq![] }),
            Arg::Opt(c.idempotency_key.m()), Arg::Opt(c.scope.m()), Arg::Opt(c.limit_key.m()), Arg::Num(c.affinity as nat)],
{
}

/// The commands, in full: no field of a message is left out, but what `spec.md` lists.
pub proof fn commands_fixed_1(m0: InputCommandMessage, m1: OutputCommandMessage, m2: GetLazyStateCommandMessage, m3: SetStateCommandMessage, m4: ClearStateCommandMessage, m5: ClearAllStateCommandMessage, m6: GetLazyStateKeysCommandMessage, m7: GetEagerStateCommandMessage, m8: GetEagerStateKeysCommandMessage, m9: GetPromiseCommandMessage)
    ensures
        m0.cmd() == (Cmd { ty: CmdTy::Input, name: m0.name.m(), args: seq![Arg::Pairs(m0.headers.m())], ids: seq![], payload: match m0.value { Some(b) => Some(Value::Bytes(b.0@)), None => None }, time: 0 }),
        m1.cmd() == (Cmd { ty: CmdTy::Output, name: m1.name.m(), args: seq![], ids: seq![], payload: m1.result.m(), time: 0 }),
        m2.cmd() == (Cmd { ty: CmdTy::GetLazyState, name: m2.name.m(), args: seq![Arg::Text(m2.key.m())], ids: seq![m2.result_completion_id.m()], payload: None, time: 0 }),
        m3.cmd() == (Cmd { ty: CmdTy::SetState, name: m3.name.m(), args: seq![Arg::Text(m3.key.m())], ids: seq![], payload: match m3.value { Some(b) => Some(Value::Bytes(b.0@)), None => None }, time: 0 }),
        m4.cmd() == (Cmd { ty: CmdTy::ClearState, name: m4.name.m(), args: seq![Arg::Text(m4.key.m())], ids: seq![], payload: None, time: 0 }),
        m5.cmd() == (Cmd { ty: CmdTy::ClearAllState, name: m5.name.m(), args: seq![], ids: seq![], payload: None, time: 0 }),
        m6.cmd() == (Cmd { ty: CmdTy::GetLazyStateKeys, name: m6.name.m(), args: seq![], ids: seq![m6.result_completion_id.m()], payload: None, time: 0 }),
        m7.cmd() == (Cmd { ty: CmdTy::GetEagerState, name: m7.name.m(), args: seq![Arg::Text(m7.key.m())], ids: seq![], payload: m7.result.m(), time: 0 }),
        m8.cmd() == (Cmd { ty: CmdTy::GetEagerStateKeys, name: m8.name.m(), args: seq![], ids: seq![], payload: match m8.value { Some(ks) => Some(Value::StateKeys(models(ks.0@))), None => None }, time: 0 }),
        m9.cmd() == (Cmd { ty: CmdTy::GetPromise, name: m9.name.m(), args: seq![Arg::Text(m9.key.m())], ids: seq![m9.result_completion_id.m()], payload: None, time: 0 }),
{
}

/// The other commands.
pub proof fn commands_fixed_2(m10: PeekPromiseCommandMessage, m11: CompletePromiseCommandMessage, m12: SleepCommandMessage, m13: CallCommandMessage, m14: OneWayCallCommandMessage, m15: SendSignalCommandMessage, m16: RunCommandMessage, m17: AttachInvocationCommandMessage, m18: GetInvocationOutputCommandMessage, m19: CompleteAwakeableCommandMessage)
    ensures
        m10.cmd() == (Cmd { ty: CmdTy::PeekPromise, name: m10.name.m(), args: seq![Arg::Text(m10.key.m())], ids: seq![m10.result_completion_id.m()], payload: None, time: 0 }),
        m11.cmd() == (Cmd { ty: CmdTy::CompletePromise, name: m11.name.m(), args: seq![Arg::Text(m11.key.m())], ids: seq![m11.result_completion_id.m()], payload: m11.completion.m(), time: 0 }),
        m12.cmd() == (Cmd { ty: CmdTy::Sleep, name: m12.name.m(), args: seq![], ids: seq![m12.result_completion_id.m()], payload: None, time: m12.wake_up_time as nat }),
        m13.cmd() == (Cmd { ty: CmdTy::Call, name: m13.name.m(), args: seq![Arg::Text(m13.service_name.m()), Arg::Text(m13.handler_name.m()), Arg::Pairs(m13.headers.m()), Arg::Text(m13.key.m()), Arg::Opt(m13.idempotency_key.m()), Arg::Opt(m13.scope.m()), Arg::Opt(m13.limit_key.m()), Arg::Num(m13.affinity.m())], ids: seq![m13.invocation_id_notification_idx.m(), m13.result_completion_id.m()], payload: Some(Value::Bytes(m13.parameter.m())), time: 0 }),
        m14.cmd() == (Cmd { ty: CmdTy::OneWayCall, name: m14.name.m(), args: seq![Arg::Text(m14.service_name.m()), Arg::Text(m14.handler_name.m()), Arg::Pairs(m14.headers.m()), Arg::Text(m14.key.m()), Arg::Opt(m14.idempotency_key.m()), Arg::Opt(m14.scope.m()), Arg::Opt(m14.limit_key.m()), Arg::Num(m14.affinity.m())], ids: seq![m14.invocation_id_notification_idx.m()], payload: Some(Value::Bytes(m14.parameter.m())), time: m14.invoke_time as nat }),
        m15.cmd() == (Cmd { ty: CmdTy::SendSignal, name: m15.entry_name.m(), args: seq![Arg::Text(m15.target_invocation_id.m()), signal_arg(m15.signal_id)], ids: seq![], payload: m15.result.m(), time: 0 }),
        m16.cmd() == (Cmd { ty: CmdTy::Run, name: m16.name.m(), args: seq![], ids: seq![m16.result_completion_id.m()], payload: None, time: 0 }),
        m17.cmd() == (Cmd { ty: CmdTy::AttachInvocation, name: m17.name.m(), args: match m17.target { Some(t) => t.m(), None => seq![] }, ids: seq![m17.result_completion_id.m()], payload: None, time: 0 }),
        m18.cmd() == (Cmd { ty: CmdTy::GetInvocationOutput, name: m18.name.m(), args: match m18.target { Some(t) => t.m(), None => seq![] }, ids: seq![m18.result_completion_id.m()], payload: None, time: 0 }),
        m19.cmd() == (Cmd { ty: CmdTy::CompleteAwakeable, name: m19.name.m(), args: seq![Arg::Text(m19.awakeable_id.m())], ids: seq![], payload: m19.result.m(), time: 0 }),
{
}

pub proof fn command_fixed(c: CommandMessage, t: CommandType, w: RawMessage)
    ensures
        c.cmd() == (match c {
            CommandMessage::Input(m) => m.cmd(),
            CommandMessage::Output(m) => m.cmd(),
            CommandMessage::GetLazyState(m) => m.cmd(),
            CommandMessage::SetState(m) => m.cmd(),
            CommandMessage::ClearState(m) => m.cmd(),
            CommandMessage::ClearAllState(m) => m.cmd(),
            CommandMessage::GetLazyStateKeys(m) => m.cmd(),
            CommandMessage::GetEagerState(m) => m.cmd(),
            CommandMessage::GetEagerStateKeys(m) => m.cmd(),
            CommandMessage::GetPromise(m) => m.cmd(),
            CommandMessage::PeekPromise(m) => m.cmd(),
            CommandMessage::CompletePromise(m) => m.cmd(),
            CommandMessage::Sleep(m) => m.cmd(),
            CommandMessage::Call(m) => m.cmd(),
            CommandMessage::OneWayCall(m) => m.cmd(),
            CommandMessage::SendSignal(m) => m.cmd(),
            CommandMessage::Run(m) => m.cmd(),
            CommandMessage::AttachInvocation(m) => m.cmd(),
            CommandMessage::GetInvocationOutput(m) => m.cmd(),
            CommandMessage::CompleteAwakeable(m) => m.cmd(),
        }),
        t.m() == (match t {
            CommandType::Input => CmdTy::Input,
            CommandType::Output => CmdTy::Output,
            CommandType::GetLazyState => CmdTy::GetLazyState,
            CommandType::SetState => CmdTy::SetState,
            CommandType::ClearState => CmdTy::ClearState,
            CommandType::ClearAllState => CmdTy::ClearAllState,
            CommandType::GetLazyStateKeys => CmdTy::GetLazyStateKeys,
            CommandType::GetEagerState => CmdTy::GetEagerState,
            CommandType::GetEagerStateKeys => CmdTy::GetEagerStateKeys,
            CommandType::GetPromise => CmdTy::GetPromise,
            CommandType::PeekPromise => CmdTy::PeekPromise,
            CommandType::CompletePromise => CmdTy::CompletePromise,
            CommandType::Sleep => CmdTy::Sleep,
            CommandType::Call => CmdTy::Call,
            CommandType::OneWayCall => CmdTy::OneWayCall,
            CommandType::SendSignal => CmdTy::SendSignal,
            CommandType::Run => CmdTy::Run,
            CommandType::AttachInvocation => CmdTy::AttachInvocation,
            CommandType::GetInvocationOutput => CmdTy::GetInvocationOutput,
            CommandType::CompleteAwakeable => CmdTy::CompleteAwakeable,
        }),
        // what does not decode as its own type is no command
        w.m().ty == w.ty.m(), w.m().cmd == (match w.body { Some(b) => if b.cmd().ty == w.ty.m() { Some(b.cmd()) } else { None }, None => None }),
{
}

pub proof fn messages_fixed(m: Message, b: ErrorBehavior, u: OutMessage, t: Future, i: int)
    ensures
        m.m() == (match m {
            Message::Start(s) => InMsg::Start { known: s.known_entries as nat, partial: s.partial_state, values: s.state_map.m(),
                tries: Tries { count: s.retry_count_since_last_stored_entry as nat, time: s.duration_since_last_stored_entry as nat } },
            Message::Command(c) => InMsg::Cmd(c.m()),
            Message::Notification(n) => InMsg::Note(n.m()),
            Message::ProposeRunCompletionAck(i) => InMsg::RunAck(i.m()),
            Message::GetStateEphemeralNotification(a) => InMsg::Ephemeral(a.m()),
            Message::Unexpected => InMsg::Other,
            Message::DecodingError => InMsg::Broken,
        }),
        b.m() == (match b { ErrorBehavior::Retry => Behavior::Retry, ErrorBehavior::Pause => Behavior::Pause, ErrorBehavior::Fail => Behavior::Fail }),
        u.m() == (match u {
            OutMessage::Command(c) => OutMsg::Cmd(c.cmd()),
            OutMessage::ProposeRunCompletion { result_completion_id, result, requested_ack } =>
                OutMsg::Propose { id: result_completion_id as nat, value: result.m(), ack: requested_ack },
            OutMessage::Error { code, behavior, next_retry_delay } => OutMsg::Error { code: code as nat, behavior: behavior.m(),
                delay: match next_retry_delay { Some(d) => Some(d as nat), None => None::<nat> } },
            OutMessage::End => OutMsg::End,
            OutMessage::Suspension { awaiting_on } => OutMsg::Suspend(tree(awaiting_on)),
            OutMessage::AwaitingOn { awaiting_on, executing_side_effects } => OutMsg::AwaitingOn(tree(awaiting_on), executing_side_effects),
            OutMessage::GetStateEphemeralCommand { ephemeral_completion_id, key } => OutMsg::EphemeralGet { id: ephemeral_completion_id as nat, key: key.0@ },
        }),
        tree(t).kind == t.combinator_type as nat, tree(t).completions == t.waiting_completions.m(), tree(t).signals == t.waiting_signals.m(),
        tree(t).names == t.waiting_named_signals.m(), tree(t).nested.len() == t.nested_futures@.len(),
        0 <= i < t.nested_futures@.len() ==> tree(t).nested[i] == tree(t.nested_futures@[i]),
{
}

pub proof fn futures_fixed(h: u32, v: Vec<UnresolvedFuture>, i: int)
    ensures
        fut(UnresolvedFuture::Single(h)) == Fut::One(h as nat),
        fut(UnresolvedFuture::FirstCompleted(v)) matches Fut::First(s) && s.len() == v@.len() && (0 <= i < v@.len() ==> s[i] == fut(v@[i])),
        fut(UnresolvedFuture::AllCompleted(v)) matches Fut::All(s) && s.len() == v@.len() && (0 <= i < v@.len() ==> s[i] == fut(v@[i])),
        fut(UnresolvedFuture::FirstSucceededOrAllFailed(v)) matches Fut::Any(s) && s.len() == v@.len() && (0 <= i < v@.len() ==> s[i] == fut(v@[i])),
        fut(UnresolvedFuture::AllSucceededOrFirstFailed(v)) matches Fut::Every(s) && s.len() == v@.len() && (0 <= i < v@.len() ==> s[i] == fut(v@[i])),
        fut(UnresolvedFuture::Unknown(v)) matches Fut::Unknown(s) && s.len() == v@.len() && (0 <= i < v@.len() ==> s[i] == fut(v@[i])),
{
}

// ---------------------------------------------------------------
// The state machine
// ---------------------------------------------------------------

/// The state machine is whole. An attempt that is over writes nothing more, and only that one does not.
pub proof fn wf_fixed(x: CoreVM)
    ensures
        x.wf() == ({
            &&& x.context.output.is_closed == (x.phase() is Over)
            &&& x.last_transition matches Ok(State::WaitingReplayEntries) ==> x.context.start_info is Some && x.received_entries < x.context.start_info->Some_0.entries_to_replay
            &&& forall|id: NoteId| #[trigger] x.async_results.ready.m().dom().contains(id) ==> x.async_results.ready.m()[id].len() > 0
            &&& x.async_results.next_notification_handle >= 17 && !x.run_state.0.m().dom().contains(cancel_handle())
            &&& x.async_results.handle_mapping.m().dom().contains(cancel_handle()) && x.async_results.handle_mapping.m()[cancel_handle()] == cancel_id()
        }),
{
}

/// How an attempt ends, and what its callers are told. `t` is the call's result.
pub proof fn endings_fixed(x: CoreVM, y: CoreVM, e: Error, t: Result<u32, Error>, w: Result<AwaitResponse, Error>, why: Option<nat>, c: Core, o: Opts, out: Seq<OutMsg>)
    ensures
        e.m() == (e.code as nat, e.behavior.m(), match e.next_retry_delay { Some(d) => Some(d as nat), None => None::<nat> }),
        x.ending() == (match x.last_transition { Err(e) => Some(e.m()), Ok(_) => None }),
        last_error(out) == (if out.len() == 0 { None } else { match out.last() { OutMsg::Error { code, behavior, delay } => Some((code, behavior, delay)), _ => None } }),
        refusal(c, why) == (match why { Some(code) => Some(code), None => match c.phase { Phase::Over => Some(598nat), Phase::Start | Phase::Loading(_) => Some(571nat), _ => None } }),
        // an error is told once, to the runtime and to the caller, and it stays; without one the room stays, for the calls that come afterwards
        ends_once(x, y) == ((x.ending() is Some ==> y.ending() == x.ending())
            && (!(x.phase() is Over) && y.phase() is Over ==> y.out().len() > 0 && y.ending() == last_error(y.out()))
            && (y.phase() is Over && y.ending() is None ==> y.room() == x.room())),
        tells_end(x, y, t, why) == ({
            &&& x.ending() is Some ==> y.ending() == x.ending()
            &&& !(x.phase() is Over) && y.phase() is Over ==> y.out().len() > 0 && y.ending() == last_error(y.out())
            &&& y.phase() is Over && y.ending() is None ==> y.room() == x.room()
            &&& t is Ok ==> x.ending() is None && y.ending() is None
            &&& t matches Err(e) ==> y.phase() is Over && y.ending() == Some(e.m())
                    && (x.phase() is Over && x.ending() is None ==> e.m() == (if why is Some { why->Some_0 } else { 598nat }, Behavior::Retry, None::<nat>))
        }),
        tells_await(x, y, w) == (if x.phase() is Replay || x.phase() is Live { says_over(y, w) && (y.phase() is Over && y.ending() is None ==> y.room() == x.room()) } else { tells_end(x, y, w, None) }),
        says_over(y, w) == (match w {
            Ok(_) => y.ending() is None,
            Err(e) => y.phase() is Over && y.out().len() > 0 && y.ending() == last_error(y.out())
                && if y.out().last() is Suspend { e.m() == (599nat, Behavior::Retry, None::<nat>) } else { y.ending() == Some(e.m()) },
        }),
        taken_as(o, e) == (if o.ver < 7 && !(e.behavior is Retry) { (573nat, Behavior::Retry, None::<nat>) } else {
            (e.m().0, if e.code == 570 && o.ver >= 7 { o.on_mismatch } else { e.behavior.m() }, e.m().2)
        }),
        state_as(c.phase) == (match c.phase { Phase::Replay => VmState::Replaying, Phase::Live => VmState::Processing, Phase::Over => VmState::Closed, _ => VmState::WaitingPreFlight }),
{
}

pub proof fn phase_fixed(x: CoreVM)
    ensures
        x.phase() == (match x.last_transition {
            Ok(State::WaitingStart) => Phase::Start,
            Ok(State::WaitingReplayEntries) => Phase::Loading((x.context.start_info->Some_0.entries_to_replay - x.received_entries) as nat),
            Ok(State::Replaying) => Phase::Replay,
            Ok(State::Processing) => Phase::Live,
            _ => Phase::Over,
        }),
{
}

/// Every part of the state is a field of the code, as it is; an attempt that is over keeps none of what no one asks for again.
pub proof fn parts_fixed(x: CoreVM, t: TrackedInvocationId, e: EagerState, r: RunStateInner, h: HandleState, s: StartInfo)
    ensures
        x.core() == (if x.phase() is Over { over(x.parts()) } else { x.parts() }),
        x.parts() == (Core {
            phase: x.phase(), replay: x.commands.m(), queue: x.async_results.to_process.m(), ready: x.async_results.ready.m(),
            handles: x.async_results.handle_mapping.m(), next_handle: x.async_results.next_notification_handle as nat,
            next_cid: x.context.journal.completion_index as nat, next_sid: x.context.journal.signal_index as nat,
            children: x.tracked_invocation_ids.m(), eager: x.eager_state.m(), proposed: x.async_results.cached_run_completions.m(),
            runs: x.run_state.0.m(), reads: x.ephemeral_commands.commands.m(), next_read: (x.ephemeral_commands.last_completion_id + 1) as nat,
            input_closed: x.context.input_is_closed,
            // once a command is written, the start's count is of no use
            tried: if x.context.start_info is None || x.phase() is Live && !x.processing_first_entry { Tries { count: 0, time: 0 } } else { x.context.start_info->Some_0.tries() },
        }),
        s.tries() == (Tries { count: s.retry_count_since_last_stored_entry as nat, time: s.duration_since_last_stored_entry as nat }),
        x.out() == x.context.output.buffer.m(),
        t.m() == (Child { handle: t.handle as nat, id: t.invocation_id.m() }), e.m() == (Eager { partial: e.is_partial, values: e.values.m() }),
        r.m() == (r is Executing),
        h.m() == (match h { HandleState::Succeeded => Res::Done(true), HandleState::Failed => Res::Done(false), HandleState::Pending => Res::Pending }),
{
}

pub proof fn opts_fixed(x: CoreVM)
    ensures
        x.opts().ver == x.context.negotiated_protocol_version as nat, x.opts().lax == x.context.non_deterministic_checks_ignore_payload_equality,
        match x.options.implicit_cancellation {
            ImplicitCancellationOption::Disabled => !x.opts().implicit && !x.opts().cancel_calls && !x.opts().cancel_sends,
            ImplicitCancellationOption::Enabled { cancel_children_calls, cancel_children_one_way_calls } =>
                x.opts().implicit && x.opts().cancel_calls == cancel_children_calls && x.opts().cancel_sends == cancel_children_one_way_calls,
        },
        x.opts().on_mismatch == (match x.options.journal_mismatch_retry_behavior {
            JournalMismatchRetryBehavior::Pause => Behavior::Pause,
            JournalMismatchRetryBehavior::FailTerminally => Behavior::Fail,
            JournalMismatchRetryBehavior::FollowRetryPolicy => Behavior::Retry,
        }),
        x.opts().hints == x.context.awaiting_on_policy.m(),
        AwaitingOnPolicy::SendAlways.m() is Always, AwaitingOnPolicy::DontSendWhenExecutingRun.m() is WhenIdle, AwaitingOnPolicy::DontSend.m() is Never,
{
}

// ---------------------------------------------------------------
// The calls
// ---------------------------------------------------------------

pub proof fn asks_fixed(k: Octets, v: Octets, n: Option<Octets>, u: bool, w: u128, t: CallTarget, d: Option<u128>, e: NonEmptyValue, g: Target)
    ensures
        ask_of(Syscall::SetState { key: k, value: v, name: n, unstable: u }) == (one(CmdTy::SetState, named(n.m()), seq![Arg::Text(k.0@)], Some(Value::Bytes(v.0@)), 0, 0), u),
        ask_of(Syscall::ClearState { key: k, name: n }) == (one(CmdTy::ClearState, named(n.m()), seq![Arg::Text(k.0@)], None, 0, 0), false),
        ask_of(Syscall::ClearAllState { name: n }) == (one(CmdTy::ClearAllState, named(n.m()), seq![], None, 0, 0), false),
        ask_of(Syscall::GetState { key: k, name: n, unstable: u }) == (Ask::Get { key: k.0@, name: named(n.m()) }, u),
        ask_of(Syscall::GetStateKeys { name: n }) == (Ask::GetKeys { name: named(n.m()) }, false),
        ask_of(Syscall::Sleep { name: k, wake_up_time: w }) == (one(CmdTy::Sleep, k.0@, seq![], None, w as nat, 1), false),
        ask_of(Syscall::Call { target: t, input: v, name: n, unstable: u }) == (one(CmdTy::Call, named(n.m()), target_of(t), Some(Value::Bytes(v.0@)), 0, 2), u),
        ask_of(Syscall::Send { target: t, input: v, delay: d, name: n, unstable: u })
            == (one(CmdTy::OneWayCall, named(n.m()), target_of(t), Some(Value::Bytes(v.0@)), match d { Some(d) => d as nat, None => 0 }, 1), u),
        ask_of(Syscall::CompleteAwakeable { id: k, value: e, unstable: u }) == (one(CmdTy::CompleteAwakeable, seq![], seq![Arg::Text(k.0@)], Some(e.m()), 0, 0), u),
        ask_of(Syscall::CompleteSignal { target: k, name: v, value: e })
            == (one(CmdTy::SendSignal, seq![], seq![Arg::Text(k.0@), Arg::Text(v.0@)], Some(e.m()), 0, 0), false),
        ask_of(Syscall::GetPromise { key: k }) == (one(CmdTy::GetPromise, seq![], seq![Arg::Text(k.0@)], None, 0, 1), false),
        ask_of(Syscall::PeekPromise { key: k }) == (one(CmdTy::PeekPromise, seq![], seq![Arg::Text(k.0@)], None, 0, 1), false),
        ask_of(Syscall::CompletePromise { key: k, value: e, unstable: u }) == (one(CmdTy::CompletePromise, seq![], seq![Arg::Text(k.0@)], Some(e.m()), 0, 1), u),
        ask_of(Syscall::CancelInvocation { target: k })
            == (one(CmdTy::SendSignal, seq![], seq![Arg::Text(k.0@), Arg::Num(1)], Some(Value::Void), 0, 0), false),
        ask_of(Syscall::AttachInvocation { target: g }) == (one(CmdTy::AttachInvocation, seq![], g.m(), None, 0, 1), false),
        ask_of(Syscall::GetInvocationOutput { target: g }) == (one(CmdTy::GetInvocationOutput, seq![], g.m(), None, 0, 1), false),
        ask_of(Syscall::WriteOutput { value: e, unstable: u }) == (one(CmdTy::Output, seq![], seq![], Some(e.m()), 0, 0), u),
        ask_of(Syscall::Run { name: k }) == (one(CmdTy::Run, k.0@, seq![], None, 0, 1), false),
{
}

/// The command, with `count` results to come.
pub open spec fn one(ty: CmdTy, name: Bytes, args: Seq<Arg>, payload: Option<Value>, time: nat, count: nat) -> Ask {
    Ask::Issue { cmd: Cmd { ty, name, args, ids: seq![], payload, time }, count }
}

/// How the event is told of the return value.
pub proof fn calls_fixed(m: CoreVM, c: Core, o: Opts, ask: Ask, lax: bool, e: Option<Event>, ok: bool, clean: bool, name: Option<Bytes>, a: Answer, x: Error, v: Option<Value>, why: Option<nat>)
    ensures
        refuses(c, e, why) == (if c.phase is Over { e is None } else { refusal(c, why) is Some && e == Some(Event::Raise { code: refusal(c, why)->Some_0, behavior: Behavior::Retry, delay: None }) }),
        reported(o, c, x, e) == (if c.phase is Over { e is None } else if o.ver < 7 && !(x.behavior is Retry) { e == Some(Event::Raise { code: 573, behavior: Behavior::Retry, delay: None }) }
            else { e == Some(Event::Raise { code: x.m().0, behavior: x.m().1, delay: x.m().2 }) }),
        m.room() == (m.async_results.next_notification_handle < 0xffff_fffd && m.context.journal.completion_index < 0xffff_fffd && m.context.journal.signal_index < 0xffff_ffff
            && m.ephemeral_commands.last_completion_id < 0xffff_ffff),
        with_metadata(v) == (v matches Some(Value::Failure(f)) && f.metadata.len() > 0),
        roomy(m, why) == (if m.room() { why } else { Some(500) }),
        // the checks in their order: what no command carries, what the version lacks, a time out of range
        bar(o, c, ask) == (match ask {
            Ask::Input => if c.phase is Live { Some(571nat) } else { None },
            Ask::Issue { cmd, .. } => if void_args(cmd.ty, cmd.args) { Some(500nat) } else if unfit_args(o.ver, cmd.ty, cmd.args) || o.ver < 6 && with_metadata(cmd.payload) { Some(573nat) }
                else if cmd.time >= 0x1_0000_0000_0000_0000 { Some(500nat) } else { None },
            Ask::Get { .. } | Ask::GetKeys { .. } => None,
        }),
        // a call with a reason to be refused is refused; one without is answered by the journal, or ends the attempt
        asked_it(m, ask, lax, ok, e) == ({
            let c = m.core();
            let why = roomy(m, bar(m.opts(), c, ask));
            if why is Some || !(c.phase is Replay || c.phase is Live) { !ok && refuses(c, e, why) }
            else { e matches Some(Event::Ask { ask: a, lax: l, used }) && a == ask && l == lax && ok == used is Some }
        }),
        ask_done(o, c, ask, lax, ok, e) == (if ok { bar(o, c, ask) is None && (e matches Some(Event::Ask { ask: a, lax: l, used: Some(_) }) && a == ask && l == lax) }
            else { refuses(c, e, bar(o, c, ask)) || bar(o, c, ask) is None && e == Some(Event::Ask { ask, lax, used: None }) }),
        listened(m, name, ok, e) == (if !m.room() || !(m.core().phase is Replay || m.core().phase is Live) { !ok && refuses(m.core(), e, roomy(m, None)) } else { ok && e == Some(Event::Listen(name)) }),
        stopped(c, clean, ok, e) == (if c.phase is Replay || c.phase is Live { e == Some(Event::Stop) && ok == (c.phase is Live) } else if c.phase is Over { e is None && ok == clean } else { !ok && refuses(c, e, None) }),
        handles_of(a) == (match a {
            Answer::Done => seq![],
            Answer::Handle(h) => seq![h as nat],
            Answer::Handles(g, h) => seq![g as nat, h as nat],
            Answer::Run(r) => seq![r.handle as nat],
        }),
{
}

/// What a replay compares of a command (`agrees`): `want` is the call's, `held` the journal's. Times are never compared. A payload is, but if its check is
/// waived one value passes for another; a failure passes only for the same one.
pub proof fn compared_fixed(want: Cmd, held: Cmd, lax: bool)
    ensures
        agrees(want, held, lax) == (want.ty == held.ty && match want.ty {
            CmdTy::Input => true,
            CmdTy::Sleep => want.name == held.name,
            _ => want.name == held.name && want.args == held.args && want.ids == held.ids
                && (want.payload == held.payload || lax && (want.payload matches Some(Value::Bytes(_))) && (held.payload matches Some(Value::Bytes(_)))),
        }),
{
}

/// Whether the command that the call `old` stands for answers the call `new`, `lax` if the check of the payload is waived.
pub open spec fn passes(new: Syscall, old: Syscall, lax: bool) -> bool {
    ask_of(new).0 matches Ask::Issue { cmd: want, .. } && ask_of(old).0 matches Ask::Issue { cmd: held, .. } && agrees(want, held, lax)
}

/// Of every call that has a payload, the same call with another value passes if the check is waived, and else does not. It is the same for all of them, a
/// signal included, which upstream compares in any case (fix F7).
pub proof fn payloads_fixed(p: Octets, q: Octets, k: Octets, s: Octets, n: Option<Octets>, t: CallTarget, d: Option<u128>, u: bool, w: bool, lax: bool)
    ensures ({
        let same = lax || p.0@ == q.0@;
        let (x, y) = (NonEmptyValue::Success(p), NonEmptyValue::Success(q));
        &&& passes(Syscall::SetState { key: k, value: p, name: n, unstable: u }, Syscall::SetState { key: k, value: q, name: n, unstable: w }, lax) == same
        &&& passes(Syscall::Call { target: t, input: p, name: n, unstable: u }, Syscall::Call { target: t, input: q, name: n, unstable: w }, lax) == same
        &&& passes(Syscall::Send { target: t, input: p, delay: d, name: n, unstable: u }, Syscall::Send { target: t, input: q, delay: d, name: n, unstable: w }, lax) == same
        &&& passes(Syscall::CompleteAwakeable { id: k, value: x, unstable: u }, Syscall::CompleteAwakeable { id: k, value: y, unstable: w }, lax) == same
        &&& passes(Syscall::CompleteSignal { target: k, name: s, value: x }, Syscall::CompleteSignal { target: k, name: s, value: y }, lax) == same
        &&& passes(Syscall::CompletePromise { key: k, value: x, unstable: u }, Syscall::CompletePromise { key: k, value: y, unstable: w }, lax) == same
        &&& passes(Syscall::WriteOutput { value: x, unstable: u }, Syscall::WriteOutput { value: y, unstable: w }, lax) == same
    }),
{
}

/// A failure passes only for the same failure, never for a value.
pub proof fn failures_fixed(f: Failure, g: Failure, p: Octets, k: Octets, s: Octets, u: bool, w: bool, lax: bool)
    ensures ({
        let (x, y, z) = (NonEmptyValue::Failure(f), NonEmptyValue::Failure(g), NonEmptyValue::Success(p));
        &&& passes(Syscall::CompleteSignal { target: k, name: s, value: x }, Syscall::CompleteSignal { target: k, name: s, value: y }, lax) == (f.m() == g.m())
        &&& !passes(Syscall::CompleteSignal { target: k, name: s, value: x }, Syscall::CompleteSignal { target: k, name: s, value: z }, lax)
        &&& !passes(Syscall::CompleteSignal { target: k, name: s, value: z }, Syscall::CompleteSignal { target: k, name: s, value: x }, lax)
        &&& passes(Syscall::CompleteAwakeable { id: k, value: x, unstable: u }, Syscall::CompleteAwakeable { id: k, value: y, unstable: w }, lax) == (f.m() == g.m())
        &&& passes(Syscall::CompletePromise { key: k, value: x, unstable: u }, Syscall::CompletePromise { key: k, value: y, unstable: w }, lax) == (f.m() == g.m())
        &&& passes(Syscall::WriteOutput { value: x, unstable: u }, Syscall::WriteOutput { value: y, unstable: w }, lax) == (f.m() == g.m())
    }),
{
}

/// Which calls are refused for what they ask, and with which code: each call of the program by itself, whatever the journal holds.
/// 573 is for what the version of the protocol does not have yet (`ServiceProtocolVersion` in `protocol.proto`): the metadata of a failure comes with
/// version 6, scopes and limit keys with 7, a deployment's affinity with 9. 500 is for what no version has (source: code). Every other call can be made
/// in every version, the cancellation of an invocation among them.
pub open spec fn refused_for(ver: nat, call: Syscall) -> Option<nat> {
    match call {
        Syscall::Call { target, .. } => target_refused_for(ver, target),
        Syscall::Send { target, delay, .. } => match target_refused_for(ver, target) {
            Some(code) => Some(code),
            None => if delay matches Some(d) && d >= 0x1_0000_0000_0000_0000 { Some(500) } else { None },
        },
        Syscall::Sleep { wake_up_time, .. } => if wake_up_time >= 0x1_0000_0000_0000_0000 { Some(500) } else { None },
        Syscall::AttachInvocation { target } => scope_refused_for(ver, target),
        Syscall::GetInvocationOutput { target } => scope_refused_for(ver, target),
        Syscall::CompleteAwakeable { value, .. } => value_refused_for(ver, value),
        Syscall::CompleteSignal { value, .. } => value_refused_for(ver, value),
        Syscall::CompletePromise { value, .. } => value_refused_for(ver, value),
        Syscall::WriteOutput { value, .. } => value_refused_for(ver, value),
        Syscall::SetState { .. } => None,
        Syscall::ClearState { .. } => None,
        Syscall::ClearAllState { .. } => None,
        Syscall::GetState { .. } => None,
        Syscall::GetStateKeys { .. } => None,
        Syscall::GetPromise { .. } => None,
        Syscall::PeekPromise { .. } => None,
        Syscall::CancelInvocation { .. } => None,
        Syscall::Run { .. } => None,
    }
}

pub open spec fn target_refused_for(ver: nat, t: CallTarget) -> Option<nat> {
    if t.idempotency_key matches Some(x) && x.0@.len() == 0 { Some(500) }
    else if t.scope matches Some(x) && x.0@.len() == 0 { Some(500) }
    else if t.limit_key matches Some(x) && x.0@.len() == 0 { Some(500) }
    else if ver < 7 && (t.scope is Some || t.limit_key is Some) { Some(573) }
    else if ver < 9 && t.affinity != 0 { Some(573) }
    else { None }
}

pub open spec fn scope_refused_for(ver: nat, t: Target) -> Option<nat> {
    match t {
        Target::InvocationId(_) => None,
        Target::IdempotentRequestTarget { scope: Some(x), .. } => if x.0@.len() == 0 { Some(500) } else if ver < 7 { Some(573) } else { None },
        Target::IdempotentRequestTarget { scope: None, .. } => None,
        Target::WorkflowTarget { scope: Some(x), .. } => if x.0@.len() == 0 { Some(500) } else if ver < 7 { Some(573) } else { None },
        Target::WorkflowTarget { scope: None, .. } => None,
    }
}

pub open spec fn value_refused_for(ver: nat, v: NonEmptyValue) -> Option<nat> {
    match v { NonEmptyValue::Success(_) => None, NonEmptyValue::Failure(f) => if ver < 6 && f.metadata.0@.len() > 0 { Some(573) } else { None } }
}

/// `bar` says for each call what the table says, in every state.
pub proof fn refusals_of_calls_fixed(o: Opts, c: Core, call: Syscall)
    ensures bar(o, c, ask_of(call).0) == refused_for(o.ver, call),
{
    match call {
        Syscall::Call { target, input, name, unstable } => {
            empties(target.idempotency_key); empties(target.scope); empties(target.limit_key);
            assert(target_of(target)[4] == Arg::Opt(target.idempotency_key.m()) && target_of(target)[5] == Arg::Opt(target.scope.m()));
            assert(target_of(target)[6] == Arg::Opt(target.limit_key.m()) && target_of(target)[7] == Arg::Num(target.affinity as nat));
            assert(bar(o, c, ask_of(call).0) == refused_for(o.ver, call));
        },
        Syscall::Send { target, input, delay, name, unstable } => {
            empties(target.idempotency_key); empties(target.scope); empties(target.limit_key);
            assert(target_of(target)[4] == Arg::Opt(target.idempotency_key.m()) && target_of(target)[5] == Arg::Opt(target.scope.m()));
            assert(target_of(target)[6] == Arg::Opt(target.limit_key.m()) && target_of(target)[7] == Arg::Num(target.affinity as nat));
            assert(bar(o, c, ask_of(call).0) == refused_for(o.ver, call));
        },
        Syscall::AttachInvocation { target } => { scopes(target); assert(bar(o, c, ask_of(call).0) == refused_for(o.ver, call)); },
        Syscall::GetInvocationOutput { target } => { scopes(target); assert(bar(o, c, ask_of(call).0) == refused_for(o.ver, call)); },
        Syscall::CompleteSignal { target, name, value } => { assert(bar(o, c, ask_of(call).0) == refused_for(o.ver, call)); },
        Syscall::CancelInvocation { target } => { assert(bar(o, c, ask_of(call).0) == refused_for(o.ver, call)); },
        Syscall::Sleep { name, wake_up_time } => { assert(bar(o, c, ask_of(call).0) == refused_for(o.ver, call)); },
        _ => { assert(bar(o, c, ask_of(call).0) == refused_for(o.ver, call)); },
    }
}

proof fn empties(x: Option<Octets>)
    ensures (Arg::Opt(x.m()) == Arg::Opt(Some(Seq::<u8>::empty()))) == (x matches Some(y) && y.0@.len() == 0), (Arg::Opt(x.m()) == Arg::Opt(None)) == (x is None),
{
    if let Some(y) = x { assert(y.0@.len() == 0 ==> y.0@ =~= Seq::<u8>::empty()); }
}

proof fn scopes(t: Target)
    ensures match t {
        Target::InvocationId(_) => t.m().len() == 2,
        Target::IdempotentRequestTarget { scope, .. } => t.m().len() > 2 && (t.m().last() == Arg::Opt(Some(Seq::<u8>::empty()))) == (scope matches Some(y) && y.0@.len() == 0)
            && (t.m().last() == Arg::Opt(None)) == (scope is None),
        Target::WorkflowTarget { scope, .. } => t.m().len() > 2 && (t.m().last() == Arg::Opt(Some(Seq::<u8>::empty()))) == (scope matches Some(y) && y.0@.len() == 0)
            && (t.m().last() == Arg::Opt(None)) == (scope is None),
    },
{
    match t {
        Target::InvocationId(_) => {},
        Target::IdempotentRequestTarget { scope, .. } => { empties(scope); },
        Target::WorkflowTarget { scope, .. } => { empties(scope); },
    }
}

/// The two definitions behind it, whatever the arguments.
pub proof fn arguments_fixed(ver: nat, ty: CmdTy, args: Seq<Arg>)
    ensures
        void_args(ty, args) == (match ty {
            CmdTy::Call => args[4] == Arg::Opt(Some(seq![])) || args[5] == Arg::Opt(Some(seq![])) || args[6] == Arg::Opt(Some(seq![])),
            CmdTy::OneWayCall => args[4] == Arg::Opt(Some(seq![])) || args[5] == Arg::Opt(Some(seq![])) || args[6] == Arg::Opt(Some(seq![])),
            CmdTy::AttachInvocation => args.len() > 2 && args.last() == Arg::Opt(Some(seq![])),
            CmdTy::GetInvocationOutput => args.len() > 2 && args.last() == Arg::Opt(Some(seq![])),
            _ => false,
        }),
        unfit_args(ver, ty, args) == (match ty {
            CmdTy::Call => ver < 7 && !(args[5] == Arg::Opt(None) && args[6] == Arg::Opt(None)) || ver < 9 && args[7] != Arg::Num(0),
            CmdTy::OneWayCall => ver < 7 && !(args[5] == Arg::Opt(None) && args[6] == Arg::Opt(None)) || ver < 9 && args[7] != Arg::Num(0),
            CmdTy::AttachInvocation => args.len() > 2 && ver < 7 && args.last() != Arg::Opt(None),
            CmdTy::GetInvocationOutput => args.len() > 2 && ver < 7 && args.last() != Arg::Opt(None),
            _ => false,
        }),
{
}

/// Which arguments are refused: `t` is what a call or a send takes, `g` what an attach or an output query does.
pub proof fn refusals_fixed(ver: nat, t: CallTarget, g: Target, ty: CmdTy, args: Seq<Arg>)
    ensures
        void_args(CmdTy::Call, target_of(t)) == void_args(CmdTy::OneWayCall, target_of(t)),
        unfit_args(ver, CmdTy::Call, target_of(t)) == unfit_args(ver, CmdTy::OneWayCall, target_of(t)),
        void_args(CmdTy::Call, target_of(t)) == {
            ||| t.idempotency_key matches Some(x) && x.0@ == Seq::<u8>::empty()
            ||| t.scope matches Some(x) && x.0@ == Seq::<u8>::empty()
            ||| t.limit_key matches Some(x) && x.0@ == Seq::<u8>::empty()
        },
        unfit_args(ver, CmdTy::Call, target_of(t)) == {
            ||| ver < 7 && (t.scope is Some || t.limit_key is Some)
            ||| ver < 9 && t.affinity != 0
        },
        unfit_args(ver, CmdTy::AttachInvocation, g.m()) == unfit_args(ver, CmdTy::GetInvocationOutput, g.m()),
        void_args(CmdTy::AttachInvocation, g.m()) == void_args(CmdTy::GetInvocationOutput, g.m()),
        void_args(CmdTy::AttachInvocation, g.m()) == (match g {
            Target::InvocationId(_) => false,
            Target::IdempotentRequestTarget { scope, .. } => scope matches Some(x) && x.0@ == Seq::<u8>::empty(),
            Target::WorkflowTarget { scope, .. } => scope matches Some(x) && x.0@ == Seq::<u8>::empty(),
        }),
        unfit_args(ver, CmdTy::AttachInvocation, g.m()) == (match g {
            Target::InvocationId(_) => false,
            Target::IdempotentRequestTarget { scope, .. } => ver < 7 && scope is Some,
            Target::WorkflowTarget { scope, .. } => ver < 7 && scope is Some,
        }),
        // no other command has such an argument, a signal or a cancellation neither; the metadata of a failure is in the payload
        !(ty is Call) && !(ty is OneWayCall) && !(ty is AttachInvocation) && !(ty is GetInvocationOutput) ==> !void_args(ty, args) && !unfit_args(ver, ty, args),
{
}

pub proof fn answers_fixed(m: CoreVM, c: Core, o: Opts, f: Fut, w: Result<AwaitResponse, Error>, t: Result<Option<NotificationResult>, Error>, i: Result<u32, Error>, key: Bytes, h: nat,
    e: Option<Event>, x: RunExitResult, ok: bool, end: End, v: Value, why: Option<nat>)
    ensures
        awaited_it(c, f, w, e) == (if c.phase is Replay || c.phase is Live { e matches Some(Event::Poll { f: g, end, .. }) && g == f && says_end(w, end) } else { w is Err && refuses(c, e, None) }),
        says_end(w, end) == (match end {
            End::Ready => w matches Ok(AwaitResponse::AnyCompleted),
            End::Cancelled => w matches Ok(AwaitResponse::CancelSignalReceived),
            End::Run(h) => w matches Ok(AwaitResponse::ExecuteRun(g)) && g == h,
            End::Wait { input, run, .. } => w matches Ok(AwaitResponse::WaitingExternalProgress { waiting_input, waiting_run_proposal }) && waiting_input == input && waiting_run_proposal == run,
            End::Suspend(_) => w matches Err(e) && e.code == 599,
            End::Read(i) => w matches Ok(AwaitResponse::EphemeralNotificationReady(j)) && i == j,
            End::Fail(code) => w matches Err(e) && e.code == code,
        }),
        // the value that is returned is the value that the specification offers, and no other
        took_it(o, c, h, t, e) == ({
            &&& if c.phase is Replay || c.phase is Live { e == Some(Event::Take(h)) && t is Err == (offer(o, c, h) is Some && take_fails(o, c, h)) } else { t is Err && refuses(c, e, None) }
            &&& t matches Ok(v) ==> v.m() == offer(o, c, h)
        }),
        outcome_of(x, v) == (v == match x {
            RunExitResult::Success(s) => Value::Bytes(s.0@),
            RunExitResult::TerminalFailure(f) => Value::Failure(f.m()),
            RunExitResult::RetryableFailure { error, .. } => Value::Failure(ty::Failure { code: error.code as nat, message: error.message.0@, metadata: error.metadata.m() }),
        }),
        read_ends(c, key) == (c.phase is Replay || known_value(c.eager, key) is None && c.input_closed),
        read_bar(o) == (if o.ver < 8 { Some(573nat) } else { None }),
        read_done(c, key, why, ok, e) == (if why is None && (c.phase is Replay || c.phase is Live) { e == Some(Event::Read(key)) && ok == !read_ends(c, key) } else { !ok && refuses(c, e, why) }),
        read_it(m, key, i, e) == (read_done(m.core(), key, roomy(m, read_bar(m.opts())), i is Ok, e) && (i matches Ok(j) ==> j == m.core().next_read)),
        take_bar(c) == (if c.phase is Replay { Some(571nat) } else { None }),
        read_taken(c, h, t, e) == (if c.phase is Live { e == Some(Event::TakeRead(h)) && (t matches Ok(v) && v.m() == (if c.reads.dom().contains(h) { c.reads[h] } else { None })) }
            else { t is Err && refuses(c, e, take_bar(c)) }),
{
}

/// What becomes of the outcome of a closure. A failure that may be tried again is for the policy to judge, by the tries so far.
pub proof fn outcomes_fixed<P: RetryPolicy>(o: Opts, c: Core, h: nat, x: RunExitResult, p: P, clean: bool, ok: bool, e: Option<Event>, d: u64, b: bool)
    ensures
        failure_metadata(x) == (match x {
            RunExitResult::Success(_) => false, RunExitResult::TerminalFailure(f) => f.metadata.0@.len() > 0, RunExitResult::RetryableFailure { error, .. } => error.metadata.0@.len() > 0 }),
        executes(c, h) == (c.runs.dom().contains(h) && c.runs[h] && c.handles.dom().contains(h) && c.handles[h] is Completion),
        propose_bar(o, c, h, x, b) == (if o.ver < 6 && failure_metadata(x) || o.ver < 7 && b { Some(573nat) } else if c.phase is Live && !executes(c, h) { Some(571nat) } else { None }),
        tries_with(c, d) == (EntryRetryInfo {
            retry_count: (if c.tried.count >= 0xffff_ffff { 0xffff_ffff } else { c.tried.count + 1 }) as u32,
            retry_loop_duration: (if c.tried.count == 0 { d as int } else if c.tried.time + d >= 0xffff_ffff_ffff_ffff { 0xffff_ffff_ffff_ffff } else { c.tried.time + d }) as u64,
        }),
        proposed_it(o, c, h, x, p, clean, ok, e) == ({
            let why = propose_bar(o, c, h, x, p.pauses());
            if why is Some { !ok && refuses(c, e, why) } else if !(c.phase is Live) { e is None && ok == clean } else { settles_run(c, h, x, p, ok, e) }
        }),
        settles_run(c, h, x, p, ok, e) == ({
            let proposed = ok && (e matches Some(Event::Propose { handle, value }) && handle == h && outcome_of(x, value));
            match x {
                RunExitResult::RetryableFailure { error, attempt_duration } => match p.decides(tries_with(c, attempt_duration)) {
                    NextRetry::Retry(None) => !ok && e == Some(Event::Raise { code: error.code as nat, behavior: error.behavior.m(), delay: None }),
                    NextRetry::Retry(Some(d)) => !ok && e == Some(Event::Raise { code: error.code as nat, behavior: error.behavior.m(), delay: Some(d as nat) }),
                    NextRetry::Pause => !ok && e == Some(Event::Raise { code: error.code as nat, behavior: Behavior::Pause, delay: error.m().2 }),
                    NextRetry::FailAsTerminal => proposed,
                },
                _ => proposed,
            }
        }),
{
}

// ---------------------------------------------------------------
// The records
// ---------------------------------------------------------------

/// What the log says crossed, once and in order.
pub proof fn log_fixed(l: Log, x: Entry<RestateP>, p: Packet, ps: Seq<Packet>, me: int, a: Act)
    ensures
        rx(seq![]).len() == 0, rx(l.push(x)) == (match x { Entry::Recv(_, p) => rx(l).push(p), _ => rx(l) }),
        has_sent(l, p) == (exists|t: int| 0 <= t < l.len() && #[trigger] l[t] == Entry::<RestateP>::Send(p.dst, p)),
        all_sent(l, ps) == (forall|u: int| 0 <= u < ps.len() ==> has_sent(l, #[trigger] ps[u])),
        senders_named(l) == (forall|q: int| 0 <= q < l.len() && (#[trigger] l[q]) is Recv ==> l[q]->Recv_0 == l[q]->Recv_1.src),
        gained(me, a) == (match a { Act::Hear { no, idx, msg } => seq![Packet { src: 0, dst: me, no, idx, body: Body::Down(msg) }], _ => seq![] }),
{
    assert(l.push(x).drop_last() =~= l);
}

pub proof fn journal_fixed(j: Journal, s: Sdk, m: InMsg)
    ensures
        j.me() == j.log@.consts().0, j.opts() == j.log@.consts().1, j.node() == replay_from::<RestateP>(Node::Sdk(endpoint()), j.log@@),
        j.node() matches Node::Sdk(d) ==> j.sdk() == d,
        j.waiting() == j.sdk().cur.sent.skip(j.flushed@ as int),
        next_hear(s, m) == (Act::Hear { no: s.cur.no, idx: s.cur.received, msg: m }),
        j.inv() == ({
            &&& j.me() >= 1 && j.node() is Sdk && j.log@.start() == Node::Sdk(endpoint()) && j.log@.perm() is None
            &&& node_cert_from::<RestateP>(Node::Sdk(endpoint()), j.log@@, (j.me(), j.opts()))
            &&& log_inv_from::<RestateP>(Node::Sdk(endpoint()), j.log@@, (j.me(), j.opts())) && wf::<RestateP>(j.log@@) && fully_closed::<RestateP>(j.log@@)
            // what was handed in is what the log took, and what was handed out is in the log
            &&& j.input@@ == j.received@@ && j.received@@ == rx(j.log@@) && senders_named(j.log@@)
            &&& j.output@@ == j.sent@@ && all_sent(j.log@@, j.sent@@)
            &&& j.flushed@ <= j.sdk().cur.sent.len()
            &&& forall|i: int| 0 <= i < j.sdk().cur.sent.len() ==> has_sent(j.log@@, #[trigger] up_packets(j.me(), new_attempt(j.sdk().cur.no), j.sdk().cur.sent)[i])
        }),
{
}

pub proof fn action_fixed(a: Journal, b: Journal, x: Act, i: int)
    ensures
        b.did(a, x) == ({
            &&& b.inv() && b.log@.consts() == a.log@.consts() && log_grows::<RestateP>(a.log@@, b.log@@) && may(a.opts(), a.sdk(), x)
            &&& b.sdk() == then(a.opts(), a.sdk(), x)
            &&& b.received@@ == a.received@@ + gained(a.me(), x) && b.sent@@ == a.sent@@
            &&& b.flushed@ == if x is Start { 0 } else { a.flushed@ }
        }),
        leaving(a).len() == a.waiting().len(),
        0 <= i < a.waiting().len() ==> leaving(a)[i] == (Packet { src: a.me(), dst: 0, no: a.sdk().cur.no, idx: (a.flushed@ + i) as nat, body: Body::Up(a.waiting()[i]) }),
{
}

pub proof fn endpoint_fixed(x: Endpoint, y: Endpoint, e: Option<Event>, xs: Seq<Act>)
    ensures
        x.core() == x.vm.core(),
        x.inv() == ({
            &&& x.journal.inv() && x.vm.wf() && x.vm.core() == x.journal.sdk().cur.core && x.vm.opts() == x.journal.opts()
            &&& x.vm.context.output.buffer.m() == x.journal.waiting()
            &&& x.journal.sdk().cur.failed matches Some(code) ==> (x.vm.ending() matches Some(e) && e.0 == code)
        }),
        y.later(x) == ({
            &&& y.inv() && y.journal.log@.consts() == x.journal.log@.consts() && log_grows::<RestateP>(x.journal.log@@, y.journal.log@@)
            &&& x.journal.received@@.is_prefix_of(y.journal.received@@) && x.journal.sent@@.is_prefix_of(y.journal.sent@@)
        }),
        y.kept(x) == ends_once(x.vm, y.vm),
        y.did(x, e) == (y.later(x) && y.kept(x) && match e { None => y.journal == x.journal && y.core() == x.core(), Some(e) => !(e is Receive) && y.journal.did(x.journal, Act::Do(e)) }),
        y.acted(x, xs) == ({
            &&& y.kept(x)
            &&& y.journal.sdk() == after_acts(x.journal.opts(), x.journal.sdk(), xs) && all_may(x.journal.opts(), x.journal.sdk(), xs)
            &&& y.journal.flushed@ == x.journal.flushed@
            &&& y.journal.received@@ == x.journal.received@@ + all_gained(x.journal.me(), xs) && y.journal.sent@@ == x.journal.sent@@
        }),
{
}

pub proof fn frames_fixed(o: Opts, s: Sdk, me: int, xs: Seq<Act>, a: Act, frames: Seq<Frame>, f: Frame)
    ensures
        after_acts(o, s, seq![]) == s, after_acts(o, s, xs.push(a)) == then(o, after_acts(o, s, xs), a),
        all_may(o, s, seq![]), all_may(o, s, xs.push(a)) == (all_may(o, s, xs) && may(o, after_acts(o, s, xs), a)),
        all_gained(me, seq![]).len() == 0, all_gained(me, xs.push(a)) == all_gained(me, xs) + gained(me, a),
        read_as(f, a) == (match f {
            Frame::Message(m) => a matches Act::Hear { msg, .. } && msg == m.m(),
            Frame::Malformed(e) => a == Act::Do(Event::Raise { code: e.m().0, behavior: e.m().1, delay: e.m().2 }),
        }),
        frames_read(frames, xs) == (xs.len() <= frames.len() && forall|i: int| 0 <= i < xs.len() ==> read_as(frames[i], #[trigger] xs[i])),
{
    assert(xs.push(a).drop_last() =~= xs);
}

/// What arrives after an end without an error. The program is told of the first frame that no runtime sends then, and of no other.
pub proof fn late_fixed(o: Opts, m: InMsg, n: Option<nat>, f: Frame, frames: Seq<Frame>)
    ensures
        late(m) == (match m {
            InMsg::Note(_) => None, InMsg::RunAck(_) => None, InMsg::Ephemeral(_) => None,
            InMsg::Start { .. } => Some(571nat), InMsg::Cmd(_) => Some(571nat), InMsg::Other => Some(571nat), InMsg::Broken => Some(500nat),
        }),
        plainly(n) == (match n { Some(code) => Some((code, Behavior::Retry, None::<nat>)), None => None }),
        late_frame(o, f) == (match f {
            Frame::Message(m) => match late(m.m()) { Some(code) => Some((code, Behavior::Retry, None::<nat>)), None => None },
            Frame::Malformed(e) => Some((e.m().0, if e.code == 570 && o.ver >= 7 { o.on_mismatch } else { e.behavior.m() }, e.m().2)),
        }),
        late_error(o, seq![]) is None,
        frames.len() > 0 ==> late_error(o, frames) == (if late_frame(o, frames[0]) is Some { late_frame(o, frames[0]) } else { late_error(o, frames.skip(1)) }),
{
    if frames.len() > 0 { assert(frames.drop_first() =~= frames.skip(1)); }
}

// ---------------------------------------------------------------
// The claim
// ---------------------------------------------------------------

/// What the claim says of a replay (R2), and of which programs.
pub proof fn replays_fixed(o: Opts, r: Runtime, a: Attempt, x: Attempt, y: Attempt, e: Event, f: Fut, h: nat, arr: Seq<Note>, cmds: Seq<Cmd>, obs: Seq<Obs>)
    ensures
        good(o, a) == (r1(a) && r2(o, a) && r3(o, a)),
        r2(o, a) == (a.steady ==> all_told(o, a.arrived, a.issued, a.obs)
            && forall|i: int| 0 <= i < a.meanwhile.len() ==> (#[trigger] a.meanwhile[i]).out == Out::Is(false) || a.meanwhile[i].out == Out::Took(None)),
        all_told(o, arr, cmds, obs) == (forall|i: int| 0 <= i < obs.len() ==> told(o, follow(o, arr, obs.take(i)), arr, cmds, #[trigger] obs[i])),
        // an act of a program that keeps to its awaits
        advance(o, a, e).steady == (a.steady && match a.wait {
            None => true,
            Some((g, _)) => match e {
                Event::Poll { f, .. } => f == g,
                Event::Peek(h) => settles(g, h),
                Event::Take(h) => settles(g, h),
                Event::Ask { .. } => false, Event::Listen(_) => false, Event::Stop => false,
                Event::Receive(_) => true, Event::CloseInput => true, Event::Propose { .. } => true, Event::Raise { .. } => true, Event::Read(_) => true, Event::TakeRead(_) => true,
            },
        }),
        settles(f, h) == (forall|c: Core| #[trigger] eval(c, f) is Pending ==> state_of(c, h) is Pending),
        // the await stays open unless it was told that it has settled, or an ephemeral answer came before it was looked at
        e matches Event::Poll { f, end, .. } ==> (advance(o, a, e).wait is None
            == (end is Ready || end is Cancelled || end is Read && a.wait is None && !(eval(a.core, f) is Pending) && !(o.implicit && a.core.ready.dom().contains(NoteId::Signal(1))))),
        // two attempts at one journal
        replayed(o, r, x, y) == (x.steady && y.steady ==> forall|n: int| 0 <= n && #[trigger] same_acts(x.obs, y.obs, n)
            && follow(o, x.arrived, x.obs.take(n)).cmds <= recorded(r, x.no)
            ==> forall|i: int| 0 <= i < n ==> (#[trigger] x.obs[i]).out == y.obs[i].out),
        blamed(r, x, y) == (x.steady && y.steady && y.broke is Some && known(r, y.no) == recorded(r, x.no) && known(r, y.no) <= x.issued.len() ==> !repeats(y, x)),
{
    hide(told); hide(follow); hide(r1); hide(r3); hide(eval); hide(recorded); hide(known); hide(repeats); hide(outputs); hide(core_after); hide(diverges); hide(delivery); hide(killed);
}

/// The answers that `obs` leaves out: how an await was left that is open, what is asked about it, and what concerns an ephemeral read.
pub proof fn told_fixed(o: Opts, a: Attempt, e: Event)
    ensures
        match e {
            Event::Ask { ask, lax, used } => advance(o, a, e).obs == (match used { Some(u) => a.obs.push(Obs { op: Op::Ask(ask, lax), out: Out::Answer(u, a.core.next_handle), turns: 0 }), None => a.obs }),
            Event::Listen(name) => advance(o, a, e).obs == a.obs.push(Obs { op: Op::Listen(name), out: Out::Handle(a.core.next_handle), turns: 0 }),
            Event::Poll { f, turns, end } => {
                let n = turns + (match a.wait { Some((_, m)) => m, None => 0 });
                advance(o, a, e).obs == (match end {
                    End::Ready => a.obs.push(Obs { op: Op::Await(f), out: Out::Ready, turns: n }),
                    End::Cancelled => a.obs.push(Obs { op: Op::Await(f), out: Out::Cancelled, turns: n }),
                    End::Run(_) => a.obs, End::Wait { .. } => a.obs, End::Suspend(_) => a.obs, End::Read(_) => a.obs, End::Fail(_) => a.obs,
                })
            },
            Event::Peek(h) => {
                let x = Obs { op: Op::Peek(h), out: Out::Is(offer(o, a.core, h) is Some), turns: 0 };
                if a.wait matches Some((g, _)) && settles(g, h) { advance(o, a, e).obs == a.obs && advance(o, a, e).meanwhile == a.meanwhile.push(x) } else { advance(o, a, e).obs == a.obs.push(x) }
            },
            Event::Take(h) => !(offer(o, a.core, h) is Some && take_fails(o, a.core, h)) ==> {
                let x = Obs { op: Op::Take(h), out: Out::Took(offer(o, a.core, h)), turns: 0 };
                if a.wait matches Some((g, _)) && settles(g, h) { advance(o, a, e).obs == a.obs && advance(o, a, e).meanwhile == a.meanwhile.push(x) } else { advance(o, a, e).obs == a.obs.push(x) }
            },
            Event::Stop => a.core.phase is Live ==> advance(o, a, e).obs == a.obs.push(Obs { op: Op::Stop, out: Out::Stopped, turns: 0 }),
            _ => advance(o, a, e).obs == a.obs && advance(o, a, e).meanwhile == a.meanwhile,
        },
        !(e is Peek || e is Take) ==> advance(o, a, e).meanwhile == a.meanwhile,
{
    hide(settles); hide(outputs); hide(core_after); hide(diverges); hide(delivery); hide(killed); hide(offer);
}

/// The runs of the claim are what the endpoints' own histories say, at the boundary of every call.
pub proof fn runs_fixed(x: Calls, c: int, rt: Run, xs: Seq<Calls>, i: int, s: Sdk)
    ensures
        run_of(x).logs.len() == x.states.len(), run_of(x).sent.len() == x.states.len(), run_of(x).recvd.len() == x.states.len(), run_of(x).ts == x.ts, run_of(x).te == x.te,
        0 <= c < x.states.len() ==> run_of(x).logs[c] == x.states[c].journal.log@@ && run_of(x).sent[c] == x.states[c].journal.sent@@ && run_of(x).recvd[c] == x.states[c].journal.received@@,
        last(x) == x.states[x.ts.len() as int],
        runs(rt, xs).len() == xs.len() + 1, runs(rt, xs)[0] == rt, 1 <= i <= xs.len() ==> runs(rt, xs)[i] == run_of(xs[i - 1]),
        nodes(rt, xs).len() == xs.len() + 1, nodes(rt, xs)[0] == whole(rt), 1 <= i <= xs.len() ==> nodes(rt, xs)[i] == whole(run_of(xs[i - 1])),
        whole(rt).r == rt, whole(rt).keep.len() == rt.ts.len(), 0 <= c < rt.ts.len() ==> whole(rt).keep[c] == all_pos(rt.logs[c].len() as int),
        sdk_count(s) == s.past.len() + 1,
{
}

/// What the claim asks of the host: an endpoint begins empty and every step is a call; the runtime's run is a node's, and its
/// log is a behavior of the documented runtime.
pub proof fn premises_fixed(cfg: Config, i: int, x: Calls, rt: Run, b: Seq<Sys>)
    ensures
        calls_ok(cfg, i, x) == ({
            &&& x.states.len() == x.ts.len() + 1 && x.te.len() == x.ts.len()
            &&& x.states[0].inv() && x.states[0].journal.log@.consts() == (i, cfg.o)
            &&& x.states[0].journal.log@@.len() == 0 && x.states[0].journal.sent@@.len() == 0 && x.states[0].journal.received@@.len() == 0
            &&& forall|c: int| 0 <= c < x.ts.len() ==> (#[trigger] x.states[c + 1]).later(x.states[c])
            &&& gx::timing_ok(run_of(x))
        }),
        runtime_ok(cfg, rt) == ({
            &&& gx::node_ok::<RestateP, RestateWire>(RestateWire, cfg, 0, rt) && gx::timing_ok(rt)
            &&& node_cert_from::<RestateP>(Node::Rt(sys_init(cfg.n, cfg.input).rt), gx::final_log(rt), (0, cfg.o))
        }),
        reached(cfg, b) == ({
            &&& b.len() > 0 && b[0] == sys_init(cfg.n, cfg.input)
            &&& forall|k: int| 0 <= k < b.len() - 1 ==> #[trigger] sys_next(cfg.o, b[k], b[k + 1])
        }),
{
}

} // verus!
