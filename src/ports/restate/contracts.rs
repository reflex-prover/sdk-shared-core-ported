//! The contracts of the calls a host makes, of the retry policy it gives, and of the claim, said a second time. This file fails if
//! a contract is weakened or a precondition is strengthened there. `published.rs` says what the predicates used here mean.
use std::collections::VecDeque;
use vstd::prelude::*;
use super::base::*;
use super::context::{AwaitingOnPolicy, EntryRetryInfo};
use super::endpoint::*;
use super::errors::Error;
use super::exec_bridge::*;
use super::messages::*;
use super::progress::{tells_await, AwaitResponse};
use super::runs::{propose_bar, proposed_it, read_bar, stopped, take_bar, NextRetry, RetryPolicy, RunExitResult};
use super::vm::{ask_done, bar, refuses, reported, state_as, taken_as, tells_end, VMOptions, VmState};
use super::vm_log::*;
use crate::protocol::ghost_log_compose::node_cert_from;
use crate::protocol::ghost_log_core::{log_grows, replay_from};
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::Restate::types::*;
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;
use crate::protocol::Restate::props::*;
use crate::protocol::Restate::inv::*;
use crate::protocol::Restate::system::*;
use crate::protocol::Restate::outcome::*;
use crate::protocol::Restate::proto::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

// ---- the endpoint and its messages ----

pub fn endpoint_new(version: u32, options: VMOptions, ignore_payload_equality: bool, awaiting_on_policy: AwaitingOnPolicy, Ghost(me): Ghost<int>) -> (r: Endpoint)
    requires me >= 1,
    ensures
        r.inv(), r.journal.log@.consts().0 == me, r.journal.sdk() == (Sdk { past: seq![], cur: new_attempt(0) }),
        r.journal.log@@.len() == 0, r.journal.received@@.len() == 0, r.journal.sent@@.len() == 0,
        r.journal.opts().ver == version as nat, r.vm.options == options, r.journal.opts().lax == ignore_payload_equality,
        r.journal.opts().hints == awaiting_on_policy.m(), r.vm.ending() is None,
{
    Endpoint::new(version, options, ignore_payload_equality, awaiting_on_policy, Ghost(me))
}

/// A request arrives, or arrives after a crash: nothing is asked of what the endpoint was doing.
pub fn endpoint_start(x: &mut Endpoint, version: u32, options: VMOptions, ignore_payload_equality: bool, awaiting_on_policy: AwaitingOnPolicy, Ghost(no): Ghost<nat>)
    requires
        old(x).inv(), no > old(x).journal.sdk().cur.no,
        version == old(x).vm.context.negotiated_protocol_version, options == old(x).vm.options, ignore_payload_equality == old(x).journal.opts().lax,
        awaiting_on_policy.m() == old(x).journal.opts().hints,
    ensures
        x.later(*old(x)), x.journal.sent@@ == old(x).journal.sent@@, x.journal.received@@ == old(x).journal.received@@,
        x.journal.sdk() == (Sdk { past: old(x).journal.sdk().past.push(old(x).journal.sdk().cur), cur: new_attempt(no) }),
{
    let ghost y = *x;
    x.start(version, options, ignore_payload_equality, awaiting_on_policy, Ghost(no));
    proof { assert(y.journal.received@@ + Seq::<Packet>::empty() =~= y.journal.received@@); }
}

pub fn endpoint_notify_input(x: &mut Endpoint, frames: VecDeque<Frame>) -> (r: bool)
    requires old(x).inv(),
    ensures
        x.later(*old(x)), r == (frames@.len() > 0),
        exists|xs: Seq<Act>| #[trigger] frames_read(frames@, xs) && x.acted(*old(x), xs) && (xs.len() < frames@.len() ==> x.core().phase is Over),
        old(x).core().phase is Over && old(x).vm.ending() is None ==> x.vm.ending() == late_error(old(x).vm.opts(), frames@),
{
    hide(Endpoint::later);
    hide(Endpoint::acted);
    hide(Endpoint::inv);
    hide(frames_read);
    hide(late_error);
    x.notify_input(frames)
}

/// An attempt that is over is not told of it.
pub fn endpoint_notify_input_closed(x: &mut Endpoint)
    requires old(x).inv(),
    ensures x.did(*old(x), Some(Event::CloseInput)), old(x).core().phase is Over ==> x.vm.ending() == old(x).vm.ending(),
{
    x.notify_input_closed()
}

pub fn endpoint_notify_error(x: &mut Endpoint, error: Error)
    requires old(x).inv(),
    ensures exists|e: Option<Event>| #[trigger] x.did(*old(x), e) && reported(old(x).vm.opts(), old(x).core(), error, e),
        old(x).vm.ending() is None ==> x.vm.ending() == Some(taken_as(old(x).vm.opts(), error)),
{
    x.notify_error(error)
}

/// What leaves is what waited, all of it, in order; nothing waits then. It was the last of the attempt if and only if the attempt is over.
pub fn endpoint_take_output(x: &mut Endpoint) -> (r: Queue<OutMessage>)
    requires old(x).inv(),
    ensures
        x.later(*old(x)), x.core() == old(x).core(), x.journal.log@ == old(x).journal.log@, r.m() == old(x).journal.waiting(), x.vm.ending() == old(x).vm.ending(), x.vm.room() == old(x).vm.room(),
        x.journal.waiting().len() == 0,
        x.journal.sent@@ == old(x).journal.sent@@ + leaving(old(x).journal), x.journal.received@@ == old(x).journal.received@@,
        x.vm.context.output.is_closed == (x.core().phase is Over),
{
    x.take_output()
}

// ---- the calls of the program ----

pub fn endpoint_is_ready_to_execute(x: &Endpoint) -> (r: Result<bool, Error>)
    requires x.inv(),
    ensures
        !(x.core().phase is Over) ==> r == Ok::<bool, Error>(x.core().phase is Replay || x.core().phase is Live),
        x.core().phase is Over ==> (r matches Err(e) && e.m() == (match x.vm.ending() { Some(e) => e, None => (598nat, Behavior::Retry, None::<nat>) })),
{
    x.is_ready_to_execute()
}

pub fn endpoint_state(x: &Endpoint) -> (r: VmState)
    requires x.inv(),
    ensures r == state_as(x.core().phase),
{
    x.state()
}

pub fn endpoint_sys_input(x: &mut Endpoint) -> (r: Result<CommandMessage, Error>)
    requires old(x).inv(),
    ensures tells_end(old(x).vm, x.vm, r, bar(old(x).vm.opts(), old(x).core(), Ask::Input)),
        exists|e: Option<Event>| #[trigger] x.did(*old(x), e) && ask_done(old(x).vm.opts(), old(x).core(), Ask::Input, false, r is Ok, e),
        r matches Ok(m) ==> old(x).core().replay[0].cmd == Some(m.cmd()),
{
    x.sys_input()
}

pub fn endpoint_call(x: &mut Endpoint, call: Syscall) -> (r: Result<Answer, Error>)
    requires old(x).inv(),
    ensures tells_end(old(x).vm, x.vm, r, roomy(old(x).vm, bar(old(x).vm.opts(), old(x).core(), ask_of(call).0))),
        exists|e: Option<Event>| #[trigger] x.did(*old(x), e) && asked_it(old(x).vm, ask_of(call).0, ask_of(call).1, r is Ok, e),
        r matches Ok(a) ==> handles_of(a) == Seq::new(result_count(ask_of(call).0), |i: int| old(x).core().next_handle + i as nat)
            && a is Run == call is Run && (a matches Answer::Run(h) ==> h.replayed == has_note(old(x).core(), NoteId::Completion(old(x).core().next_cid))),
{
    x.call(call)
}

pub fn endpoint_sys_awakeable(x: &mut Endpoint) -> (r: Result<(u32, u32), Error>)
    requires old(x).inv(),
    ensures tells_end(old(x).vm, x.vm, r, roomy(old(x).vm, None)),
        exists|e: Option<Event>| #[trigger] x.did(*old(x), e) && listened(old(x).vm, None, r is Ok, e),
        r matches Ok(p) ==> p.0 == old(x).core().next_sid && p.1 == old(x).core().next_handle,
{
    x.sys_awakeable()
}

pub fn endpoint_create_signal_handle(x: &mut Endpoint, signal_name: Octets) -> (r: Result<u32, Error>)
    requires old(x).inv(),
    ensures tells_end(old(x).vm, x.vm, r, roomy(old(x).vm, None)),
        exists|e: Option<Event>| #[trigger] x.did(*old(x), e) && listened(old(x).vm, Some(signal_name.0@), r is Ok, e),
        r matches Ok(h) ==> h == old(x).core().next_handle,
{
    x.create_signal_handle(signal_name)
}

pub fn endpoint_do_await(x: &mut Endpoint, unresolved_future: UnresolvedFuture) -> (r: Result<AwaitResponse, Error>)
    requires old(x).inv(),
    ensures tells_await(old(x).vm, x.vm, r), exists|e: Option<Event>| #[trigger] x.did(*old(x), e) && awaited_it(old(x).core(), fut(unresolved_future), r, e),
{
    x.do_await(unresolved_future)
}

pub fn endpoint_is_completed(x: &mut Endpoint, handle: u32) -> (r: bool)
    requires old(x).inv(),
    ensures
        r == ((old(x).core().phase is Replay || old(x).core().phase is Live) && offer(old(x).vm.opts(), old(x).core(), handle as nat) is Some),
        x.did(*old(x), if old(x).core().phase is Replay || old(x).core().phase is Live { Some(Event::Peek(handle as nat)) } else { None }), x.vm.ending() == old(x).vm.ending(),
{
    x.is_completed(handle)
}

pub fn endpoint_take_notification(x: &mut Endpoint, handle: u32) -> (r: Result<Option<NotificationResult>, Error>)
    requires old(x).inv(),
    ensures tells_end(old(x).vm, x.vm, r, None), exists|e: Option<Event>| #[trigger] x.did(*old(x), e) && took_it(old(x).vm.opts(), old(x).core(), handle as nat, r, e),
{
    x.take_notification(handle)
}

pub fn endpoint_ephemeral_state_get(x: &mut Endpoint, key: Octets) -> (r: Result<u32, Error>)
    requires old(x).inv(),
    ensures tells_end(old(x).vm, x.vm, r, roomy(old(x).vm, read_bar(old(x).vm.opts()))), exists|e: Option<Event>| #[trigger] x.did(*old(x), e) && read_it(old(x).vm, key.0@, r, e),
{
    x.ephemeral_state_get(key)
}

pub fn endpoint_take_ephemeral_notification(x: &mut Endpoint, completion_id: u32) -> (r: Result<Option<NotificationResult>, Error>)
    requires old(x).inv(),
    ensures tells_end(old(x).vm, x.vm, r, take_bar(old(x).core())), exists|e: Option<Event>| #[trigger] x.did(*old(x), e) && read_taken(old(x).core(), completion_id as nat, r, e),
{
    x.take_ephemeral_notification(completion_id)
}

pub fn endpoint_sys_end(x: &mut Endpoint) -> (r: Result<(), Error>)
    requires old(x).inv(),
    ensures tells_end(old(x).vm, x.vm, r, None), exists|e: Option<Event>| #[trigger] x.did(*old(x), e) && stopped(old(x).core(), old(x).vm.ending() is None, r is Ok, e),
{
    x.sys_end()
}

// ---- the retry policy ----

/// The host's policy, whatever it answers, as long as it is a function of what it is asked. If `RetryPolicy` asked for more, `Policy` would not meet it.
pub trait HostPolicy {
    spec fn answer(&self, retry_info: EntryRetryInfo) -> NextRetry;

    spec fn may_pause(&self) -> bool;

    fn next(&self, retry_info: EntryRetryInfo) -> (r: NextRetry)
        ensures r == self.answer(retry_info);

    fn asks_to_pause(&self) -> (r: bool)
        ensures r == self.may_pause();
}

pub struct Policy<H: HostPolicy>(pub H);

impl<H: HostPolicy> RetryPolicy for Policy<H> {
    open spec fn decides(&self, retry_info: EntryRetryInfo) -> NextRetry { self.0.answer(retry_info) }

    open spec fn pauses(&self) -> bool { self.0.may_pause() }

    fn next_retry(&self, retry_info: EntryRetryInfo) -> (r: NextRetry) { self.0.next(retry_info) }

    fn should_pause_on_max_attempts(&self) -> (r: bool) { self.0.asks_to_pause() }
}

pub fn endpoint_propose_run_completion<H: HostPolicy>(x: &mut Endpoint, notification_handle: u32, value: RunExitResult, policy: H) -> (r: Result<(), Error>)
    requires old(x).inv(),
    ensures
        tells_end(old(x).vm, x.vm, r, propose_bar(old(x).vm.opts(), old(x).core(), notification_handle as nat, value, policy.may_pause())),
        exists|e: Option<Event>| #[trigger] x.did(*old(x), e)
            && proposed_it(old(x).vm.opts(), old(x).core(), notification_handle as nat, value, Policy(policy), old(x).vm.ending() is None, r is Ok, e),
{
    x.propose_run_completion(notification_handle, value, &Policy(policy))
}

// ---- the tables ----

/// A table holds, for a key, what was last put there.
pub fn table_holds(k: u32, l: u32, v: NotificationResult) -> (r: (Table<u32, NotificationResult>, bool))
    ensures
        r.0.m().dom().contains(l as nat) == (l == k), l == k ==> r.0.m()[l as nat] == v.m(), r.1 == (l == k),
{
    let mut t = Table::new();
    t.insert(k, v);
    let b = t.contains_key(&l);
    (t, b)
}

pub fn table_get<'a>(t: &'a Table<u32, NotificationResult>, k: u32) -> (r: Option<&'a NotificationResult>)
    ensures r is Some <==> t.m().dom().contains(k as nat), r matches Some(v) ==> v.m() == t.m()[k as nat],
{
    t.get(&k)
}

pub fn table_change(t: &mut Table<u32, NotificationResult>, k: u32, v: Option<NotificationResult>) -> (r: Option<NotificationResult>)
    ensures
        v matches Some(v) ==> t.m() == old(t).m().insert(k as nat, v.m()) && r is None,
        v is None ==> t.m() == old(t).m().remove(k as nat) && (r is Some <==> old(t).m().dom().contains(k as nat)) && (r matches Some(x) ==> x.m() == old(t).m()[k as nat]),
{
    match v { Some(v) => { t.insert(k, v); None }, None => t.remove(&k) }
}

// ---- the claim ----

/// One attempt. What the claim needs is written out: the endpoint began empty, and `later` holds of every call.
pub proof fn stated_attempt(cfg: Config, i: int, x: Calls, c: int, k: int)
    requires
        x.states.len() == x.ts.len() + 1, x.te.len() == x.ts.len(),
        x.states[0].inv(), x.states[0].journal.log@.consts() == (i, cfg.o),
        x.states[0].journal.log@@.len() == 0, x.states[0].journal.sent@@.len() == 0, x.states[0].journal.received@@.len() == 0,
        forall|c: int| 0 <= c < x.ts.len() ==> (#[trigger] x.states[c + 1]).later(x.states[c]),
        gx::timing_ok(run_of(x)),
        0 <= c < x.states.len(), 0 <= k <= x.states[c].journal.sdk().past.len(),
    ensures
        good(cfg.o, if k == x.states[c].journal.sdk().past.len() { x.states[c].journal.sdk().cur } else { x.states[c].journal.sdk().past[k] }),
{
    theorem_exec_attempt(cfg, i, x, c, k);
}

/// The invocation. The endpoints as above, the runtime as documented, the transport as `net_ok` says.
pub proof fn stated_invocation(cfg: Config, rt: Run, xs: Seq<Calls>) -> (b: Seq<Sys>)
    requires
        xs.len() == cfg.n,
        forall|i: int| 1 <= i <= xs.len() ==> calls_ok(cfg, i, #[trigger] xs[i - 1]),
        gx::node_ok::<RestateP, RestateWire>(RestateWire, cfg, 0, rt), gx::timing_ok(rt),
        node_cert_from::<RestateP>(Node::Rt(sys_init(cfg.n, cfg.input).rt), gx::final_log(rt), (0, cfg.o)),
        gx::net_ok::<RestateP, RestateWire>(RestateWire, cfg, runs(rt, xs)),
    ensures
        b.len() > 0, b[0] == sys_init(cfg.n, cfg.input), forall|k: int| 0 <= k < b.len() - 1 ==> #[trigger] sys_next(cfg.o, b[k], b[k + 1]),
        b.last().sdks.len() == xs.len(),
        forall|i: int| 1 <= i <= xs.len() ==> #[trigger] b.last().sdks[i - 1] == xs[i - 1].states[xs[i - 1].ts.len() as int].journal.sdk(),
        Node::Rt(b.last().rt) == replay_from::<RestateP>(Node::Rt(sys_init(cfg.n, cfg.input).rt), gx::final_log(rt)),
        forall|i: int, k: int| #[trigger] has(b.last(), i, k) ==> good(cfg.o, att(b.last(), i, k)),
        forall|i: int, k: int, id: NoteId| #![trigger has(b.last(), i, k), delivered(b.last().rt, att(b.last(), i, k), id)]
            has(b.last(), i, k) ==> delivered(b.last().rt, att(b.last(), i, k), id),
        forall|i: int, k: int| #[trigger] has(b.last(), i, k) && on_stream(b.last().rt, i, att(b.last(), i, k)) ==> silent(b.last().rt, att(b.last(), i, k)),
        forall|i: int, k: int, j: int, l: int| #[trigger] has(b.last(), i, k) && #[trigger] has(b.last(), j, l) ==> in_line(cfg.o, b.last(), i, k, j, l),
{
    hide(good);
    hide(delivered);
    hide(silent);
    hide(in_line);
    hide(on_stream);
    hide(sys_next);
    hide(calls_ok);
    hide(gx::node_ok);
    hide(gx::net_ok);
    hide(gx::timing_ok);
    hide(node_cert_from);
    let b = theorem_exec_restate(cfg, rt, xs);
    assert forall|i: int| 1 <= i <= xs.len() implies #[trigger] b.last().sdks[i - 1] == xs[i - 1].states[xs[i - 1].ts.len() as int].journal.sdk() by {
        assert(b.last().sdks[i - 1] == last(xs[i - 1]).journal.sdk());
    }
    b
}

} // verus!
