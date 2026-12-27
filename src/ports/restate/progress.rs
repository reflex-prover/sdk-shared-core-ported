//! `do_await` (`vm/mod.rs`) and `DoProgress` (`transitions/async_results.rs`).
use vstd::prelude::*;
use super::async_results_state::*;
use super::base::*;
use super::calls::*;
use super::context::*;
use super::errors::*;
use super::messages::*;
use super::resolve::*;
use super::turns::*;
use super::vm::*;
use super::walk::*;
use crate::protocol::Restate::types::{cancel_handle, cancel_id, Bytes, Cmd, Fut, NoteId, OutMsg, Opts, Tree, Value};
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub enum AwaitResponse {
    /// Any of the futures in the tree completed.
    AnyCompleted,
    /// There isn't enough information to make progress.
    WaitingExternalProgress { waiting_input: bool, waiting_run_proposal: bool },
    /// The SDK should execute a pending run
    ExecuteRun(u32),
    /// Returned only when [ImplicitCancellationOption::Enabled].
    CancelSignalReceived,
    /// An ephemeral notification can be taken.
    EphemeralNotificationReady(u32),
}

/// The host is told how the call ended.
pub open spec fn says_end(r: Result<AwaitResponse, Error>, e: End) -> bool {
    match e {
        End::Ready => r matches Ok(AwaitResponse::AnyCompleted),
        End::Cancelled => r matches Ok(AwaitResponse::CancelSignalReceived),
        End::Run(h) => r matches Ok(AwaitResponse::ExecuteRun(g)) && g == h,
        End::Wait { input, run, .. } => r matches Ok(AwaitResponse::WaitingExternalProgress { waiting_input, waiting_run_proposal }) && waiting_input == input && waiting_run_proposal == run,
        End::Suspend(_) => r matches Err(e) && e.code == 599,
        End::Read(i) => r matches Ok(AwaitResponse::EphemeralNotificationReady(j)) && i == j,
        End::Fail(code) => r matches Err(e) && e.code == code,
    }
}

/// `y` is where `n` turns at `f` lead from `c`.
pub open spec fn at(o: Opts, c: Core, out: Seq<OutMsg>, f: Fut, n: nat, y: CoreVM) -> bool {
    &&& y.wf() && y.opts() == o && runs_code(c) && runs_code(y.core()) && !(c.phase is Live && answered(c))
    &&& y.core() == goes(o, c, f, n) && keeps(o, c, f, n) && y.out() == out + goes_out(o, c, f, n)
}

/// The call is over.
pub open spec fn polled(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, f: Fut, r: Result<AwaitResponse, Error>) -> bool {
    &&& exists|turns: nat, end: End| #[trigger] told(o, c, out, y, Some(Event::Poll { f, turns, end })) && says_end(r, end)
    &&& says_over(y, r)
}

/// The attempt was not over. If it is now, the caller has the error it ended with; a suspension ends it without one, and the call fails with 599.
pub open spec fn says_over(y: CoreVM, r: Result<AwaitResponse, Error>) -> bool {
    match r {
        Ok(_) => y.ending() is None,
        Err(e) => y.phase() is Over && y.out().len() > 0 && y.ending() == last_error(y.out())
            && if y.out().last() is Suspend { plain(e, 599) } else { y.ending() == Some(e.m()) },
    }
}

/// `tells_end` for an await.
pub open spec fn tells_await(x: CoreVM, y: CoreVM, r: Result<AwaitResponse, Error>) -> bool {
    if runs_code(x.core()) { says_over(y, r) && same_room(x, y) } else { tells_end(x, y, r, None) }
}

proof fn lemma_polled(o: Opts, c: Core, out: Seq<OutMsg>, x: Core, xout: Seq<OutMsg>, y: CoreVM, f: Fut, n: nat, e: End, r: Result<AwaitResponse, Error>)
    requires
        x == goes(o, c, f, n), keeps(o, c, f, n), xout == out + goes_out(o, c, f, n), runs_code(c), !(c.phase is Live && answered(c)),
        ends(o, x, f, e), y.wf(), y.opts() == o, y.core() == ended(x, e), y.out() == xout + ended_out(o, e), says_end(r, e), says_over(y, r),
    ensures polled(o, c, out, y, f, r),
{
    assert(y.out() =~= out + (goes_out(o, c, f, n) + ended_out(o, e)));
    assert(told(o, c, out, y, Some(Event::Poll { f, turns: n, end: e })));
}

impl CoreVM {
    /// `do_transition(DoProgress(unresolved_future))`. The ghost result: how many notifications it looked at, and how it ended.
    #[verifier::spinoff_prover]
    // [port, T1, T2, T7, T8]
    fn _do_progress(&mut self, unresolved_future: UnresolvedFuture) -> (r: (Result<AwaitResponse, Error>, Ghost<(nat, End)>))
        requires old(self).wf(), runs_code(old(self).core()),
        ensures self.room() == old(self).room(), ({
            let (o, w, (k, e)) = (old(self).opts(), fut(unresolved_future), r.1@);
            let d = looks(old(self).core(), k);
            &&& self.wf() && self.opts() == o && says_over(*self, r.0)
            &&& forall|j: nat| j < k ==> eval(#[trigger] looks(old(self).core(), j), w) is Pending && looks(old(self).core(), j).queue.len() > 0
            &&& says_end(r.0, e) && self.core() == ended(d, e) && self.out() == old(self).out() + ended_out(o, e)
            &&& if r.0 matches Ok(AwaitResponse::AnyCompleted) { e is Ready && !(eval(d, w) is Pending) } else { !(e is Ready) && eval(d, w) is Pending && d.queue.len() == 0 && stops(o, d, w, e) }
        }),
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let ghost u0 = unresolved_future;
        let ghost w = fut(unresolved_future);
        proof { assert(out + Seq::<OutMsg>::empty() =~= out); }
        let (res, Ghost(k)) = self.async_results.try_resolve_future(unresolved_future, Ghost(c));
        proof { lemma_looks_kept(c, k); }
        let ghost d = looks(c, k);
        proof { assert(self.core() == d); assert(self.opts() == o); }
        let pending = match res {
            ResolveFutureResult::WaitExternalInput(p) => p,
            // We're good, let's give back control to user code
            ResolveFutureResult::AnyCompleted => return (Ok(AwaitResponse::AnyCompleted), Ghost((k, End::Ready))),
        };
        if !self.is_processing() {
            // This assertion proves the user mutated the code, adding an await point.
            let e = self.fail(uncompleted_do_progress_during_replay());
            proof { assert(self.out() =~= out + error(o, 570)); }
            return (Err(e), Ghost((k, End::Fail(570))));
        }
        proof { assert forall|h: nat| #[trigger] leaf(w, h) implies h <= u32::MAX by { lemma_leaf_small(u0, h); } }
        let (r, Ghost(e)) = self.wait_for(pending, Ghost(w));
        (r, Ghost((k, e)))
    }

    /// The rest of `_do_progress`: the journal is behind, and `w` waits for something that has not come.
    #[verifier::spinoff_prover]
    // [port, T1, T2, T7, T8]
    fn wait_for(&mut self, pending: PendingFuture, Ghost(w): Ghost<Fut>) -> (r: (Result<AwaitResponse, Error>, Ghost<End>))
        requires
            old(self).wf(), old(self).core().phase is Live, left_of(old(self).core(), w, pending), forall|h: nat| #[trigger] leaf(w, h) ==> h <= u32::MAX,
        ensures self.room() == old(self).room(), ({
            let (o, d, e) = (old(self).opts(), old(self).core(), r.1@);
            &&& self.wf() && self.opts() == o && says_over(*self, r.0)
            &&& says_end(r.0, e) && self.core() == ended(d, e) && self.out() == old(self).out() + ended_out(o, e)
            &&& !(r.0 matches Ok(AwaitResponse::AnyCompleted)) && !(e is Ready) && stops(o, d, w, e)
        }),
    {
        hide(trims); hide(would); hide(tells);
        let ghost (o, d, out) = (self.opts(), self.core(), self.out());
        proof { assert(out + Seq::<OutMsg>::empty() =~= out); }
        let PendingFuture { future: unresolved_future, handles: awaiting_on_handles, resolvable_by_run_acks } = pending;

        // We couldn't find any notification for the given ids, let's check if there's some run to execute
        if let Some(run_to_execute) = self.run_state.try_execute_run(&awaiting_on_handles) {
            proof {
                assert(waits_on(d, w, run_to_execute));
                assert(some_run(d, w, false));
            }
            return (Ok(AwaitResponse::ExecuteRun(run_to_execute)), Ghost(End::Run(run_to_execute as nat)));
        }

        // Maybe any of the handles in the awaiting on set is executing?
        let waiting_run_proposal = self.run_state.any_executing_in_this_set(&awaiting_on_handles);
        proof { lemma_runs_awaited(d, *old(self), awaiting_on_handles@, w, waiting_run_proposal); }

        // Check suspension condition
        if self.context.input_is_closed {
            // Some ephemeral command is waiting for its notification, which will never arrive now.
            if self.ephemeral_commands.has_in_flight() {
                let e = self.fail(input_closed_while_waiting_ephemeral_notifications());
                proof { assert(self.out() =~= out + error(o, 500)); }
                return (Err(e), Ghost(End::Fail(500)));
            }

            // Some run still executing; it's not time to suspend yet!
            if waiting_run_proposal {
                return (Ok(AwaitResponse::WaitingExternalProgress { waiting_input: false, waiting_run_proposal: true }),
                    Ghost(End::Wait { input: false, run: true, hint: None }));
            }

            let Ghost(t) = self.suspend_on(unresolved_future, Ghost(w));
            return (Err(suspended()), Ghost(End::Suspend(t)));
        }

        // We consider ourselves not suspendable if we're either executing any run,
        // or the current future is resolvable by run acks
        let waiting_useful_run_work = self.run_state.any_executing() || resolvable_by_run_acks;
        proof { assert(waiting_useful_run_work == at_work(d, w)); }
        let Ghost(hint) = self.notify_awaiting_on(awaiting_on_handles, unresolved_future, waiting_useful_run_work, Ghost(w));

        // Nothing else can be done, we need more input
        (Ok(AwaitResponse::WaitingExternalProgress { waiting_input: true, waiting_run_proposal }),
            Ghost(End::Wait { input: true, run: waiting_run_proposal, hint }))
    }

    // [port, T7]
    fn suspend_on(&mut self, unresolved_future: UnresolvedFuture, Ghost(w): Ghost<Fut>) -> (t: Ghost<Tree>)
        requires old(self).wf(), old(self).core().phase is Live, trims(old(self).core(), w, fut(unresolved_future)),
        ensures
            self.wf(), self.opts() == old(self).opts(), self.core() == over(old(self).core()), self.ending() is None, self.room() == old(self).room(),
            self.out() == old(self).out() + seq![OutMsg::Suspend(t@)], self.out().len() > 0, self.out().last() == OutMsg::Suspend(t@), tells(old(self).core(), w, t@),
    {
        let ghost d = self.core();
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
        let ghost t = tree(awaiting_on);
        proof { lemma_tells(d, w, fut(unresolved_future)); assert(t == wire(d.handles, fut(unresolved_future))); }
        self.hit_suspension_point(awaiting_on);
        proof { assert(self.out() =~= old(self).out() + seq![OutMsg::Suspend(t)]); }
        Ghost(t)
    }

    // [port, T7]
    fn notify_awaiting_on(&mut self, awaiting_on_handles: Vec<u32>, unresolved_future: UnresolvedFuture, waiting_useful_run_work: bool, Ghost(w): Ghost<Fut>) -> (h: Ghost<Option<(Tree, bool)>>)
        requires
            old(self).wf(), old(self).core().phase is Live, trims(old(self).core(), w, fut(unresolved_future)), waiting_useful_run_work == at_work(old(self).core(), w),
            forall|h: u32| #[trigger] awaiting_on_handles@.contains(h) <==> waits_on(old(self).core(), w, h), forall|h: nat| #[trigger] leaf(w, h) ==> h <= u32::MAX,
        ensures
            self.wf(), self.opts() == old(self).opts(), self.core() == old(self).core(), self.ending() is None, hints(self.opts(), self.core(), w, h@),
            self.out() == old(self).out() + (match h@ { Some((t, b)) => seq![OutMsg::AwaitingOn(t, b)], None => seq![] }),
    {
        hide(at_work); hide(tells); hide(trims);
        let ghost (d, out) = (self.core(), self.out());
        proof { lemma_any_awaited(d, awaiting_on_handles@, w); assert(out + Seq::<OutMsg>::empty() =~= out); }
        // Before returning, let's see if we need to send AwaitingOnMessage.
        let ghost mut hint = None;
        if self.context.negotiated_protocol_version >= V7
            && awaiting_on_handles.len() != 0
            && match self.context.awaiting_on_policy {
                AwaitingOnPolicy::SendAlways => true,
                AwaitingOnPolicy::DontSendWhenExecutingRun => !waiting_useful_run_work,
                AwaitingOnPolicy::DontSend => false,
            }
        {
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
            proof {
                hint = Some((tree(awaiting_on), waiting_useful_run_work));
                lemma_tells(d, w, fut(unresolved_future));
                assert(tree(awaiting_on) == wire(d.handles, fut(unresolved_future)));
            }
            self.context.output.send(OutMessage::AwaitingOn { awaiting_on, executing_side_effects: waiting_useful_run_work });
            proof { assert(self.out() =~= out + seq![OutMsg::AwaitingOn(hint->Some_0.0, hint->Some_0.1)]); }
        }
        Ghost(hint)
    }

    /// `HitSuspensionPoint`
    // [port, T1, T8]
    fn hit_suspension_point(&mut self, awaiting_on: Future)
        requires old(self).wf(), old(self).phase() is Live,
        ensures self.wf(), self.opts() == old(self).opts(), self.core() == over(old(self).core()), self.out() == old(self).out().push(OutMsg::Suspend(tree(awaiting_on))), self.ending() is None, self.room() == old(self).room(),
    {
        self.context.output.send(OutMessage::Suspension { awaiting_on });
        self.context.output.send_eof();
        self.last_transition = Ok(State::Closed);
    }

    // [port, T4, T7]
    pub fn do_await(&mut self, unresolved_future: UnresolvedFuture) -> (r: Result<AwaitResponse, Error>)
        requires old(self).wf(),
        ensures
            tells_await(*old(self), *self, r),
            runs_code(old(self).core()) ==> polled(old(self).opts(), old(self).core(), old(self).out(), *self, fut(unresolved_future), r),
            !runs_code(old(self).core()) ==> r is Err && refused_call(old(self).opts(), old(self).core(), old(self).out(), *self, None),
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let ghost f = fut(unresolved_future);
        proof { assert(out + Seq::<OutMsg>::empty() =~= out); }
        // Ephemeral notifications take precedence over anything else
        if self.is_processing() {
            if let Some(completion_id) = self.ephemeral_commands.any_ready() {
                proof {
                    assert(answered(c));
                    let end = End::Read(completion_id as nat);
                    assert(goes_out(o, c, f, 0) + ended_out(o, end) =~= Seq::empty());
                    assert(told(o, c, out, *self, Some(Event::Poll { f, turns: 0, end })));
                }
                return Ok(AwaitResponse::EphemeralNotificationReady(completion_id));
            }
        }
        self.expect_running()?;
        proof { assert(at(o, c, out, f, 0, *self)); }

        let implicit = self.is_implicit_cancellation_enabled();
        let watching = if implicit { with_cancellation(unresolved_future, Ghost(o)) } else { unresolved_future };
        let ghost w = fut(watching);
        proof { assert(w == with_cancel(o, f)); }
        let ghost x = *self;
        let (res, Ghost(p)) = self._do_progress(watching);
        proof { lemma_first_progress(o, c, out, f, w, x, *self, res, p.0, p.1); }
        match res {
            Ok(AwaitResponse::AnyCompleted) => {
                // If it's cancel signal, then let's go on with the cancellation logic
                if implicit && self._is_completed(CANCEL_NOTIFICATION_HANDLE) {
                    self.cancel(Ghost(o), Ghost(c), Ghost(out), Ghost(f), Ghost(p.0))
                } else {
                    proof { lemma_polled(o, c, out, self.core(), self.out(), *self, f, p.0, End::Ready, res); }
                    Ok(AwaitResponse::AnyCompleted)
                }
            },
            res => res,
        }
    }

    /// The cancellation logic of `do_await`: learn the ids of the calls to cancel, cancel them, and tell the program.
    // [port, T3, T7]
    fn cancel(&mut self, Ghost(o): Ghost<Opts>, Ghost(c): Ghost<Core>, Ghost(out): Ghost<Seq<OutMsg>>, Ghost(f): Ghost<Fut>, Ghost(n0): Ghost<nat>) -> (r: Result<AwaitResponse, Error>)
        requires at(o, c, out, f, n0, *old(self)), cancelling(o, old(self).core()),
        ensures polled(o, c, out, *self, f, r), same_room(*old(self), *self),
    {
        // Loop once over the tracked invocation ids to resolve the unresolved ones
        let (res, Ghost(n)) = self.learn_children(Ghost(o), Ghost(c), Ghost(out), Ghost(f), Ghost(n0));
        if let Some(res) = res { return res; }

        // Now we got all the invocation IDs, let's cancel!
        let (res, Ghost(n)) = self.cancel_children(Ghost(o), Ghost(c), Ghost(out), Ghost(f), Ghost(n));
        if let Err(e) = res { return Err(e); }

        // Flip the cancellation
        let ghost d = self.core();
        proof { lemma_unknown_child(d.children, 0); }
        let _ = self.async_results.take_handle(CANCEL_NOTIFICATION_HANDLE, Ghost(d));
        proof {
            assert(self.out() + ended_out(o, End::Cancelled) =~= self.out());
            assert(self.core() == take(d, cancel_handle()));
            lemma_polled(o, c, out, d, self.out(), *self, f, n, End::Cancelled, Ok(AwaitResponse::CancelSignalReceived));
        }

        // Done
        Ok(AwaitResponse::CancelSignalReceived)
    }

    /// The first loop of `cancel`. `Some` is the answer of the whole call.
    #[verifier::spinoff_prover]
    // [port, T3, T7]
    fn learn_children(&mut self, Ghost(o): Ghost<Opts>, Ghost(c): Ghost<Core>, Ghost(out): Ghost<Seq<OutMsg>>, Ghost(f): Ghost<Fut>, Ghost(n0): Ghost<nat>) -> (r: (Option<Result<AwaitResponse, Error>>, Ghost<nat>))
        requires at(o, c, out, f, n0, *old(self)), cancelling(o, old(self).core()),
        ensures
            self.room() == old(self).room(),
            r.0 matches Some(r) ==> polled(o, c, out, *self, f, r),
            r.0 is None ==> at(o, c, out, f, r.1@, *self) && cancelling(o, self.core())
                && forall|j: int| 0 <= j < self.core().children.len() ==> (#[trigger] self.core().children[j]).id is Some,
    {
        let ghost mut n = n0;
        let len = self.tracked_invocation_ids.0.len();
        let mut i = 0;
        while i < len
            invariant
                at(o, c, out, f, n, *self), cancelling(o, self.core()), len == self.tracked_invocation_ids.0@.len(), i <= len, self.room() == old(self).room(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.core().children[j]).id is Some,
            decreases len - i,
        {
            if self.tracked_invocation_ids.0[i].is_resolved() {
                proof { assert(self.core().children[i as int].id is Some); }
                i += 1;
                continue;
            }

            let handle = self.tracked_invocation_ids.0[i].handle;
            let ghost x = *self;
            proof { lemma_unknown_child(x.core().children, i as int); }

            // Try to resolve it
            let (res, Ghost(p)) = self._do_progress(UnresolvedFuture::Single(handle));
            proof { lemma_child_progress(o, c, out, f, n, x, *self, i as int, handle, res, p.0, p.1); }
            match res {
                Ok(AwaitResponse::AnyCompleted) => {
                    proof { n = n + p.0; }
                    let ghost d = self.core();
                    proof { lemma_unknown_child(d.children, i as int); }
                    match self.async_results.copy_handle(handle, Ghost(d)) {
                        Some(NotificationResult::InvocationId(invocation_id)) => {
                            // This handle is resolved
                            let ghost t = invocation_id.m();
                            self.tracked_invocation_ids.0.set(i, TrackedInvocationId { handle, invocation_id: Some(invocation_id) });
                            proof {
                                assert(turn(o, d, f) == Turn::Learn(i as int, t));
                                lemma_goes_one(o, c, f, n);
                                assert(self.tracked_invocation_ids.m() =~= d.children.update(i as int, Child { id: Some(t), ..d.children[i as int] }));
                                assert(self.core() == go(o, d, f));
                                assert(self.out() =~= out + goes_out(o, c, f, n + 1));
                                n = n + 1;
                            }
                        },
                        // [fix F3] Reject a completion of a tracked handle that carries no invocation id.
                        _ => {
                            let ghost xout = self.out();
                            let e = self.fail(unexpected_state());
                            proof {
                                assert(self.out() =~= xout + error(o, 571));
                                lemma_polled(o, c, out, d, xout, *self, f, n, End::Fail(571), Err(e));
                            }
                            return (Some(Err(e)), Ghost(n));
                        },
                    }
                },
                res => return (Some(res), Ghost(n)),
            }
            i += 1;
        }
        (None, Ghost(n))
    }

    /// The second loop of `cancel`.
    #[verifier::spinoff_prover]
    // [port, T3, T6, T7]
    fn cancel_children(&mut self, Ghost(o): Ghost<Opts>, Ghost(c): Ghost<Core>, Ghost(out): Ghost<Seq<OutMsg>>, Ghost(f): Ghost<Fut>, Ghost(n0): Ghost<nat>) -> (r: (Result<(), Error>, Ghost<nat>))
        requires at(o, c, out, f, n0, *old(self)), cancelling(o, old(self).core()), forall|j: int| 0 <= j < old(self).core().children.len() ==> (#[trigger] old(self).core().children[j]).id is Some,
        ensures
            r.0 matches Err(e) ==> polled(o, c, out, *self, f, Err(e)) && self.ending() is Some,
            r.0 is Ok ==> at(o, c, out, f, r.1@, *self) && cancelling(o, self.core()) && self.core().children.len() == 0,
    {
        let ghost mut n = n0;
        while self.tracked_invocation_ids.0.len() > 0
            invariant
                at(o, c, out, f, n, *self), cancelling(o, self.core()),
                forall|j: int| 0 <= j < self.core().children.len() ==> (#[trigger] self.core().children[j]).id is Some,
            decreases self.tracked_invocation_ids.0@.len(),
        {
            let ghost d = self.core();
            let ghost xout = self.out();
            proof { lemma_unknown_child(d.children, d.children.len() as int); assert(d.children[0].id is Some); }
            let tracked_invocation_id = self.tracked_invocation_ids.0.remove(0);
            proof { assert(self.tracked_invocation_ids.m() =~= d.children.drop_first()); }
            let ghost b = self.core();
            proof { assert(b == (Core { children: d.children.drop_first(), ..d })); }
            let target = match tracked_invocation_id.invocation_id { Some(target) => target, None => Octets::empty() };
            let ghost t = target.m();
            proof { assert(d.children[0].id == Some(t)); }
            let res = self.sys_cancel_invocation(target);
            proof { lemma_kill(o, d, b, f, t, xout, *self, res is Ok); }
            match res {
                Ok(()) => {
                    proof {
                        lemma_goes_one(o, c, f, n);
                        assert(self.out() =~= out + goes_out(o, c, f, n + 1));
                        n = n + 1;
                        assert forall|j: int| 0 <= j < self.core().children.len() implies (#[trigger] self.core().children[j]).id is Some by { assert(d.children[j + 1].id is Some); }
                    }
                },
                Err(e) => {
                    proof { lemma_kill_fails(o, c, out, d, b, f, t, xout, *self, n, e); }
                    return (Err(e), Ghost(n));
                },
            }
        }
        proof { assert(self.core().children =~= seq![]); }
        (Ok(()), Ghost(n))
    }
}

/// We want the runtime to wake us up in case cancel notification comes in.
/// An empty future (only ephemeral commands in flight) never completes: leave it out.
// [port, T7]
fn with_cancellation(unresolved_future: UnresolvedFuture, Ghost(o): Ghost<Opts>) -> (r: UnresolvedFuture)
    requires o.implicit,
    ensures fut(r) == with_cancel(o, fut(unresolved_future)),
{
    let ghost f = fut(unresolved_future);
    let cancellation = UnresolvedFuture::Single(CANCEL_NOTIFICATION_HANDLE);
    let empty = match &unresolved_future { UnresolvedFuture::FirstCompleted(f) => f.len() == 0, _ => false };
    let mut v = Vec::new();
    if empty {
        proof { lemma_kids(unresolved_future); assert(children(f) =~= seq![]); }
        v.push(cancellation);
        let r = UnresolvedFuture::FirstCompleted(v);
        proof { lemma_kids(r); assert(children(fut(r)) =~= seq![Fut::One(cancel_handle())]); }
        r
    } else {
        proof { if f == Fut::First(seq![]) { lemma_kids(unresolved_future); assert(children(f).len() == 0); } }
        v.push(unresolved_future);
        v.push(cancellation);
        let r = UnresolvedFuture::FirstCompleted(v);
        proof { lemma_kids(r); assert(children(fut(r)) =~= seq![f, Fut::One(cancel_handle())]); }
        r
    }
}

/// The handles that the port has collected are the ones the specification awaits.
pub proof fn lemma_await_ends(x: CoreVM, y: CoreVM, f: Fut, r: Result<AwaitResponse, Error>)
    requires tells_await(x, y, r), runs_code(x.core()) ==> polled(x.opts(), x.core(), x.out(), y, f, r),
    ensures ends_once(x, y),
{}

proof fn lemma_runs_awaited(d: Core, x: CoreVM, hs: Seq<u32>, w: Fut, executing: bool)
    requires
        forall|h: u32| #[trigger] hs.contains(h) <==> waits_on(d, w, h), forall|h: nat| #[trigger] leaf(w, h) ==> h <= u32::MAX,
        forall|h: u32| #[trigger] hs.contains(h) && d.runs.dom().contains(h as nat) ==> d.runs[h as nat],
        executing == exists|h: u32| #[trigger] hs.contains(h) && d.runs.dom().contains(h as nat) && d.runs[h as nat],
    ensures !some_run(d, w, false), some_run(d, w, true) == executing,
{
    if some_run(d, w, false) {
        let h = choose|h: nat| #[trigger] leaf(w, h) && state_of(d, h) is Pending && d.runs.dom().contains(h) && d.runs[h] == false;
        assert(waits_on(d, w, h as u32));
        assert(hs.contains(h as u32));
    }
    if some_run(d, w, true) {
        let h = choose|h: nat| #[trigger] leaf(w, h) && state_of(d, h) is Pending && d.runs.dom().contains(h) && d.runs[h] == true;
        assert(waits_on(d, w, h as u32));
        assert(hs.contains(h as u32));
    }
    if executing {
        let h = choose|h: u32| #[trigger] hs.contains(h) && d.runs.dom().contains(h as nat) && d.runs[h as nat];
        assert(leaf(w, h as nat));
    }
}

/// Something is awaited if a handle was collected.
proof fn lemma_any_awaited(d: Core, hs: Seq<u32>, w: Fut)
    requires forall|h: u32| #[trigger] hs.contains(h) <==> waits_on(d, w, h), forall|h: nat| #[trigger] leaf(w, h) ==> h <= u32::MAX,
    ensures hs.len() != 0 <==> exists|h: nat| #[trigger] leaf(w, h) && state_of(d, h) is Pending,
{
    if hs.len() != 0 { assert(hs.contains(hs[0])); assert(leaf(w, hs[0] as nat)); }
    if exists|h: nat| #[trigger] leaf(w, h) && state_of(d, h) is Pending {
        let h = choose|h: nat| #[trigger] leaf(w, h) && state_of(d, h) is Pending;
        assert(waits_on(d, w, h as u32));
        assert(hs.contains(h as u32));
    }
}

/// What `_do_progress` says, of the state before and the state after.
pub open spec fn progressed(o: Opts, x: CoreVM, y: CoreVM, w: Fut, r: Result<AwaitResponse, Error>, k: nat, e: End) -> bool {
    let d = looks(x.core(), k);
    &&& y.wf() && y.opts() == o && says_over(y, r)
    &&& forall|j: nat| j < k ==> eval(#[trigger] looks(x.core(), j), w) is Pending && looks(x.core(), j).queue.len() > 0
    &&& says_end(r, e) && y.core() == ended(d, e) && y.out() == x.out() + ended_out(o, e)
    &&& if r matches Ok(AwaitResponse::AnyCompleted) { e is Ready && !(eval(d, w) is Pending) } else { !(e is Ready) && eval(d, w) is Pending && d.queue.len() == 0 && stops(o, d, w, e) }
}

/// The first `_do_progress` of an await: the turns before the cancellation is seen.
proof fn lemma_first_progress(o: Opts, c: Core, out: Seq<OutMsg>, f: Fut, w: Fut, x: CoreVM, y: CoreVM, r: Result<AwaitResponse, Error>, k: nat, e: End)
    requires at(o, c, out, f, 0, x), w == with_cancel(o, f), progressed(o, x, y, w, r, k, e),
    ensures
        r matches Ok(AwaitResponse::AnyCompleted) ==> at(o, c, out, f, k, y) && (cancelling(o, y.core()) || turn(o, y.core(), f) is Ready),
        !(r matches Ok(AwaitResponse::AnyCompleted)) ==> polled(o, c, out, y, f, r),
{
    let x0 = x.core();
    assert(x0 == c);
    assert forall|j: nat| j < k implies #[trigger] turn(o, looks(goes(o, c, f, 0), j), f) is Look by {
        lemma_looks_kept(c, j);
        assert(eval(looks(x.core(), j), w) is Pending);
        lemma_watched(o, looks(c, j), f, w);
    }
    lemma_goes_looks(o, c, f, 0, k);
    lemma_looks_kept(c, k);
    let d = looks(c, k);
    lemma_watched(o, d, f, w);
    assert(x.out() =~= out + goes_out(o, c, f, k));
    if !(r matches Ok(AwaitResponse::AnyCompleted)) {
        lemma_stops_ends(o, d, f, w, e);
        lemma_polled(o, c, out, d, x.out(), y, f, k, e, r);
    } else {
        assert(y.out() =~= x.out());
    }
}

/// `_do_progress` for the id of the child `i`, once the cancellation has been seen.
proof fn lemma_child_progress(o: Opts, c: Core, out: Seq<OutMsg>, f: Fut, n: nat, x: CoreVM, y: CoreVM, i: int, handle: u32, r: Result<AwaitResponse, Error>, k: nat, e: End)
    requires
        at(o, c, out, f, n, x), cancelling(o, x.core()), 0 <= i < x.core().children.len(), unknown_child(x.core().children) == i, x.core().children[i].handle == handle,
        progressed(o, x, y, Fut::One(handle as nat), r, k, e),
    ensures
        r matches Ok(AwaitResponse::AnyCompleted) ==> at(o, c, out, f, n + k, y) && cancelling(o, y.core()) && y.core().children == x.core().children
            && !(state_of(y.core(), handle as nat) is Pending),
        !(r matches Ok(AwaitResponse::AnyCompleted)) ==> polled(o, c, out, y, f, r),
{
    let b = x.core();
    let w = Fut::One(handle as nat);
    assert forall|j: nat| j < k implies #[trigger] turn(o, looks(goes(o, c, f, n), j), f) is Look by {
        lemma_looks_kept(b, j);
        assert(eval(looks(x.core(), j), w) is Pending);
    }
    lemma_goes_looks(o, c, f, n, k);
    lemma_looks_kept(b, k);
    let d = looks(b, k);
    if !(r matches Ok(AwaitResponse::AnyCompleted)) {
        assert(target(o, d, f) == w);
        lemma_stops_ends(o, d, f, w, e);
        lemma_polled(o, c, out, d, x.out(), y, f, n + k, e, r);
    } else {
        assert(y.out() =~= x.out());
    }
}

/// The cancellation of the first child: `d` is the state before, `b` the state without the child.
proof fn lemma_kill(o: Opts, d: Core, b: Core, f: Fut, t: Bytes, xout: Seq<OutMsg>, y: CoreVM, ok: bool)
    requires
        cancelling(o, d), runs_code(d), d.children.len() > 0, unknown_child(d.children) == d.children.len(), d.children[0].id == Some(t),
        b == (Core { children: d.children.drop_first(), ..d }), asks(o, b, xout, y, cancel_ask(t), false, ok),
    ensures ok ==> turn(o, d, f) == Turn::Kill(t) && y.wf() && y.opts() == o && y.core() == go(o, d, f) && y.out() == xout + go_out(o, d, f) && runs_code(y.core()) && cancelling(o, y.core())
        && y.core().children == b.children,
{
    if ok {
        let e = choose|e: Option<Event>| #[trigger] told(o, b, xout, y, e) && e is Some && (e->Some_0 matches Event::Ask { ask: a, lax: l, used: Some(_) } && a == cancel_ask(t) && l == false);
        let used = match e { Some(Event::Ask { used: Some(u), .. }) => u, _ => arbitrary() };
        assert(e == Some(Event::Ask { ask: cancel_ask(t), lax: false, used: Some(used) }));
        assert(answers(o, b, cancel_ask(t), false, used));
        assert(numbered(b.next_cid, 0) =~= Seq::<nat>::empty());
        assert(verdict(o, d, cancel_ask(t), false) == verdict(o, b, cancel_ask(t), false));
        assert(kill_cmd(d, t) == used);
        assert(with_handles(d.handles, d.next_handle, d.next_cid, 0) == d.handles);
        assert(y.core() == go(o, d, f));
    }
}

proof fn lemma_kill_fails(o: Opts, c: Core, out: Seq<OutMsg>, d: Core, b: Core, f: Fut, t: Bytes, xout: Seq<OutMsg>, y: CoreVM, n: nat, e: Error)
    requires
        d == goes(o, c, f, n), keeps(o, c, f, n), xout == out + goes_out(o, c, f, n), runs_code(c), !(c.phase is Live && answered(c)),
        cancelling(o, d), runs_code(d), d.children.len() > 0, unknown_child(d.children) == d.children.len(), d.children[0].id == Some(t),
        b == (Core { children: d.children.drop_first(), ..d }), told(o, b, xout, y, Some(Event::Ask { ask: cancel_ask(t), lax: false, used: None })),
        verdict(o, b, cancel_ask(t), false) == Some(e.code as nat), says_over(y, Err(e)),
    ensures polled(o, c, out, y, f, Err(e)),
{
    assert(verdict(o, d, cancel_ask(t), false) == verdict(o, b, cancel_ask(t), false));
    lemma_polled(o, c, out, d, xout, y, f, n, End::Fail(e.code as nat), Err(e));
}

} // verus!
