//! The progress loop that upstream asks an SDK to run (`docs/sdk-integration.md`, section 5), through the endpoint's public functions:
//!
//!     loop {
//!         if vm.is_completed(handle) { return vm.take_notification(handle)?; }
//!         match vm.do_progress(future)? { AnyCompleted => {}, ExecuteRun(handle) => .., CancelSignalReceived => return cancelled(),
//!             EphemeralNotificationReady(id) => .., WaitingExternalProgress => { flush_output(); await_external_progress(); } }
//!     }
//!
//! It keeps to its await (`steady`), however often it is sent away, so R2 speaks of a program that runs it. For one handle its acts do not show how
//! often that was (`loop_acts`), so a live run that had to wait and its replay do the same there (`lemma_loop_same`). This is no code of the port.
use std::collections::VecDeque;
use vstd::prelude::*;
use super::base::*;
use super::endpoint::*;
use super::errors::*;
use super::exec_bridge::{all_ok, lemma_attempts, sdk_count};
use super::messages::*;
use super::progress::*;
use super::runs::*;
use super::vm::*;
use super::vm_log::*;
use crate::protocol::Restate::types::*;
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;
use crate::protocol::Restate::point::{all_told, same_op};
use crate::protocol::Restate::props::*;
use crate::protocol::Restate::inv::*;
use crate::protocol::Restate::step::*;
use crate::protocol::Restate::system::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub open spec fn now(x: Endpoint) -> Attempt { x.journal.sdk().cur }

/// The attempt goes on, and its awaits are as they were.
pub open spec fn stays(x: Endpoint, y: Endpoint) -> bool {
    &&& y.inv() && y.journal.log@.consts() == x.journal.log@.consts() && y.journal.sdk().past == x.journal.sdk().past
    &&& now(y).steady == now(x).steady && now(y).wait == now(x).wait
    &&& now(y).obs == now(x).obs
}

/// The program keeps to its awaits, and no other than `f` is open.
pub open spec fn keeps_to(x: Endpoint, f: Fut) -> bool { x.inv() && now(x).steady && (now(x).wait matches Some((g, _)) ==> g == f) }

/// What R2 says of the attempt.
pub open spec fn all_in_order(x: Endpoint) -> bool {
    all_told(x.journal.opts(), now(x).arrived, now(x).issued, now(x).obs) && told_no(now(x).meanwhile)
}

// ---------------------------------------------------------------
// What an SDK may do while its await is open
// ---------------------------------------------------------------

proof fn lemma_stays(x: Endpoint, y: Endpoint, e: Option<Event>)
    requires x.inv(), y.inv(), y.did(x, e), e matches Some(e) ==> e is CloseInput || e is Propose || e is Raise || e is Read || e is TakeRead,
    ensures stays(x, y),
{}

proof fn lemma_acts_stay(o: Opts, s: Sdk, frames: Seq<Frame>, xs: Seq<Act>)
    requires frames_read(frames, xs),
    ensures ({ let t = after_acts(o, s, xs); t.past == s.past && t.cur.steady == s.cur.steady && t.cur.wait == s.cur.wait && t.cur.obs == s.cur.obs }),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies read_as(frames[i], #[trigger] ys[i]) by { assert(ys[i] == xs[i]); }
        lemma_acts_stay(o, s, frames, ys);
        assert(read_as(frames[xs.len() - 1], xs[xs.len() - 1]));
    }
}

pub fn input(x: &mut Endpoint, frames: VecDeque<Frame>)
    requires old(x).inv(),
    ensures stays(*old(x), *x),
{
    let ghost y = *x;
    let _ = x.notify_input(frames);
    proof {
        let xs = choose|xs: Seq<Act>| #[trigger] frames_read(frames@, xs) && x.acted(y, xs);
        lemma_acts_stay(y.journal.opts(), y.journal.sdk(), frames@, xs);
    }
}

pub fn input_closed(x: &mut Endpoint)
    requires old(x).inv(),
    ensures stays(*old(x), *x),
{
    let ghost y = *x;
    x.notify_input_closed();
    proof { lemma_stays(y, *x, Some(Event::CloseInput)); }
}

pub fn flush_output(x: &mut Endpoint) -> (r: Queue<OutMessage>)
    requires old(x).inv(),
    ensures stays(*old(x), *x), r.m() == old(x).vm.out(),
{
    x.take_output()
}

pub fn run_done<R: RetryPolicy>(x: &mut Endpoint, handle: u32, value: RunExitResult, policy: &R) -> (r: Result<(), Error>)
    requires old(x).inv(),
    ensures stays(*old(x), *x),
{
    let ghost y = *x;
    let r = x.propose_run_completion(handle, value, policy);
    proof {
        let e = choose|e: Option<Event>| #[trigger] x.did(y, e)
            && proposed_it(y.vm.opts(), y.core(), handle as nat, value, *policy, y.vm.ending() is None, r is Ok, e);
        lemma_stays(y, *x, e);
    }
    r
}

pub fn read_state(x: &mut Endpoint, key: Octets) -> (r: Result<u32, Error>)
    requires old(x).inv(),
    ensures stays(*old(x), *x),
{
    let ghost y = *x;
    let ghost k = key.m();
    let r = x.ephemeral_state_get(key);
    proof {
        let e = choose|e: Option<Event>| #[trigger] x.did(y, e) && read_it(y.vm, k, r, e);
        lemma_stays(y, *x, e);
    }
    r
}

/// The part of the loop that is the SDK's: what it awaits, and what it does when it is sent away. It has the functions above for that.
pub trait SdkSide {
    spec fn awaits(&self) -> Fut;

    fn future(&self) -> (r: UnresolvedFuture)
        ensures fut(r) == self.awaits();

    fn execute_run_closure(&mut self, x: &mut Endpoint, handle: u32)
        requires old(x).inv(),
        ensures stays(*old(x), *x), self.awaits() == old(self).awaits();

    fn complete_ephemeral(&mut self, x: &mut Endpoint, id: u32, value: Option<NotificationResult>)
        requires old(x).inv(),
        ensures stays(*old(x), *x), self.awaits() == old(self).awaits();

    fn await_external_progress(&mut self, x: &mut Endpoint)
        requires old(x).inv(),
        ensures stays(*old(x), *x), self.awaits() == old(self).awaits();
}

// ---------------------------------------------------------------
// What the loop does, as the model sees it
// ---------------------------------------------------------------

pub open spec fn awaits(f: Fut, out: Out, n: nat) -> Obs { Obs { op: Op::Await(f), out, turns: n } }

pub open spec fn asked(h: nat, yes: bool) -> Obs { Obs { op: Op::Peek(h), out: Out::Is(yes), turns: 0 } }

/// The loop for the handle `h` returns `v`: the result was there (`None`), or it awaited it (`Some`). How often it was sent away, and what it
/// asked then, does not show.
pub open spec fn loop_acts(h: nat, awaited: Option<nat>, v: Value) -> Seq<Obs> {
    let took = Obs { op: Op::Take(h), out: Out::Took(Some(v)), turns: 0 };
    match awaited {
        None => seq![asked(h, true), took],
        Some(n) => seq![asked(h, false), awaits(Fut::One(h), Out::Ready, n), asked(h, true), took],
    }
}

pub open spec fn loop_cancelled(h: nat, n: nat) -> Seq<Obs> { seq![asked(h, false), awaits(Fut::One(h), Out::Cancelled, n)] }

/// A live run and its replay do the same in the loop, however often each was sent away: if they did the same before it (`a`, `b`), and
/// the first question is answered the same, which R2 says. So R2 also gives that they get the same result.
pub proof fn lemma_loop_same(a: Seq<Obs>, b: Seq<Obs>, h: nat, m: Option<nat>, n: Option<nat>, v: Value, w: Value)
    requires
        a.len() == b.len(), same_acts(a, b, a.len() as int),
        ({ let k = a.len() as int; (a + loop_acts(h, m, v))[k].out == (b + loop_acts(h, n, w))[k].out }),
    ensures ({
        let (x, y) = (a + loop_acts(h, m, v), b + loop_acts(h, n, w));
        x.len() == y.len() && same_acts(x, y, x.len() as int) && (same_answers(x, y, x.len() as int) ==> v == w)
    }),
{
    let (p, q) = (loop_acts(h, m, v), loop_acts(h, n, w));
    let (x, y) = (a + p, b + q);
    let k = a.len() as int;
    assert(x[k] == p[0] && y[k] == q[0]);
    assert(m is Some == n is Some);
    assert forall|i: int| 0 <= i < x.len() implies same_op(#[trigger] x[i].op, y[i].op) by {
        if i < k { assert(x[i] == a[i] && y[i] == b[i]); } else { assert(x[i] == p[i - k] && y[i] == q[i - k]); }
    }
    let l = x.len() - 1;
    if same_answers(x, y, x.len() as int) { assert(x[l].out == y[l].out); assert(x[l] == p[l - k] && y[l] == q[l - k]); }
}

/// One round: `y` asked (`z`), was told no, and awaited (`x`).
proof fn lemma_on_the_way(y: Endpoint, z: Endpoint, x: Endpoint, h: nat, before: Seq<Obs>, r: AwaitResponse)
    requires on_the_way(y, h, before), asks_at(y, z, h, false), awaits_at(z, x, Fut::One(h), r),
    ensures match r {
        AwaitResponse::AnyCompleted => on_the_way(x, h, before),
        AwaitResponse::CancelSignalReceived => exists|n: nat| now(x).obs == before + #[trigger] loop_cancelled(h, n),
        _ => away(x, h, before),
    },
{
    let f = Fut::One(h);
    assert(now(z).obs == before.push(asked(h, false)));
    assert(unsettled(z.vm.opts(), z.core(), f));
    if r is AnyCompleted { assert(eval(x.core(), f) == state_of(x.core(), h)); }
    if r is CancelSignalReceived {
        let n = choose|n: nat| now(x).obs == now(z).obs.push(#[trigger] awaits(f, Out::Cancelled, n));
        assert(now(x).obs =~= before + loop_cancelled(h, n));
    }
}

/// `y` asked (`z`), was told yes, and took the result (`x`).
proof fn lemma_has_it(y: Endpoint, z: Endpoint, x: Endpoint, h: nat, before: Seq<Obs>, v: Value)
    requires on_the_way(y, h, before), asks_at(y, z, h, true), now(z).wait is None,
        now(x).obs == now(z).obs.push(Obs { op: Op::Take(h), out: Out::Took(Some(v)), turns: 0 }),
    ensures exists|n: Option<nat>| now(x).obs == before + #[trigger] loop_acts(h, n, v),
{
    if now(y).obs == before { assert(now(x).obs =~= before + loop_acts(h, None, v)); } else {
        let n = choose|n: nat| now(y).obs == before.push(asked(h, false)).push(#[trigger] awaits(Fut::One(h), Out::Ready, n));
        assert(now(x).obs =~= before + loop_acts(h, Some(n), v));
    }
}

// ---------------------------------------------------------------
// The loop
// ---------------------------------------------------------------

pub enum Progress {
    Result(NotificationResult),
    Cancelled,
    /// The rounds are used up.
    Going,
}

/// The loop, for `rounds` rounds at most. The handle settles the await: it is what is awaited, or a child of a race (`lemma_settles_one`,
/// `lemma_settles_race`). Whatever comes in between, all that the attempt was told is in order, and when the loop returns with an answer no await is open.
#[verifier::spinoff_prover]
pub fn progress_loop<S: SdkSide>(x: &mut Endpoint, handle: u32, sdk: &mut S, rounds: u64) -> (r: Result<Progress, Error>)
    requires keeps_to(*old(x), old(sdk).awaits()), settles(old(sdk).awaits(), handle as nat),
    ensures
        keeps_to(*x, old(sdk).awaits()), all_in_order(*x),
        r matches Ok(p) && !(p is Going) ==> now(*x).wait is None,
        // one handle, and no await was open: what the program did is the same, however often it was sent away
        old(sdk).awaits() == Fut::One(handle as nat) && now(*old(x)).wait is None ==> match r {
            Ok(Progress::Result(v)) => exists|n: Option<nat>| now(*x).obs == now(*old(x)).obs + #[trigger] loop_acts(handle as nat, n, v.m()),
            Ok(Progress::Cancelled) => exists|n: nat| now(*x).obs == now(*old(x)).obs + #[trigger] loop_cancelled(handle as nat, n),
            _ => true,
        },
{
    hide(settles); hide(all_told); hide(Endpoint::inv); hide(loop_acts); hide(loop_cancelled);
    let ghost f = sdk.awaits();
    let ghost before = now(*x).obs;
    let ghost one = f == Fut::One(handle as nat) && now(*x).wait is None;
    let mut left = rounds;
    while left > 0
        invariant keeps_to(*x, f), sdk.awaits() == f, f == old(sdk).awaits(), settles(f, handle as nat),
            before == now(*old(x)).obs, one == (f == Fut::One(handle as nat) && now(*old(x)).wait is None), one ==> on_the_way(*x, handle as nat, before),
        decreases left,
    {
        left = left - 1;
        let ghost y = *x;
        if completed(x, Ghost(f), handle) {
            let ghost z = *x;
            let r = taken(x, Ghost(f), handle);
            proof {
                lemma_in_order(*x, f);
                if one && r is Ok { lemma_has_it(y, z, *x, handle as nat, before, r->Ok_0.m()); }
            }
            return match r { Ok(v) => Ok(Progress::Result(v)), Err(e) => Err(e) };
        }
        let ghost z = *x;
        let future = sdk.future();
        let r = awaited(x, future);
        proof { if one && r is Ok { lemma_on_the_way(y, z, *x, handle as nat, before, r->Ok_0); } }
        match r {
            Ok(AwaitResponse::AnyCompleted) => {},
            Ok(AwaitResponse::CancelSignalReceived) => {
                proof { lemma_in_order(*x, f); }
                return Ok(Progress::Cancelled);
            },
            Ok(away) => if let Err(e) = sent_away(x, sdk, away) { proof { lemma_in_order(*x, f); } return Err(e); },
            Err(e) => { proof { lemma_in_order(*x, f); } return Err(e); },
        }
    }
    proof { lemma_in_order(*x, f); }
    Ok(Progress::Going)
}

/// The SDK's part of a round in which the await did not settle.
fn sent_away<S: SdkSide>(x: &mut Endpoint, sdk: &mut S, away: AwaitResponse) -> (r: Result<(), Error>)
    requires old(x).inv(),
    ensures stays(*old(x), *x), sdk.awaits() == old(sdk).awaits(),
{
    match away {
        AwaitResponse::ExecuteRun(run) => sdk.execute_run_closure(x, run),
        AwaitResponse::EphemeralNotificationReady(id) => match read_taken_by(x, id) { Ok(v) => sdk.complete_ephemeral(x, id, v), Err(e) => return Err(e) },
        AwaitResponse::WaitingExternalProgress { .. } => sdk.await_external_progress(x),
        AwaitResponse::AnyCompleted | AwaitResponse::CancelSignalReceived => {},
    }
    Ok(())
}

pub enum Settled { Yes, Cancelled, Going }

/// The loop for any future, handles that are awaited together too. No handle settles such an await by itself, so nothing is asked between two rounds. Once
/// it has settled no await is open, and the program may ask about each handle ("The caller drains the leaves that completed") and await what is left.
#[verifier::spinoff_prover]
pub fn settle_loop<S: SdkSide>(x: &mut Endpoint, sdk: &mut S, rounds: u64) -> (r: Result<Settled, Error>)
    requires keeps_to(*old(x), old(sdk).awaits()),
    ensures
        keeps_to(*x, old(sdk).awaits()), all_in_order(*x),
        // the program has done one thing, however often it was sent away
        r matches Ok(p) ==> match p {
            Settled::Yes => now(*x).wait is None && exists|n: nat| now(*x).obs == now(*old(x)).obs.push(#[trigger] awaits(old(sdk).awaits(), Out::Ready, n)),
            Settled::Cancelled => now(*x).wait is None && exists|n: nat| now(*x).obs == now(*old(x)).obs.push(#[trigger] awaits(old(sdk).awaits(), Out::Cancelled, n)),
            Settled::Going => now(*x).obs == now(*old(x)).obs,
        },
{
    hide(all_told); hide(Endpoint::inv);
    let ghost f = sdk.awaits();
    let mut left = rounds;
    while left > 0
        invariant keeps_to(*x, f), sdk.awaits() == f, f == old(sdk).awaits(), now(*x).obs == now(*old(x)).obs,
        decreases left,
    {
        left = left - 1;
        let future = sdk.future();
        match awaited(x, future) {
            Ok(AwaitResponse::AnyCompleted) => { proof { lemma_in_order(*x, f); } return Ok(Settled::Yes); },
            Ok(AwaitResponse::CancelSignalReceived) => { proof { lemma_in_order(*x, f); } return Ok(Settled::Cancelled); },
            Ok(away) => if let Err(e) = sent_away(x, sdk, away) { proof { lemma_in_order(*x, f); } return Err(e); },
            Err(e) => { proof { lemma_in_order(*x, f); } return Err(e); },
        }
    }
    proof { lemma_in_order(*x, f); }
    Ok(Settled::Going)
}

proof fn lemma_in_order(x: Endpoint, f: Fut)
    requires keeps_to(x, f),
    ensures all_in_order(x),
{
    lemma_attempts(x);
    let s = x.journal.sdk();
    assert(attempt_ok(x.journal.opts(), attempt(s, sdk_count(s) - 1)));
}

/// Where the loop for one handle is between two rounds: at its start, sent away, or told that the handle has settled.
spec fn on_the_way(x: Endpoint, h: nat, before: Seq<Obs>) -> bool {
    let a = now(x);
    ||| a.wait is None && a.obs == before
    ||| away(x, h, before)
    ||| settled_at(x, h) && exists|n: nat| a.obs == before.push(asked(h, false)).push(#[trigger] awaits(Fut::One(h), Out::Ready, n))
}

spec fn away(x: Endpoint, h: nat, before: Seq<Obs>) -> bool { now(x).wait is Some && now(x).obs == before.push(asked(h, false)) }

/// No await is open, and the result of `h` can be had.
spec fn settled_at(x: Endpoint, h: nat) -> bool { now(x).wait is None && runs_code(x.core()) && offer(x.vm.opts(), x.core(), h) is Some }

/// `y` asked, and had been at `x`.
spec fn asks_at(x: Endpoint, y: Endpoint, h: nat, r: bool) -> bool {
    &&& now(y).obs == (if now(x).wait is None && runs_code(x.core()) { now(x).obs.push(asked(h, r)) } else { now(x).obs })
    &&& now(y).wait == now(x).wait && y.core() == x.core() && y.vm.opts() == x.vm.opts() && r == (runs_code(x.core()) && offer(x.vm.opts(), x.core(), h) is Some)
}

/// A question about `h`, in the model.
#[verifier::spinoff_prover]
proof fn lemma_peeks(o: Opts, a: Attempt, h: nat)
    requires open_ok(o, a), a.steady, can(o, a, Event::Peek(h)), a.wait matches Some((g, _)) ==> settles(g, h),
    ensures ({
        let b = advance(o, a, Event::Peek(h));
        let yes = offer(o, a.core, h) is Some;
        &&& b.steady && b.wait == a.wait && b.core == a.core && (yes ==> a.wait is None)
        &&& b.obs == if a.wait is None { a.obs.push(asked(h, yes)) } else { a.obs }
    }),
{
    hide(settles); hide(offer); hide(unsettled);
    if a.wait is Some { lemma_told_no(o, a, h); }
}

/// One call at the await `f`, in the model.
#[verifier::spinoff_prover]
proof fn lemma_polls(o: Opts, a: Attempt, f: Fut, turns: nat, end: End)
    requires a.steady, can(o, a, Event::Poll { f, turns, end }), a.wait matches Some((g, _)) ==> g == f,
    ensures ({
        let b = advance(o, a, Event::Poll { f, turns, end });
        &&& b.steady && (b.wait matches Some((g, _)) ==> g == f)
        &&& match end {
            End::Ready => b.wait is None && b.obs == a.obs.push(awaits(f, Out::Ready, turns_of(a) + turns)) && runs_code(b.core) && !unsettled(o, b.core, f),
            End::Cancelled => b.wait is None && b.obs == a.obs.push(awaits(f, Out::Cancelled, turns_of(a) + turns)),
            _ => b.obs == a.obs && (a.wait is Some || unsettled(o, a.core, f) ==> b.wait is Some),
        }
    }),
{
    hide(goes); hide(goes_out); hide(killed); hide(keeps); hide(describes); hide(hint_ok); hide(eval); hide(verdict); hide(delivery);
}

/// `is_completed`: the answer is yes only if no await is open.
#[verifier::spinoff_prover]
fn completed(x: &mut Endpoint, Ghost(f): Ghost<Fut>, handle: u32) -> (r: bool)
    requires keeps_to(*old(x), f), settles(f, handle as nat),
    ensures keeps_to(*x, f), asks_at(*old(x), *x, handle as nat, r), r ==> settled_at(*x, handle as nat),
{
    hide(advance); hide(can); hide(settles); hide(offer); hide(attempt_ok);
    let ghost y = *x;
    let r = x.is_completed(handle);
    proof {
        lemma_attempts(y);
        let s = y.journal.sdk();
        assert(attempt_ok(y.journal.opts(), attempt(s, sdk_count(s) - 1)));
        assert(open_ok(y.journal.opts(), now(y))) by { reveal(attempt_ok); }
        if runs_code(y.core()) { lemma_peeks(y.journal.opts(), now(y), handle as nat); }
    }
    r
}

/// `take_notification`, after `is_completed` said yes.
fn taken(x: &mut Endpoint, Ghost(f): Ghost<Fut>, handle: u32) -> (r: Result<NotificationResult, Error>)
    requires keeps_to(*old(x), f), settled_at(*old(x), handle as nat),
    ensures keeps_to(*x, f), now(*x).wait is None,
        r matches Ok(v) ==> now(*x).obs == now(*old(x)).obs.push(Obs { op: Op::Take(handle as nat), out: Out::Took(Some(v.m())), turns: 0 }),
{
    let ghost y = *x;
    let r = x.take_notification(handle);
    proof {
        let e = choose|e: Option<Event>| #[trigger] x.did(y, e) && took_it(y.vm.opts(), y.core(), handle as nat, r, e);
        assert(e == Some(Event::Take(handle as nat)));
    }
    match r {
        Ok(Some(v)) => Ok(v),
        Ok(None) => { assert(false); Err(unexpected_state()) },
        Err(e) => Err(e),
    }
}

/// `y` awaited `f`, and had been at `x`.
spec fn awaits_at(x: Endpoint, y: Endpoint, f: Fut, r: AwaitResponse) -> bool {
    let at = |out: Out| now(y).wait is None && exists|n: nat| now(y).obs == now(x).obs.push(#[trigger] awaits(f, out, n));
    runs_code(x.core()) && match r {
        AwaitResponse::AnyCompleted => at(Out::Ready) && runs_code(y.core()) && !unsettled(y.vm.opts(), y.core(), f),
        AwaitResponse::CancelSignalReceived => at(Out::Cancelled),
        _ => now(y).obs == now(x).obs && (now(x).wait is Some || unsettled(x.vm.opts(), x.core(), f) ==> now(y).wait is Some),
    }
}

/// `do_progress`.
#[verifier::spinoff_prover]
fn awaited(x: &mut Endpoint, future: UnresolvedFuture) -> (r: Result<AwaitResponse, Error>)
    requires keeps_to(*old(x), fut(future)),
    ensures keeps_to(*x, fut(future)), r matches Ok(a) ==> awaits_at(*old(x), *x, fut(future), a),
{
    hide(advance); hide(can); hide(unsettled);
    let ghost y = *x;
    let ghost f = fut(future);
    let r = x.do_await(future);
    proof {
        let e = choose|e: Option<Event>| #[trigger] x.did(y, e) && awaited_it(y.core(), f, r, e);
        match e {
            Some(Event::Poll { turns, end, .. }) => { assert(says_end(r, end)); lemma_polls(y.journal.opts(), now(y), f, turns, end); },
            _ => lemma_stays(y, *x, e),
        }
    }
    r
}

/// `take_ephemeral_notification`.
fn read_taken_by(x: &mut Endpoint, id: u32) -> (r: Result<Option<NotificationResult>, Error>)
    requires old(x).inv(),
    ensures stays(*old(x), *x),
{
    let ghost y = *x;
    let r = x.take_ephemeral_notification(id);
    proof {
        let e = choose|e: Option<Event>| #[trigger] x.did(y, e) && read_taken(y.core(), id as nat, r, e);
        lemma_stays(y, *x, e);
    }
    r
}

} // verus!
