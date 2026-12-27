//! What the contracts leave open. Two endpoints that look the same are asked the same. All that is known of the calls is `contracts.rs`; and by that
//! they answer the same, write the same and look the same afterwards, but for the choices that `spec.md` names. So a contract that leaves out something
//! that a caller sees, then or later, fails here.
use std::collections::VecDeque;
use vstd::prelude::*;
use super::base::*;
use super::contracts::*;
use super::context::AwaitingOnPolicy;
use super::endpoint::*;
use super::errors::Error;
use super::input::{late, plainly};
use super::messages::*;
use super::progress::{says_end, says_over, tells_await, AwaitResponse};
use super::runs::*;
use super::trees::*;
use super::vm::*;
use super::vm_log::*;
use crate::protocol::Restate::types::{self as ty, Behavior, Bytes, Cmd, CmdTy, Fut, InMsg, NoteId, OutMsg, Opts, Tree, Value};
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;
use crate::protocol::Restate::system::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// Nothing that the contracts speak of tells `x` from `y`, but what they have written. Once there is an error, `room` is of no use.
pub open spec fn alike(x: Endpoint, y: Endpoint) -> bool {
    &&& x.core() == y.core() && x.vm.opts() == y.vm.opts() && x.vm.ending() == y.vm.ending()
    &&& x.vm.ending() is None ==> x.vm.room() == y.vm.room()
}

pub open spec fn same_message(a: OutMsg, b: OutMsg) -> bool {
    match (a, b) {
        (OutMsg::Suspend(t), OutMsg::Suspend(u)) => t == u || same_tree(t, u),
        (OutMsg::AwaitingOn(t, p), OutMsg::AwaitingOn(u, q)) => p == q && (t == u || same_tree(t, u)),
        _ => a == b,
    }
}

pub open spec fn same_messages(p: Seq<OutMsg>, q: Seq<OutMsg>) -> bool {
    p.len() == q.len() && forall|i: int| #![trigger p[i]] #![trigger q[i]] 0 <= i < p.len() ==> same_message(p[i], q[i])
}

/// The same waits to be sent.
pub open spec fn wrote(x: Endpoint, y: Endpoint) -> bool { same_messages(x.journal.waiting(), y.journal.waiting()) }

pub open spec fn twins(x: Endpoint, y: Endpoint) -> bool { x.inv() && y.inv() && alike(x, y) && wrote(x, y) }

/// Both succeed, or both fail with the same error.
pub open spec fn same_end<A, B>(r: Result<A, Error>, s: Result<B, Error>) -> bool {
    match (r, s) { (Ok(_), Ok(_)) => true, (Err(e), Err(f)) => e.m() == f.m(), _ => false }
}

// ---------------------------------------------------------------
// The record of a call says where it leads
// ---------------------------------------------------------------

proof fn lemma_did(x0: Endpoint, x: Endpoint, e: Option<Event>)
    requires x0.inv(), x.did(x0, e),
    ensures
        x.inv(), x.vm.opts() == x0.vm.opts(),
        x.core() == (match e { Some(e) => core_after(x0.vm.opts(), x0.core(), e), None => x0.core() }),
        x.journal.waiting() == (match e { Some(e) => x0.journal.waiting() + outputs(x0.vm.opts(), probe(x0.core()), e), None => x0.journal.waiting() }),
        e matches Some(e) ==> can(x0.vm.opts(), probe(x0.core()), e),
{
    if let Some(e) = e { lemma_acted_out(x0.journal, x.journal, Act::Do(e)); }
}

proof fn lemma_acted_out(a: Journal, b: Journal, x: Act)
    requires a.inv(), b.did(a, x), !(x is Start),
    ensures b.waiting() == a.waiting() + outputs(a.opts(), probe(a.sdk().cur.core), event_of(x)),
{
    let s = a.sdk().cur.sent;
    let out = emitted(a.opts(), a.sdk(), x);
    let n = a.flushed@ as int;
    assert(b.sdk().cur.sent == s + out);
    assert((s + out).skip(n) =~= s.skip(n) + out);
}

proof fn lemma_appended(p: Seq<OutMsg>, q: Seq<OutMsg>, a: Seq<OutMsg>, b: Seq<OutMsg>)
    requires same_messages(p, q), same_messages(a, b),
    ensures same_messages(p + a, q + b), last_error(p + a) == last_error(q + b),
{
    let (s, t) = (p + a, q + b);
    assert forall|i: int| 0 <= i < s.len() implies same_message(#[trigger] s[i], t[i]) by {
        if i < p.len() { assert(same_message(p[i], q[i])); } else { assert(same_message(a[i - p.len()], b[i - p.len()])); }
    }
    if s.len() > 0 { assert(same_message(s[s.len() - 1], t[s.len() - 1])); }
}

proof fn lemma_alike_self(p: Seq<OutMsg>)
    ensures same_messages(p, p),
{}

/// As long as an attempt is not over, its state says whether there is room.
proof fn lemma_room(x: Endpoint)
    requires x.inv(), !(x.core().phase is Over),
    ensures
        x.vm.ending() is None,
        x.vm.room() == (x.core().next_handle < u32::MAX - 2 && x.core().next_cid < u32::MAX - 2 && x.core().next_sid < u32::MAX && x.core().next_read <= u32::MAX),
{}

/// Two calls that were the same event.
proof fn lemma_twins(x0: Endpoint, x: Endpoint, y0: Endpoint, y: Endpoint, e: Option<Event>)
    requires twins(x0, y0), x.did(x0, e), y.did(y0, e), x0.core().phase is Over && x0.vm.ending() is None ==> x.vm.ending() == y.vm.ending(),
    ensures twins(x, y),
{
    lemma_did(x0, x, e);
    lemma_did(y0, y, e);
    let out = match e { Some(e) => outputs(x0.vm.opts(), probe(x0.core()), e), None => seq![] };
    lemma_appended(x0.journal.waiting(), y0.journal.waiting(), out, out);
    assert(x0.journal.waiting() + Seq::<OutMsg>::empty() =~= x0.journal.waiting());
    assert(y0.journal.waiting() + Seq::<OutMsg>::empty() =~= y0.journal.waiting());
    if !(x.core().phase is Over) { lemma_room(x); lemma_room(y); }
}

proof fn lemma_refused(c: Core, e: Option<Event>, d: Option<Event>, why: Option<nat>, whi: Option<nat>)
    requires refuses(c, e, why), refuses(c, d, whi), c.phase is Over || why == whi,
    ensures e == d,
{}

/// What `tells_end` says of an end that was there before the call.
proof fn lemma_told<A, B>(x0: Endpoint, x: Endpoint, y0: Endpoint, y: Endpoint, r: Result<A, Error>, s: Result<B, Error>, why: Option<nat>, whi: Option<nat>)
    requires
        twins(x0, y0), tells_end(x0.vm, x.vm, r, why), tells_end(y0.vm, y.vm, s, whi), r is Ok == s is Ok, x0.vm.ending() is None ==> why == whi,
        x0.core().phase is Over || x.vm.ending() == y.vm.ending(),
    ensures x.vm.ending() == y.vm.ending(), same_end(r, s),
{}

/// Two calls of the program that were the same event, and that both succeed or both fail.
proof fn lemma_same_call<A, B>(x0: Endpoint, x: Endpoint, y0: Endpoint, y: Endpoint, e: Option<Event>, r: Result<A, Error>, s: Result<B, Error>, why: Option<nat>, whi: Option<nat>)
    requires
        twins(x0, y0), x.did(x0, e), y.did(y0, e), tells_end(x0.vm, x.vm, r, why), tells_end(y0.vm, y.vm, s, whi), r is Ok == s is Ok,
        x0.vm.ending() is None ==> why == whi,
    ensures twins(x, y), same_end(r, s),
{
    hide(Endpoint::did);
    hide(tells_end);
    if !(x0.core().phase is Over) { lemma_twins(x0, x, y0, y, e); }
    lemma_told(x0, x, y0, y, r, s, why, whi);
    lemma_twins(x0, x, y0, y, e);
}

// ---------------------------------------------------------------
// The input, the output and the state
// ---------------------------------------------------------------

pub open spec fn same_frame(f: Frame, g: Frame) -> bool {
    match (f, g) { (Frame::Message(m), Frame::Message(n)) => m.m() == n.m(), (Frame::Malformed(e), Frame::Malformed(d)) => e.m() == d.m(), _ => false }
}

pub open spec fn same_frames(a: Seq<Frame>, b: Seq<Frame>) -> bool { a.len() == b.len() && forall|i: int| #![trigger a[i]] #![trigger b[i]] 0 <= i < a.len() ==> same_frame(a[i], b[i]) }

proof fn lemma_late(o: Opts, a: Seq<Frame>, b: Seq<Frame>)
    requires same_frames(a, b),
    ensures late_error(o, a) == late_error(o, b),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(same_frame(a[0], b[0]));
        assert forall|i: int| 0 <= i < a.len() - 1 implies same_frame(#[trigger] a.drop_first()[i], b.drop_first()[i]) by { assert(same_frame(a[i + 1], b[i + 1])); }
        lemma_late(o, a.drop_first(), b.drop_first());
    }
}

/// What the acts `xs` add to what waits.
pub open spec fn all_out(o: Opts, s: Sdk, xs: Seq<Act>) -> Seq<OutMsg>
    decreases xs.len(),
{
    if xs.len() == 0 { seq![] } else { all_out(o, s, xs.drop_last()) + emitted(o, after_acts(o, s, xs.drop_last()), xs.last()) }
}

pub open spec fn reads_only(xs: Seq<Act>) -> bool { forall|i: int| 0 <= i < xs.len() ==> !(#[trigger] xs[i] is Start) }

proof fn lemma_all_out(o: Opts, s: Sdk, xs: Seq<Act>)
    requires reads_only(xs),
    ensures after_acts(o, s, xs).cur.sent == s.cur.sent + all_out(o, s, xs),
    decreases xs.len(),
{
    if xs.len() == 0 { assert(s.cur.sent + Seq::<OutMsg>::empty() =~= s.cur.sent); } else {
        assert forall|i: int| 0 <= i < xs.len() - 1 implies !(#[trigger] xs.drop_last()[i] is Start) by { assert(!(xs[i] is Start)); }
        lemma_all_out(o, s, xs.drop_last());
        assert(!(xs[xs.len() - 1] is Start));
        let e = emitted(o, after_acts(o, s, xs.drop_last()), xs.last());
        assert((s.cur.sent + all_out(o, s, xs.drop_last())) + e =~= s.cur.sent + (all_out(o, s, xs.drop_last()) + e));
    }
}

/// The same event from the same state leads to the same state, and writes the same.
proof fn lemma_same_act(o: Opts, s: Sdk, t: Sdk, x: Act, y: Act)
    requires s.cur.core == t.cur.core, event_of(x) == event_of(y), !(x is Start), !(y is Start),
    ensures then(o, s, x).cur.core == then(o, t, y).cur.core, emitted(o, s, x) == emitted(o, t, y),
{}

proof fn lemma_same_read(f: Frame, g: Frame, x: Act, y: Act)
    requires same_frame(f, g), read_as(f, x), read_as(g, y),
    ensures event_of(x) == event_of(y), !(x is Start), !(y is Start),
{}

/// Of two readings of the same frames, one is the start of the other.
proof fn lemma_acts(o: Opts, s: Sdk, t: Sdk, a: Seq<Frame>, b: Seq<Frame>, xs: Seq<Act>, ys: Seq<Act>, n: nat)
    requires
        s.cur.core == t.cur.core, same_frames(a, b), frames_read(a, xs), frames_read(b, ys), n <= xs.len(), n <= ys.len(),
    ensures
        after_acts(o, s, xs.take(n as int)).cur.core == after_acts(o, t, ys.take(n as int)).cur.core, all_out(o, s, xs.take(n as int)) == all_out(o, t, ys.take(n as int)),
    decreases n,
{
    hide(read_as);
    hide(then);
    hide(emitted);
    if n > 0 {
        let k = (n - 1) as int;
        lemma_acts(o, s, t, a, b, xs, ys, k as nat);
        assert(xs.take(n as int).drop_last() =~= xs.take(k));
        assert(ys.take(n as int).drop_last() =~= ys.take(k));
        assert(read_as(a[k], xs[k]) && read_as(b[k], ys[k]) && same_frame(a[k], b[k]));
        lemma_same_read(a[k], b[k], xs[k], ys[k]);
        lemma_same_act(o, after_acts(o, s, xs.take(k)), after_acts(o, t, ys.take(k)), xs[k], ys[k]);
    }
}

/// Once the attempt is over, the acts that still come change nothing.
proof fn lemma_idle(o: Opts, s: Sdk, frames: Seq<Frame>, xs: Seq<Act>, n: nat)
    requires frames_read(frames, xs), all_may(o, s, xs), n <= xs.len(), after_acts(o, s, xs.take(n as int)).cur.core.phase is Over,
    ensures after_acts(o, s, xs).cur.core == after_acts(o, s, xs.take(n as int)).cur.core, all_out(o, s, xs) == all_out(o, s, xs.take(n as int)),
    decreases xs.len() - n,
{
    if n == xs.len() { assert(xs.take(n as int) =~= xs); } else {
        let k = n as int;
        let c = after_acts(o, s, xs.take(k));
        assert(xs.take(k + 1).drop_last() =~= xs.take(k));
        lemma_may_take(o, s, xs, n + 1);
        assert(read_as(frames[k], xs[k]));
        assert(all_out(o, s, xs.take(k)) + Seq::<OutMsg>::empty() =~= all_out(o, s, xs.take(k)));
        lemma_idle(o, s, frames, xs, n + 1);
    }
}

proof fn lemma_may_take(o: Opts, s: Sdk, xs: Seq<Act>, n: nat)
    requires all_may(o, s, xs), n <= xs.len(),
    ensures all_may(o, s, xs.take(n as int)),
    decreases xs.len() - n,
{
    if n == xs.len() { assert(xs.take(n as int) =~= xs); } else {
        lemma_may_take(o, s, xs, n + 1);
        assert(xs.take(n as int + 1).drop_last() =~= xs.take(n as int));
    }
}

/// What waits after the reading.
proof fn lemma_waits(x0: Endpoint, x: Endpoint, a: Seq<Frame>, xs: Seq<Act>)
    requires x0.inv(), x.acted(x0, xs), frames_read(a, xs),
    ensures x.journal.waiting() == x0.journal.waiting() + all_out(x0.journal.opts(), x0.journal.sdk(), xs), xs.len() <= a.len(),
{
    hide(after_acts);
    hide(all_out);
    hide(all_may);
    hide(all_gained);
    hide(ends_once);
    lemma_flushed(x0);
    assert forall|i: int| 0 <= i < xs.len() implies !(#[trigger] xs[i] is Start) by { assert(read_as(a[i], xs[i])); }
    let (s, f, out) = (x0.journal.sdk(), x0.journal.flushed@ as int, all_out(x0.journal.opts(), x0.journal.sdk(), xs));
    lemma_all_out(x0.journal.opts(), s, xs);
    assert((s.cur.sent + out).skip(f) =~= s.cur.sent.skip(f) + out);
}

#[verifier::spinoff_prover]
proof fn lemma_read_alike(x0: Endpoint, x: Endpoint, y0: Endpoint, y: Endpoint, a: Seq<Frame>, b: Seq<Frame>, xs: Seq<Act>, ys: Seq<Act>)
    requires
        twins(x0, y0), x.inv(), y.inv(), same_frames(a, b), frames_read(a, xs), frames_read(b, ys), x.acted(x0, xs), y.acted(y0, ys), xs.len() <= ys.len(),
        xs.len() < a.len() ==> x.core().phase is Over, x.vm.opts() == x0.vm.opts(), y.vm.opts() == y0.vm.opts(),
    ensures x.core() == y.core(), wrote(x, y), last_error(x.journal.waiting()) == last_error(y.journal.waiting()),
{
    hide(Journal::inv);
    hide(CoreVM::wf);
    hide(ends_once);
    hide(after_acts);
    hide(all_out);
    hide(all_may);
    hide(all_gained);
    hide(CoreVM::parts);
    hide(frames_read);
    hide(same_messages);
    hide(last_error);
    lemma_flushed(x0);
    lemma_flushed(y0);
    lemma_flushed(x);
    lemma_flushed(y);
    lemma_waits(x0, x, a, xs);
    lemma_waits(y0, y, b, ys);
    let (o, s, t, n) = (x0.vm.opts(), x0.journal.sdk(), y0.journal.sdk(), xs.len());
    lemma_acts(o, s, t, a, b, xs, ys, n);
    assert(xs.take(n as int) =~= xs);
    if n < ys.len() { lemma_idle(o, t, b, ys, n); } else { assert(ys.take(n as int) =~= ys); }
    let out = all_out(o, s, xs);
    lemma_alike_self(out);
    lemma_appended(x0.journal.waiting(), y0.journal.waiting(), out, out);
}

proof fn lemma_flushed(x: Endpoint)
    requires x.inv(),
    ensures x.journal.flushed@ <= x.journal.sdk().cur.sent.len(), x.core() == x.journal.sdk().cur.core, x.vm.opts() == x.journal.opts(),
        x.vm.out() == x.journal.waiting(), x.core().phase is Over == x.vm.phase() is Over, x.vm.ending() is Some ==> x.core().phase is Over,
{}

#[verifier::spinoff_prover]
proof fn lemma_both_read(x0: Endpoint, x: Endpoint, y0: Endpoint, y: Endpoint, a: Seq<Frame>, b: Seq<Frame>, xs: Seq<Act>, ys: Seq<Act>)
    requires
        twins(x0, y0), x.later(x0), y.later(y0), same_frames(a, b), frames_read(a, xs), frames_read(b, ys), x.acted(x0, xs), y.acted(y0, ys),
        xs.len() < a.len() ==> x.core().phase is Over, ys.len() < b.len() ==> y.core().phase is Over,
        x0.core().phase is Over && x0.vm.ending() is None ==> x.vm.ending() == late_error(x0.vm.opts(), a),
        y0.core().phase is Over && y0.vm.ending() is None ==> y.vm.ending() == late_error(y0.vm.opts(), b),
    ensures twins(x, y),
{
    hide(Journal::inv);
    hide(CoreVM::wf);
    hide(CoreVM::parts);
    hide(CoreVM::room);
    hide(after_acts);
    hide(all_may);
    hide(all_gained);
    hide(late_error);
    hide(frames_read);
    hide(last_error);
    lemma_flushed(x0);
    lemma_flushed(y0);
    lemma_flushed(x);
    lemma_flushed(y);
    if xs.len() <= ys.len() { lemma_read_alike(x0, x, y0, y, a, b, xs, ys); } else {
        assert(same_frames(b, a));
        lemma_turned(x0, y0);
        lemma_read_alike(y0, y, x0, x, b, a, ys, xs);
        lemma_turned(y, x);
    }
    lemma_late(x0.vm.opts(), a, b);
    if !(x.core().phase is Over) { lemma_room(x); lemma_room(y); }
    if !(x0.core().phase is Over) { lemma_room(x0); lemma_room(y0); }
}

proof fn lemma_turned(x: Endpoint, y: Endpoint)
    requires wrote(x, y),
    ensures wrote(y, x),
{
    let (p, q) = (x.journal.waiting(), y.journal.waiting());
    assert forall|i: int| 0 <= i < p.len() implies same_message(#[trigger] q[i], p[i]) by {
        assert(same_message(p[i], q[i]));
        match (p[i], q[i]) {
            (OutMsg::Suspend(t), OutMsg::Suspend(u)) => { if t != u { lemma_same_sym(t, u); } },
            (OutMsg::AwaitingOn(t, _), OutMsg::AwaitingOn(u, _)) => { if t != u { lemma_same_sym(t, u); } },
            _ => {},
        }
    }
}

pub fn twin_notify_input(x: &mut Endpoint, y: &mut Endpoint, a: VecDeque<Frame>, b: VecDeque<Frame>) -> (r: (bool, bool))
    requires twins(*old(x), *old(y)), same_frames(a@, b@),
    ensures twins(*x, *y), r.0 == r.1,
{
    hide(Endpoint::acted);
    hide(Endpoint::later);
    hide(Endpoint::inv);
    hide(frames_read);
    hide(late_error);
    hide(twins);
    let ghost (x0, y0) = (*x, *y);
    proof { assert(x0.inv() && y0.inv()) by { reveal(twins); } }
    let r = endpoint_notify_input(x, a);
    let s = endpoint_notify_input(y, b);
    proof {
        let xs = choose|xs: Seq<Act>| #[trigger] frames_read(a@, xs) && x.acted(x0, xs) && (xs.len() < a@.len() ==> x.core().phase is Over);
        let ys = choose|ys: Seq<Act>| #[trigger] frames_read(b@, ys) && y.acted(y0, ys) && (ys.len() < b@.len() ==> y.core().phase is Over);
        lemma_both_read(x0, *x, y0, *y, a@, b@, xs, ys);
    }
    (r, s)
}

pub fn twin_notify_input_closed(x: &mut Endpoint, y: &mut Endpoint)
    requires twins(*old(x), *old(y)),
    ensures twins(*x, *y),
{
    let ghost (x0, y0) = (*x, *y);
    endpoint_notify_input_closed(x);
    endpoint_notify_input_closed(y);
    proof { lemma_twins(x0, *x, y0, *y, Some(Event::CloseInput)); }
}

pub fn twin_notify_error(x: &mut Endpoint, y: &mut Endpoint, e: Error, d: Error)
    requires twins(*old(x), *old(y)), e.m() == d.m(),
    ensures twins(*x, *y),
{
    let ghost (x0, y0, o) = (*x, *y, x.vm.opts());
    endpoint_notify_error(x, e);
    endpoint_notify_error(y, d);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && reported(o, x0.core(), e, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && reported(o, y0.core(), d, b);
        lemma_twins(x0, *x, y0, *y, a);
    }
}

pub fn twin_take_output(x: &mut Endpoint, y: &mut Endpoint) -> (r: (Queue<OutMessage>, Queue<OutMessage>))
    requires twins(*old(x), *old(y)),
    ensures twins(*x, *y), same_messages(r.0.m(), r.1.m()), x.vm.context.output.is_closed == y.vm.context.output.is_closed,
{
    let r = endpoint_take_output(x);
    let s = endpoint_take_output(y);
    (r, s)
}

pub fn twin_is_ready_to_execute(x: &Endpoint, y: &Endpoint) -> (r: (Result<bool, Error>, Result<bool, Error>))
    requires twins(*x, *y),
    ensures same_end(r.0, r.1), r.0 matches Ok(b) ==> r.1 == Ok::<bool, Error>(b),
{
    (endpoint_is_ready_to_execute(x), endpoint_is_ready_to_execute(y))
}

pub fn twin_state(x: &Endpoint, y: &Endpoint) -> (r: (VmState, VmState))
    requires twins(*x, *y),
    ensures r.0 == r.1,
{
    (endpoint_state(x), endpoint_state(y))
}

/// Two endpoints that begin, or begin again, with the same options.
pub fn twin_new(version: u32, o: VMOptions, p: VMOptions, b: bool, h: AwaitingOnPolicy, g: AwaitingOnPolicy, Ghost(i): Ghost<int>, Ghost(j): Ghost<int>) -> (r: (Endpoint, Endpoint))
    requires i >= 1, j >= 1, o == p, h.m() == g.m(),
    ensures twins(r.0, r.1), r.0.journal.waiting().len() == 0,
{
    let x = endpoint_new(version, o, b, h, Ghost(i));
    let y = endpoint_new(version, p, b, g, Ghost(j));
    proof { assert(x.journal.waiting() =~= y.journal.waiting()); lemma_room(x); lemma_room(y); }
    (x, y)
}

pub fn twin_start(x: &mut Endpoint, y: &mut Endpoint, version: u32, o: VMOptions, p: VMOptions, b: bool, h: AwaitingOnPolicy, g: AwaitingOnPolicy, Ghost(n): Ghost<nat>, Ghost(m): Ghost<nat>)
    requires
        old(x).inv(), old(y).inv(), old(x).vm.opts() == old(y).vm.opts(), n > old(x).journal.sdk().cur.no, m > old(y).journal.sdk().cur.no,
        version == old(x).vm.context.negotiated_protocol_version, version == old(y).vm.context.negotiated_protocol_version, o == old(x).vm.options, p == old(y).vm.options,
        b == old(x).journal.opts().lax, h.m() == old(x).journal.opts().hints, g.m() == old(y).journal.opts().hints,
    ensures twins(*x, *y), x.core() == fresh(), x.vm.ending() is None, x.journal.waiting().len() == 0,
{
    endpoint_start(x, version, o, b, h, Ghost(n));
    endpoint_start(y, version, p, b, g, Ghost(m));
    proof { assert(x.journal.waiting() =~= y.journal.waiting()); lemma_room(*x); lemma_room(*y); }
}

// ---------------------------------------------------------------
// The calls of the program
// ---------------------------------------------------------------

proof fn lemma_before(a: Bytes, b: Bytes)
    requires before(a, b),
    ensures !before(b, a), a != b,
    decreases a.len(),
{
    if a.len() > 0 && a[0] == b[0] { lemma_before(a.drop_first(), b.drop_first()); }
}

/// The keys in order are one list only.
proof fn lemma_one_list(ks: Seq<Bytes>, ls: Seq<Bytes>)
    requires
        forall|k: Bytes| #![trigger ks.contains(k)] #![trigger ls.contains(k)] ks.contains(k) <==> ls.contains(k),
        forall|i: int, j: int| #![trigger ks[i], ks[j]] 0 <= i < j < ks.len() ==> before(ks[i], ks[j]),
        forall|i: int, j: int| #![trigger ls[i], ls[j]] 0 <= i < j < ls.len() ==> before(ls[i], ls[j]),
    ensures ks == ls,
    decreases ks.len(),
{
    if ks.len() == 0 {
        if ls.len() > 0 { assert(ls.contains(ls[0])); }
        assert(ks =~= ls);
    } else {
        assert(ks.contains(ks[0]));
        assert(ls.contains(ks[0]));
        assert(ls.contains(ls[0]));
        assert(ks.contains(ls[0]));
        let i = choose|i: int| 0 <= i < ls.len() && ls[i] == ks[0];
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == ls[0];
        if i > 0 && j > 0 { assert(before(ls[0], ls[i])); assert(before(ks[0], ks[j])); lemma_before(ls[0], ks[0]); }
        assert(ks[0] == ls[0]);
        let (k, l) = (ks.drop_first(), ls.drop_first());
        assert forall|q: Bytes| #![trigger k.contains(q)] #![trigger l.contains(q)] k.contains(q) <==> l.contains(q) by { lemma_rest(ks, q); lemma_rest(ls, q); }
        lemma_one_list(k, l);
        assert(ks =~= seq![ks[0]] + k);
        assert(ls =~= seq![ls[0]] + l);
    }
}

proof fn lemma_rest(ks: Seq<Bytes>, q: Bytes)
    requires ks.len() > 0, forall|i: int, j: int| #![trigger ks[i], ks[j]] 0 <= i < j < ks.len() ==> before(ks[i], ks[j]),
    ensures ks.drop_first().contains(q) <==> ks.contains(q) && q != ks[0],
{
    let k = ks.drop_first();
    if k.contains(q) {
        let i = choose|i: int| 0 <= i < k.len() && k[i] == q;
        assert(ks[i + 1] == q);
        assert(before(ks[0], ks[i + 1]));
        lemma_before(ks[0], q);
    }
    if ks.contains(q) && q != ks[0] {
        let i = choose|i: int| 0 <= i < ks.len() && ks[i] == q;
        assert(k[i - 1] == q);
    }
}

/// One command answers a call.
proof fn lemma_used(o: Opts, c: Core, ask: Ask, lax: bool, u: Cmd, v: Cmd)
    requires answers(o, c, ask, lax, u), answers(o, c, ask, lax, v),
    ensures u == v,
{
    if !(c.phase is Replay) && ask is GetKeys && !c.eager.partial {
        match (u.payload, v.payload) { (Some(Value::StateKeys(ks)), Some(Value::StateKeys(ls))) => { lemma_one_list(ks, ls); }, _ => {} }
    }
}

proof fn lemma_asked(o: Opts, c: Core, ask: Ask, lax: bool, e: Option<Event>, d: Option<Event>)
    requires
        e matches Some(Event::Ask { ask: a, lax: l, .. }) && a == ask && l == lax, d matches Some(Event::Ask { ask: a, lax: l, .. }) && a == ask && l == lax,
        can(o, probe(c), e->Some_0), can(o, probe(c), d->Some_0),
    ensures e == d,
{
    match (e, d) { (Some(Event::Ask { used: Some(u), .. }), Some(Event::Ask { used: Some(v), .. })) => { lemma_used(o, c, ask, lax, u, v); }, _ => {} }
}

proof fn lemma_input(o: Opts, c: Core, ok: bool, okay: bool, e: Option<Event>, d: Option<Event>)
    requires
        ask_done(o, c, Ask::Input, false, ok, e), ask_done(o, c, Ask::Input, false, okay, d),
        e matches Some(e) ==> can(o, probe(c), e), d matches Some(d) ==> can(o, probe(c), d),
    ensures e == d, ok == okay,
{
    if e matches Some(Event::Ask { .. }) && d matches Some(Event::Ask { .. }) { lemma_asked(o, c, Ask::Input, false, e, d); }
}

pub fn twin_sys_input(x: &mut Endpoint, y: &mut Endpoint) -> (r: (Result<CommandMessage, Error>, Result<CommandMessage, Error>))
    requires twins(*old(x), *old(y)),
    ensures twins(*x, *y), same_end(r.0, r.1), r.0 matches Ok(m) ==> (r.1 matches Ok(n) && m.cmd() == n.cmd()),
{
    let ghost (x0, y0, o, c) = (*x, *y, x.vm.opts(), x.core());
    let r = endpoint_sys_input(x);
    let s = endpoint_sys_input(y);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && ask_done(o, c, Ask::Input, false, r is Ok, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && ask_done(o, c, Ask::Input, false, s is Ok, b);
        lemma_did(x0, *x, a);
        lemma_did(y0, *y, b);
        lemma_input(o, c, r is Ok, s is Ok, a, b);
        lemma_same_call(x0, *x, y0, *y, a, r, s, bar(o, c, Ask::Input), bar(o, c, Ask::Input));
    }
    (r, s)
}

pub open spec fn same_answer(a: Answer, b: Answer) -> bool {
    match (a, b) { (Answer::Run(h), Answer::Run(k)) => h.handle == k.handle && h.replayed == k.replayed, _ => a == b }
}

proof fn lemma_event(x: Endpoint, y: Endpoint, ask: Ask, lax: bool, ok: bool, okay: bool, e: Option<Event>, d: Option<Event>)
    requires
        twins(x, y), asked_it(x.vm, ask, lax, ok, e), asked_it(y.vm, ask, lax, okay, d),
        e matches Some(e) ==> can(x.vm.opts(), probe(x.core()), e), d matches Some(d) ==> can(x.vm.opts(), probe(x.core()), d),
    ensures e == d, ok == okay, x.vm.ending() is None ==> roomy(x.vm, bar(x.vm.opts(), x.core(), ask)) == roomy(y.vm, bar(x.vm.opts(), x.core(), ask)),
{
    let (o, c, why, whi) = (x.vm.opts(), x.core(), roomy(x.vm, bar(x.vm.opts(), x.core(), ask)), roomy(y.vm, bar(x.vm.opts(), x.core(), ask)));
    if !(c.phase is Over) { lemma_room(x); lemma_room(y); }
    if why is Some || !runs_code(c) { lemma_refused(c, e, d, why, whi); } else { lemma_asked(o, c, ask, lax, e, d); }
}

#[verifier::spinoff_prover]
pub fn twin_call(x: &mut Endpoint, y: &mut Endpoint, q: Syscall, p: Syscall) -> (r: (Result<Answer, Error>, Result<Answer, Error>))
    requires twins(*old(x), *old(y)), ask_of(q) == ask_of(p), q is Run == p is Run,
    ensures twins(*x, *y), same_end(r.0, r.1), r.0 matches Ok(a) ==> (r.1 matches Ok(b) && same_answer(a, b)),
{
    hide(Endpoint::did);
    hide(asked_it);
    hide(tells_end);
    hide(roomy);
    hide(bar);
    hide(can);
    hide(ask_of);
    hide(core_after);
    hide(outputs);
    let ghost (x0, y0, o, c, ask, lax) = (*x, *y, x.vm.opts(), x.core(), ask_of(q).0, ask_of(q).1);
    let r = endpoint_call(x, q);
    let s = endpoint_call(y, p);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && asked_it(x0.vm, ask, lax, r is Ok, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && asked_it(y0.vm, ask, lax, s is Ok, b);
        let (why, whi) = (roomy(x0.vm, bar(o, c, ask)), roomy(y0.vm, bar(o, c, ask)));
        lemma_did(x0, *x, a);
        lemma_did(y0, *y, b);
        lemma_event(x0, y0, ask, lax, r is Ok, s is Ok, a, b);
        lemma_same_call(x0, *x, y0, *y, a, r, s, why, whi);
        if r is Ok && s is Ok {
            lemma_answers(r->Ok_0, s->Ok_0);
        }
    }
    (r, s)
}

proof fn lemma_answers(a: Answer, b: Answer)
    requires handles_of(a) == handles_of(b), a is Run == b is Run, a matches Answer::Run(h) ==> (b matches Answer::Run(k) && h.replayed == k.replayed),
    ensures same_answer(a, b),
{
    let (s, t) = (handles_of(a), handles_of(b));
    assert(s.len() == t.len());
    if s.len() > 0 { assert(s[0] == t[0]); }
    if s.len() > 1 { assert(s[1] == t[1]); }
}

proof fn lemma_listened(x0: Endpoint, x: Endpoint, y0: Endpoint, y: Endpoint, name: Option<Bytes>, ok: bool, okay: bool, a: Option<Event>, b: Option<Event>)
    requires twins(x0, y0), listened(x0.vm, name, ok, a), listened(y0.vm, name, okay, b),
    ensures a == b, ok == okay,
{
    if !(x0.core().phase is Over) { lemma_room(x0); lemma_room(y0); }
}

pub fn twin_sys_awakeable(x: &mut Endpoint, y: &mut Endpoint) -> (r: (Result<(u32, u32), Error>, Result<(u32, u32), Error>))
    requires twins(*old(x), *old(y)),
    ensures twins(*x, *y), same_end(r.0, r.1), r.0 matches Ok(a) ==> r.1 == Ok::<(u32, u32), Error>(a),
{
    let ghost (x0, y0) = (*x, *y);
    let r = endpoint_sys_awakeable(x);
    let s = endpoint_sys_awakeable(y);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && listened(x0.vm, None, r is Ok, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && listened(y0.vm, None, s is Ok, b);
        lemma_listened(x0, *x, y0, *y, None, r is Ok, s is Ok, a, b);
        lemma_same_call(x0, *x, y0, *y, a, r, s, roomy(x0.vm, None), roomy(y0.vm, None));
    }
    (r, s)
}

pub fn twin_create_signal_handle(x: &mut Endpoint, y: &mut Endpoint, n: Octets, m: Octets) -> (r: (Result<u32, Error>, Result<u32, Error>))
    requires twins(*old(x), *old(y)), n.0@ == m.0@,
    ensures twins(*x, *y), same_end(r.0, r.1), r.0 matches Ok(a) ==> r.1 == Ok::<u32, Error>(a),
{
    let ghost (x0, y0, name) = (*x, *y, Some(n.0@));
    let r = endpoint_create_signal_handle(x, n);
    let s = endpoint_create_signal_handle(y, m);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && listened(x0.vm, name, r is Ok, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && listened(y0.vm, name, s is Ok, b);
        lemma_listened(x0, *x, y0, *y, name, r is Ok, s is Ok, a, b);
        lemma_same_call(x0, *x, y0, *y, a, r, s, roomy(x0.vm, None), roomy(y0.vm, None));
    }
    (r, s)
}

/// How an await ends, but for the choices: which run is executed, which ephemeral answer is told, and the order in the tree.
pub open spec fn same_stop(e: End, d: End) -> bool {
    match (e, d) {
        (End::Run(_), End::Run(_)) => true,
        (End::Read(_), End::Read(_)) => true,
        (End::Wait { input: i, run: p, hint: h }, End::Wait { input: j, run: q, hint: k }) => i == j && p == q
            && match (h, k) { (Some((t, a)), Some((u, b))) => a == b && same_tree(t, u), (None, None) => true, _ => false },
        (End::Suspend(t), End::Suspend(u)) => same_tree(t, u),
        _ => e == d,
    }
}

/// An await takes the turns that the state gives it, and no choice changes their number.
proof fn lemma_polls(o: Opts, c: Core, f: Fut, n: nat, e: End, m: nat, d: End)
    requires can(o, probe(c), Event::Poll { f, turns: n, end: e }), can(o, probe(c), Event::Poll { f, turns: m, end: d }),
    ensures n == m, same_stop(e, d),
{
    hide(describes);
    hide(hinted);
    hide(busy);
    if !(c.phase is Live && answered(c)) {
        assert(!moves(turn(o, goes(o, c, f, n), f)));
        assert(!moves(turn(o, goes(o, c, f, m), f)));
        assert(n == m);
        let b = goes(o, c, f, n);
        match (e, d) {
            (End::Suspend(t), End::Suspend(u)) => { lemma_described(o, b, f, t, u); },
            (End::Wait { hint: Some((t, _)), .. }, End::Wait { hint: Some((u, _)), .. }) => { lemma_described(o, b, f, t, u); },
            _ => {},
        }
    }
}

proof fn lemma_described(o: Opts, c: Core, f: Fut, t: Tree, u: Tree)
    requires describes(o, c, f, t), describes(o, c, f, u),
    ensures same_tree(t, u),
{
    let w = watch(o, c, f);
    let g = choose|g: Fut| #[trigger] trims(c, w, g) && t == wire(c.handles, g);
    let k = choose|k: Fut| #[trigger] trims(c, w, k) && u == wire(c.handles, k);
    lemma_same_tree(c, c.handles, w, g, k);
}

pub open spec fn same_response(a: AwaitResponse, b: AwaitResponse) -> bool {
    match (a, b) {
        (AwaitResponse::ExecuteRun(_), AwaitResponse::ExecuteRun(_)) => true,
        (AwaitResponse::EphemeralNotificationReady(_), AwaitResponse::EphemeralNotificationReady(_)) => true,
        _ => a == b,
    }
}

/// The two were given different runs to execute. That leads them apart.
pub open spec fn other_run(r: Result<AwaitResponse, Error>, s: Result<AwaitResponse, Error>) -> bool {
    match (r, s) { (Ok(AwaitResponse::ExecuteRun(h)), Ok(AwaitResponse::ExecuteRun(k))) => h != k, _ => false }
}

/// Ends that are alike write the same, and lead to the same state but for the run that is given out.
proof fn lemma_ended(o: Opts, c: Core, f: Fut, n: nat, e: End, d: End)
    requires same_stop(e, d),
    ensures
        same_messages(outputs(o, probe(c), Event::Poll { f, turns: n, end: e }), outputs(o, probe(c), Event::Poll { f, turns: n, end: d })),
        !(e is Run) || e == d ==> core_after(o, c, Event::Poll { f, turns: n, end: e }) == core_after(o, c, Event::Poll { f, turns: n, end: d }),
{
    let g = goes_out(o, c, f, n);
    lemma_alike_self(g);
    lemma_appended(g, g, ended_out(o, e), ended_out(o, d));
}

/// What an await returns is said by how it ended, and by what it wrote last.
proof fn lemma_responses(x: CoreVM, y: CoreVM, r: Result<AwaitResponse, Error>, s: Result<AwaitResponse, Error>, e: End, d: End)
    requires
        says_end(r, e), says_end(s, d), says_over(x, r), says_over(y, s), same_stop(e, d), same_messages(x.out(), y.out()), last_error(x.out()) == last_error(y.out()),
    ensures same_end(r, s), x.ending() == y.ending(), r matches Ok(a) ==> (s matches Ok(b) && same_response(a, b)), e is Run ==> e == d || other_run(r, s),
{
    let (p, q) = (x.out(), y.out());
    if p.len() > 0 { assert(same_message(p[p.len() - 1], q[p.len() - 1])); }
}

/// After the same turns and ends that are alike.
#[verifier::spinoff_prover]
proof fn lemma_polled_alike(x0: Endpoint, x: Endpoint, y0: Endpoint, y: Endpoint, f: Fut, n: nat, e: End, d: End)
    requires twins(x0, y0), x.did(x0, Some(Event::Poll { f, turns: n, end: e })), y.did(y0, Some(Event::Poll { f, turns: n, end: d })), same_stop(e, d),
    ensures !(e is Run) || e == d ==> x.core() == y.core(), wrote(x, y), last_error(x.journal.waiting()) == last_error(y.journal.waiting()),
{
    hide(Endpoint::did);
    hide(Endpoint::inv);
    hide(same_messages);
    hide(last_error);
    hide(outputs);
    hide(core_after);
    hide(can);
    hide(same_stop);
    let (o, c) = (x0.vm.opts(), x0.core());
    lemma_did(x0, x, Some(Event::Poll { f, turns: n, end: e }));
    lemma_did(y0, y, Some(Event::Poll { f, turns: n, end: d }));
    lemma_ended(o, c, f, n, e, d);
    lemma_appended(x0.journal.waiting(), y0.journal.waiting(), outputs(o, probe(c), Event::Poll { f, turns: n, end: e }), outputs(o, probe(c), Event::Poll { f, turns: n, end: d }));
}

#[verifier::spinoff_prover]
proof fn lemma_awaited(x0: Endpoint, x: Endpoint, y0: Endpoint, y: Endpoint, f: Fut, n: nat, e: End, d: End, r: Result<AwaitResponse, Error>, s: Result<AwaitResponse, Error>)
    requires
        twins(x0, y0), x.did(x0, Some(Event::Poll { f, turns: n, end: e })), y.did(y0, Some(Event::Poll { f, turns: n, end: d })), runs_code(x0.core()),
        says_end(r, e), says_end(s, d), says_over(x.vm, r), says_over(y.vm, s), same_room(x0.vm, x.vm), same_room(y0.vm, y.vm), same_stop(e, d),
    ensures same_end(r, s), r matches Ok(a) ==> (s matches Ok(b) && same_response(a, b)), !other_run(r, s) ==> twins(x, y),
{
    hide(Endpoint::did);
    hide(Endpoint::inv);
    hide(same_messages);
    hide(last_error);
    hide(says_end);
    hide(says_over);
    hide(same_stop);
    hide(CoreVM::core);
    hide(CoreVM::room);
    lemma_polled_alike(x0, x, y0, y, f, n, e, d);
    lemma_did(x0, x, Some(Event::Poll { f, turns: n, end: e }));
    lemma_did(y0, y, Some(Event::Poll { f, turns: n, end: d }));
    lemma_room(x0);
    lemma_room(y0);
    lemma_flushed(x);
    lemma_flushed(y);
    lemma_responses(x.vm, y.vm, r, s, e, d);
    if !(x.core().phase is Over) { lemma_room(x); }
    if !(y.core().phase is Over) { lemma_room(y); }
}

pub fn twin_do_await(x: &mut Endpoint, y: &mut Endpoint, u: UnresolvedFuture, v: UnresolvedFuture) -> (r: (Result<AwaitResponse, Error>, Result<AwaitResponse, Error>))
    requires twins(*old(x), *old(y)), fut(u) == fut(v),
    ensures same_end(r.0, r.1), r.0 matches Ok(a) ==> (r.1 matches Ok(b) && same_response(a, b)), !other_run(r.0, r.1) ==> twins(*x, *y),
{
    let ghost (x0, y0, o, c, f) = (*x, *y, x.vm.opts(), x.core(), fut(u));
    let r = endpoint_do_await(x, u);
    let s = endpoint_do_await(y, v);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && awaited_it(c, f, r, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && awaited_it(c, f, s, b);
        if runs_code(c) {
            lemma_did(x0, *x, a);
            lemma_did(y0, *y, b);
            match (a, b) {
                (Some(Event::Poll { turns: n, end: e, .. }), Some(Event::Poll { turns: m, end: d, .. })) => {
                    lemma_polls(o, c, f, n, e, m, d);
                    lemma_awaited(x0, *x, y0, *y, f, n, e, d, r, s);
                },
                _ => {},
            }
        } else {
            assert(a == b);
            lemma_same_call(x0, *x, y0, *y, a, r, s, None, None);
        }
    }
    (r, s)
}

pub fn twin_is_completed(x: &mut Endpoint, y: &mut Endpoint, handle: u32) -> (r: (bool, bool))
    requires twins(*old(x), *old(y)),
    ensures twins(*x, *y), r.0 == r.1,
{
    let ghost (x0, y0) = (*x, *y);
    let r = endpoint_is_completed(x, handle);
    let s = endpoint_is_completed(y, handle);
    proof { lemma_twins(x0, *x, y0, *y, if x0.core().phase is Replay || x0.core().phase is Live { Some(Event::Peek(handle as nat)) } else { None }); }
    (r, s)
}

pub open spec fn same_result(r: Option<NotificationResult>, s: Option<NotificationResult>) -> bool {
    match (r, s) { (Some(v), Some(w)) => v.m() == w.m(), (None, None) => true, _ => false }
}

pub fn twin_take_notification(x: &mut Endpoint, y: &mut Endpoint, handle: u32) -> (r: (Result<Option<NotificationResult>, Error>, Result<Option<NotificationResult>, Error>))
    requires twins(*old(x), *old(y)),
    ensures twins(*x, *y), same_end(r.0, r.1), r.0 matches Ok(v) ==> (r.1 matches Ok(w) && same_result(v, w)),
{
    let ghost (x0, y0, o, c) = (*x, *y, x.vm.opts(), x.core());
    let r = endpoint_take_notification(x, handle);
    let s = endpoint_take_notification(y, handle);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && took_it(o, c, handle as nat, r, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && took_it(o, c, handle as nat, s, b);
        assert(a == b);
        lemma_same_call(x0, *x, y0, *y, a, r, s, None, None);
    }
    (r, s)
}

pub fn twin_ephemeral_state_get(x: &mut Endpoint, y: &mut Endpoint, k: Octets, l: Octets) -> (r: (Result<u32, Error>, Result<u32, Error>))
    requires twins(*old(x), *old(y)), k.0@ == l.0@,
    ensures twins(*x, *y), same_end(r.0, r.1), r.0 matches Ok(a) ==> r.1 == Ok::<u32, Error>(a),
{
    let ghost (x0, y0, o, c, key) = (*x, *y, x.vm.opts(), x.core(), k.0@);
    let r = endpoint_ephemeral_state_get(x, k);
    let s = endpoint_ephemeral_state_get(y, l);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && read_it(x0.vm, key, r, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && read_it(y0.vm, key, s, b);
        if !(c.phase is Over) { lemma_room(x0); lemma_room(y0); }
        assert(a == b);
        lemma_same_call(x0, *x, y0, *y, a, r, s, roomy(x0.vm, read_bar(o)), roomy(y0.vm, read_bar(o)));
    }
    (r, s)
}

pub fn twin_take_ephemeral_notification(x: &mut Endpoint, y: &mut Endpoint, id: u32) -> (r: (Result<Option<NotificationResult>, Error>, Result<Option<NotificationResult>, Error>))
    requires twins(*old(x), *old(y)),
    ensures twins(*x, *y), same_end(r.0, r.1), r.0 matches Ok(v) ==> (r.1 matches Ok(w) && same_result(v, w)),
{
    let ghost (x0, y0, c) = (*x, *y, x.core());
    let r = endpoint_take_ephemeral_notification(x, id);
    let s = endpoint_take_ephemeral_notification(y, id);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && read_taken(c, id as nat, r, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && read_taken(c, id as nat, s, b);
        assert(a == b);
        lemma_same_call(x0, *x, y0, *y, a, r, s, take_bar(c), take_bar(c));
    }
    (r, s)
}

pub fn twin_sys_end(x: &mut Endpoint, y: &mut Endpoint) -> (r: (Result<(), Error>, Result<(), Error>))
    requires twins(*old(x), *old(y)),
    ensures twins(*x, *y), same_end(r.0, r.1),
{
    let ghost (x0, y0, c) = (*x, *y, x.core());
    let r = endpoint_sys_end(x);
    let s = endpoint_sys_end(y);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && stopped(c, x0.vm.ending() is None, r is Ok, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && stopped(c, y0.vm.ending() is None, s is Ok, b);
        assert(a == b);
        lemma_same_call(x0, *x, y0, *y, a, r, s, None, None);
    }
    (r, s)
}

pub open spec fn same_exit(v: RunExitResult, w: RunExitResult) -> bool {
    match (v, w) {
        (RunExitResult::Success(a), RunExitResult::Success(b)) => a.m() == b.m(),
        (RunExitResult::TerminalFailure(f), RunExitResult::TerminalFailure(g)) => f.m() == g.m(),
        (RunExitResult::RetryableFailure { attempt_duration: s, error: e }, RunExitResult::RetryableFailure { attempt_duration: t, error: d }) =>
            s == t && e.m() == d.m() && e.message.m() == d.message.m() && e.metadata.m() == d.metadata.m(),
        _ => false,
    }
}

pub fn twin_propose_run_completion<H: HostPolicy>(x: &mut Endpoint, y: &mut Endpoint, handle: u32, v: RunExitResult, w: RunExitResult, p: H, q: H) -> (r: (Result<(), Error>, Result<(), Error>))
    requires twins(*old(x), *old(y)), same_exit(v, w), p.may_pause() == q.may_pause(), forall|i: super::context::EntryRetryInfo| #[trigger] p.answer(i) == q.answer(i),
    ensures twins(*x, *y), same_end(r.0, r.1),
{
    let ghost (x0, y0, o, c, h) = (*x, *y, x.vm.opts(), x.core(), handle as nat);
    let r = endpoint_propose_run_completion(x, handle, v, p);
    let s = endpoint_propose_run_completion(y, handle, w, q);
    proof {
        let a = choose|a: Option<Event>| #[trigger] x.did(x0, a) && proposed_it(o, c, h, v, Policy(p), x0.vm.ending() is None, r is Ok, a);
        let b = choose|b: Option<Event>| #[trigger] y.did(y0, b) && proposed_it(o, c, h, w, Policy(q), y0.vm.ending() is None, s is Ok, b);
        assert(failure_metadata(v) == failure_metadata(w));
        assert(a == b);
        let why = propose_bar(o, c, h, v, p.may_pause());
        lemma_same_call(x0, *x, y0, *y, a, r, s, why, why);
    }
    (r, s)
}

} // verus!
