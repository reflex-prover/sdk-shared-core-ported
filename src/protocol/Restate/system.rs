//! The runtime and the endpoints that run the attempts, over a network. An attempt can be given up while it still runs,
//! and the next one can start at another endpoint: the endpoints keep their attempts apart, and the runtime tells them
//! apart by the stream.
use vstd::prelude::*;
use super::types::*;
use super::core::*;
use super::attempt::*;
use super::props::*;
use super::inv::*;
use super::step::*;
use super::pair::*;
use super::blame::*;
use super::runtime::*;
use super::hear::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

// ---------------------------------------------------------------
// An endpoint
// ---------------------------------------------------------------

/// An endpoint runs one attempt at a time. A crash, or a new request, ends one and starts the next with nothing.
pub struct Sdk {
    pub past: Seq<Attempt>,
    pub cur: Attempt,
}

pub enum Act {
    /// The request `no` starts an attempt.
    Start { no: nat },
    /// Message `idx` of the request `no` is handed in.
    Hear { no: nat, idx: nat, msg: InMsg },
    Do(Event),
}

pub open spec fn may(o: Opts, s: Sdk, x: Act) -> bool {
    match x {
        Act::Start { no } => no > s.cur.no,
        Act::Hear { no, idx, msg } => no == s.cur.no && idx == s.cur.received,
        Act::Do(e) => !(e is Receive) && can(o, s.cur, e),
    }
}

pub open spec fn event_of(x: Act) -> Event { match x { Act::Do(e) => e, Act::Hear { msg, .. } => Event::Receive(msg), _ => Event::CloseInput } }

pub open spec fn then(o: Opts, s: Sdk, x: Act) -> Sdk {
    match x {
        Act::Start { no } => Sdk { past: s.past.push(s.cur), cur: new_attempt(no) },
        _ => Sdk { cur: advance(o, s.cur, event_of(x)), ..s },
    }
}

pub open spec fn emitted(o: Opts, s: Sdk, x: Act) -> Seq<OutMsg> { match x { Act::Start { .. } => seq![], _ => outputs(o, s.cur, event_of(x)) } }

pub open spec fn endpoint() -> Sdk { Sdk { past: seq![], cur: new_attempt(0) } }

pub open spec fn count(s: Sdk) -> int { s.past.len() as int + 1 }

pub open spec fn attempt(s: Sdk, i: int) -> Attempt { if i < s.past.len() { s.past[i] } else { s.cur } }

// ---------------------------------------------------------------
// The network
// ---------------------------------------------------------------

pub enum Body {
    Down(InMsg),
    Up(OutMsg),
}

/// Message `idx` of the stream `no`, in one direction. The transport keeps the order of a stream.
pub struct Packet {
    pub src: int,
    pub dst: int,
    pub no: nat,
    pub idx: nat,
    pub body: Body,
}

pub struct Sys {
    pub rt: Runtime,
    /// The endpoint `i` is `sdks[i - 1]`.
    pub sdks: Seq<Sdk>,
    pub net: Set<Packet>,
}

pub open spec fn up_packets(me: int, a: Attempt, out: Seq<OutMsg>) -> Seq<Packet> {
    Seq::new(out.len(), |i: int| Packet { src: me, dst: 0, no: a.no, idx: (a.sent.len() + i) as nat, body: Body::Up(out[i]) })
}

pub open spec fn down_packets(r: Runtime, x: RtAct) -> Seq<Packet> {
    match rt_said(r, x) {
        Some(m) => { let (dst, no, idx) = rt_where(r, x); seq![Packet { src: 0, dst, no, idx, body: Body::Down(m) }] },
        None => seq![],
    }
}

/// The packet an act consumes.
pub open spec fn wants(me: int, x: Act) -> Option<Packet> {
    match x { Act::Hear { no, idx, msg } => Some(Packet { src: 0, dst: me, no, idx, body: Body::Down(msg) }), _ => None }
}
pub open spec fn rt_wants(x: RtAct) -> Option<Packet> {
    match x { RtAct::Take { src, no, idx, msg } => Some(Packet { src, dst: 0, no, idx, body: Body::Up(msg) }), _ => None }
}

pub open spec fn sdk_step(o: Opts, s: Sys, t: Sys, i: int, x: Act) -> bool {
    &&& 1 <= i <= s.sdks.len() && may(o, s.sdks[i - 1], x)
    &&& wants(i, x) matches Some(p) ==> s.net.contains(p)
    &&& t.rt == s.rt && t.sdks == s.sdks.update(i - 1, then(o, s.sdks[i - 1], x))
    &&& t.net == s.net.union(up_packets(i, s.sdks[i - 1].cur, emitted(o, s.sdks[i - 1], x)).to_set())
}

pub open spec fn rt_step(s: Sys, t: Sys, x: RtAct) -> bool {
    &&& rt_can(s.rt, x)
    &&& rt_wants(x) matches Some(p) ==> s.net.contains(p)
    &&& t.rt == rt_then(s.rt, x) && t.sdks == s.sdks && t.net == s.net.union(down_packets(s.rt, x).to_set())
}

pub open spec fn sys_next(o: Opts, s: Sys, t: Sys) -> bool {
    (exists|i: int, x: Act| #[trigger] sdk_step(o, s, t, i, x)) || (exists|x: RtAct| #[trigger] rt_step(s, t, x))
}

/// `n` endpoints; the journal holds the input.
pub open spec fn sys_init(n: nat, input: Cmd) -> Sys {
    Sys { rt: Runtime { journal: seq![Entry::Cmd(input)], streams: seq![] }, sdks: Seq::new(n, |i: int| endpoint()), net: Set::empty() }
}

// ---------------------------------------------------------------
// The invariant
// ---------------------------------------------------------------

pub open spec fn has(s: Sys, i: int, k: int) -> bool { 1 <= i <= s.sdks.len() && 0 <= k < count(s.sdks[i - 1]) }

pub open spec fn att(s: Sys, i: int, k: int) -> Attempt { attempt(s.sdks[i - 1], k) }

pub open spec fn attempt_ok(o: Opts, a: Attempt) -> bool { inv(o, a) && open_ok(o, a) && blame_ok(o, a) && proposals_ok(a) }

/// The attempt of endpoint `i` on stream `no` sent `m` as its message `idx`.
pub open spec fn spoke(s: Sys, i: int, no: nat, idx: nat, m: OutMsg) -> bool {
    exists|k: int| #[trigger] has(s, i, k) && att(s, i, k).no == no && idx < att(s, i, k).sent.len() && att(s, i, k).sent[idx as int] == m
}

/// The stream the attempt `a` of endpoint `i` is on, if the runtime has started it.
pub open spec fn on_stream(r: Runtime, i: int, a: Attempt) -> bool { 1 <= a.no <= r.streams.len() && r.streams[a.no - 1].dst == i }

pub open spec fn linked(r: Runtime, i: int, a: Attempt) -> bool {
    if on_stream(r, i, a) {
        let s = r.streams[a.no - 1];
        &&& heard(r.journal, s, a)
        &&& s.got <= a.sent.len() && s.wrote == commands(a.sent.take(s.got as int))
    } else { unheard(a) }
}

pub open spec fn packet_ok(s: Sys, p: Packet) -> bool {
    match p.body {
        Body::Down(m) => 1 <= p.no <= s.rt.streams.len() && s.rt.streams[p.no - 1].dst == p.dst && p.idx < s.rt.streams[p.no - 1].down.len()
            && s.rt.streams[p.no - 1].down[p.idx as int] == m,
        Body::Up(m) => spoke(s, p.src, p.no, p.idx, m),
    }
}

/// An entry that stands for an ack records what the attempt of that stream proposed.
pub open spec fn entry_ok(s: Sys, e: Entry) -> bool {
    e matches Entry::Note { note, by: Some(no) } ==> 1 <= no <= s.rt.streams.len() && note.id is Completion
        && exists|q: nat| #[trigger] spoke(s, s.rt.streams[no - 1].dst, no, q, OutMsg::Propose { id: note.id->Completion_0, value: note.value, ack: true })
}

pub open spec fn sdks_ok(o: Opts, s: Sys) -> bool {
    &&& forall|i: int, k: int| #[trigger] has(s, i, k) ==> attempt_ok(o, att(s, i, k)) && linked(s.rt, i, att(s, i, k))
    &&& forall|i: int, k: int, l: int| #[trigger] has(s, i, k) && #[trigger] has(s, i, l) && k < l ==> att(s, i, k).no < att(s, i, l).no
}

pub open spec fn sys_inv(o: Opts, s: Sys) -> bool {
    &&& rt_ok(s.rt) && s.rt.journal.len() > 0
    &&& sdks_ok(o, s)
    &&& forall|p: Packet| #[trigger] s.net.contains(p) ==> packet_ok(s, p)
    &&& forall|e: int| 0 <= e < s.rt.journal.len() ==> entry_ok(s, #[trigger] s.rt.journal[e])
    // what was taken was sent
    &&& forall|k: int| 0 <= k < s.rt.streams.len() && (#[trigger] s.rt.streams[k]).got > 0 ==> exists|l: int| #[trigger] has(s, s.rt.streams[k].dst, l) && att(s, s.rt.streams[k].dst, l).no == k + 1
    &&& forall|k: int| 0 <= k < s.rt.streams.len() && (#[trigger] s.rt.streams[k]).got == 0 ==> s.rt.streams[k].wrote.len() == 0
}

pub proof fn lemma_sys_init(o: Opts, n: nat, input: Cmd)
    ensures sys_inv(o, sys_init(n, input)),
{
    let s = sys_init(n, input);
    lemma_new(o, 0);
    lemma_blame_new(o, 0);
    assert forall|i: int, k: int| #[trigger] has(s, i, k) implies attempt_ok(o, att(s, i, k)) && linked(s.rt, i, att(s, i, k)) by {}
}

/// Attempts are only added, and only say more.
pub open spec fn grown(s: Sys, t: Sys) -> bool {
    &&& t.sdks.len() == s.sdks.len()
    &&& forall|i: int, k: int| #[trigger] has(s, i, k) ==> has(t, i, k) && att(t, i, k).no == att(s, i, k).no && att(s, i, k).sent.is_prefix_of(att(t, i, k).sent)
}

proof fn lemma_spoke_kept(s: Sys, t: Sys, i: int, no: nat, idx: nat, m: OutMsg)
    requires grown(s, t), spoke(s, i, no, idx, m),
    ensures spoke(t, i, no, idx, m),
{
    let k = choose|k: int| #[trigger] has(s, i, k) && att(s, i, k).no == no && idx < att(s, i, k).sent.len() && att(s, i, k).sent[idx as int] == m;
    assert(has(t, i, k));
    assert(att(t, i, k).sent[idx as int] == att(s, i, k).sent[idx as int]);
}

/// Of the attempts on one stream there is one.
proof fn lemma_spoke_by(o: Opts, s: Sys, i: int, k: int, idx: nat, m: OutMsg)
    requires sdks_ok(o, s), has(s, i, k), spoke(s, i, att(s, i, k).no, idx, m),
    ensures idx < att(s, i, k).sent.len(), att(s, i, k).sent[idx as int] == m,
{
    let no = att(s, i, k).no;
    let l = choose|l: int| #[trigger] has(s, i, l) && att(s, i, l).no == no && idx < att(s, i, l).sent.len() && att(s, i, l).sent[idx as int] == m;
    if l < k { assert(att(s, i, l).no < att(s, i, k).no); }
    if k < l { assert(att(s, i, k).no < att(s, i, l).no); }
}

// ---------------------------------------------------------------
// A step of the runtime
// ---------------------------------------------------------------

proof fn lemma_streams_kept(r: Runtime, x: RtAct, k: int)
    requires rt_can(r, x), 0 <= k < r.streams.len(),
    ensures ({
        let (s, t) = (r.streams[k], rt_then(r, x).streams[k]);
        &&& k < rt_then(r, x).streams.len() && t.dst == s.dst && t.base == s.base
        &&& s.down.is_prefix_of(t.down) && s.marks.is_prefix_of(t.marks)
        &&& t.got == s.got && t.wrote == s.wrote || (x is Take && k == r.streams.len() - 1)
    }),
{
    let (s, t) = (r.streams[k], rt_then(r, x).streams[k]);
    assert(t.down.take(s.down.len() as int) =~= s.down);
    assert(t.marks.take(s.marks.len() as int) =~= s.marks);
}

/// What was heard stays heard while the journal grows.
proof fn lemma_heard_kept(o: Opts, r: Runtime, x: RtAct, a: Attempt)
    requires rt_ok(r), rt_can(r, x), 1 <= a.no <= r.streams.len(), heard(r.journal, r.streams[a.no - 1], a),
    ensures heard(rt_then(r, x).journal, rt_then(r, x).streams[a.no - 1], a),
{
    let k = a.no - 1;
    let q = rt_then(r, x);
    let (s, t) = (r.streams[k], q.streams[k]);
    lemma_streams_kept(r, x, k);
    lemma_rt_step(r, x);
    assert(stream_ok(r, k));
    let u = reach(s, a.received);
    if a.received > 0 {
        let m = a.received - 1;
        assert(t.marks[m] == s.marks[m]);
        assert(message_ok(r.journal, s, (k + 1) as nat, m));
    }
    assert(u <= r.journal.len());
    assert(q.journal.take(u as int) =~= r.journal.take(u as int));
    assert(q.journal.take(s.base as int) =~= r.journal.take(s.base as int));
    assert(q.journal.take(least(u, s.base) as int) =~= r.journal.take(least(u, s.base) as int));
}

pub proof fn lemma_rt(o: Opts, s: Sys, t: Sys, x: RtAct)
    requires sys_inv(o, s), rt_step(s, t, x),
    ensures sys_inv(o, t),
{
    let (r, q) = (s.rt, t.rt);
    lemma_rt_step(r, x);
    assert(grown(s, t)) by {
        assert forall|i: int, k: int| #[trigger] has(s, i, k) implies has(t, i, k) && att(t, i, k).no == att(s, i, k).no && att(s, i, k).sent.is_prefix_of(att(t, i, k).sent) by {
            assert(att(s, i, k).sent.take(att(s, i, k).sent.len() as int) =~= att(s, i, k).sent);
        }
    }
    let n = r.streams.len() as int;
    if let RtAct::Take { src, no, idx, msg } = x {
        let p = Packet { src, dst: 0, no, idx, body: Body::Up(msg) };
        assert(s.net.contains(p) && packet_ok(s, p));
    }
    assert forall|i: int, k: int| #[trigger] has(t, i, k) implies attempt_ok(o, att(t, i, k)) && linked(q, i, att(t, i, k)) by {
        assert(has(s, i, k));
        lemma_rt_linked(o, s, x, i, k);
    }
    assert forall|i: int, k: int, l: int| #[trigger] has(t, i, k) && #[trigger] has(t, i, l) && k < l implies att(t, i, k).no < att(t, i, l).no by {
        assert(has(s, i, k) && has(s, i, l));
    }
    assert forall|p: Packet| #[trigger] t.net.contains(p) implies packet_ok(t, p) by { lemma_rt_packet(o, s, t, x, p); }
    assert forall|e: int| 0 <= e < q.journal.len() implies entry_ok(t, #[trigger] q.journal[e]) by { lemma_rt_entry(o, s, t, x, e); }
    assert forall|k: int| 0 <= k < q.streams.len() && (#[trigger] q.streams[k]).got > 0 implies
        exists|l: int| #[trigger] has(t, q.streams[k].dst, l) && att(t, q.streams[k].dst, l).no == k + 1 by {
        lemma_streams_kept(r, x, k);
        let d = r.streams[k].dst;
        let l = if r.streams[k].got > 0 { choose|l: int| #[trigger] has(s, d, l) && att(s, d, l).no == k + 1 } else {
            choose|l: int| #[trigger] has(s, d, l) && att(s, d, l).no == n && r.streams[k].got < att(s, d, l).sent.len()
        };
        assert(has(s, d, l) && att(s, d, l).no == k + 1);
        assert(has(t, d, l));
    }
    assert forall|k: int| 0 <= k < q.streams.len() && (#[trigger] q.streams[k]).got == 0 implies q.streams[k].wrote.len() == 0 by {
        if k < n { lemma_streams_kept(r, x, k); assert(r.streams[k].got == 0); }
    }
}

proof fn lemma_rt_linked(o: Opts, s: Sys, x: RtAct, i: int, k: int)
    requires sys_inv(o, s), rt_can(s.rt, x), rt_wants(x) matches Some(p) ==> s.net.contains(p) && packet_ok(s, p), has(s, i, k),
    ensures linked(rt_then(s.rt, x), i, att(s, i, k)),
{
    let (r, q) = (s.rt, rt_then(s.rt, x));
    let a = att(s, i, k);
    assert(attempt_ok(o, a) && linked(r, i, a));
    let n = r.streams.len();
    if on_stream(r, i, a) {
        let j = a.no - 1;
        lemma_streams_kept(r, x, j);
        lemma_heard_kept(o, r, x, a);
        if let RtAct::Take { src, no, idx, msg } = x {
            if j == n - 1 {
                lemma_spoke_by(o, s, i, k, idx, msg);
                assert(a.sent.take(idx as int + 1).drop_last() =~= a.sent.take(idx as int));
                assert(q.streams[j].wrote =~= commands(a.sent.take(idx as int + 1)));
            }
        }
    } else if on_stream(q, i, a) {
        // the stream that has just begun
        assert(a.no == n + 1);
        let t = q.streams[n as int];
        assert(q.journal.take(0) =~= seq![]);
        assert(held(jcmds(q.journal.take(0))) =~= a.given);
        assert(a.arrived =~= jnotes(q.journal.take(0)));
        assert(a.arrived.take(0) =~= a.arrived);
        assert(a.sent.take(0) =~= seq![]);
        assert(t.wrote =~= commands(a.sent.take(0)));
    }
}

proof fn lemma_rt_packet(o: Opts, s: Sys, t: Sys, x: RtAct, p: Packet)
    requires sys_inv(o, s), rt_step(s, t, x), grown(s, t), t.net.contains(p),
    ensures packet_ok(t, p),
{
    let (r, q) = (s.rt, t.rt);
    let n = r.streams.len() as int;
    if s.net.contains(p) {
        assert(packet_ok(s, p));
        match p.body {
            Body::Down(m) => {
                lemma_streams_kept(r, x, p.no - 1);
                assert(q.streams[p.no - 1].down[p.idx as int] == r.streams[p.no - 1].down[p.idx as int]);
            },
            Body::Up(m) => lemma_spoke_kept(s, t, p.src, p.no, p.idx, m),
        }
    } else {
        assert(down_packets(r, x).contains(p));
        assert(p == down_packets(r, x)[0]);
        if n > 0 { assert(stream_ok(r, n - 1)); }
    }
}

proof fn lemma_rt_entry(o: Opts, s: Sys, t: Sys, x: RtAct, e: int)
    requires sys_inv(o, s), rt_step(s, t, x), grown(s, t), 0 <= e < t.rt.journal.len(),
        rt_wants(x) matches Some(p) ==> packet_ok(s, p),
    ensures entry_ok(t, t.rt.journal[e]),
{
    let (r, q) = (s.rt, t.rt);
    if e < r.journal.len() {
        lemma_rt_step(r, x);
        assert(q.journal[e] == r.journal[e]);
        assert(entry_ok(s, r.journal[e]));
        if let Entry::Note { note, by: Some(no) } = r.journal[e] {
            let m = OutMsg::Propose { id: note.id->Completion_0, value: note.value, ack: true };
            let d = r.streams[no - 1].dst;
            lemma_streams_kept(r, x, no - 1);
            let k = choose|k: nat| #[trigger] spoke(s, d, no, k, m);
            lemma_spoke_kept(s, t, d, no, k, m);
        }
    } else if let RtAct::Take { src, no, idx, msg } = x {
        lemma_streams_kept(r, x, no - 1);
        lemma_spoke_kept(s, t, src, no, idx, msg);
        if let OutMsg::Propose { id, value, ack } = msg {
            if ack { assert(spoke(t, q.streams[no - 1].dst, no, idx, OutMsg::Propose { id, value, ack: true })); }
        }
    }
}

// ---------------------------------------------------------------
// A step of an endpoint
// ---------------------------------------------------------------

pub proof fn lemma_sdk(o: Opts, s: Sys, t: Sys, i: int, x: Act)
    requires sys_inv(o, s), sdk_step(o, s, t, i, x),
    ensures sys_inv(o, t),
{
    let r = s.rt;
    let (d, e) = (s.sdks[i - 1], t.sdks[i - 1]);
    lemma_sdk_grown(o, s, t, i, x);
    assert forall|j: int, k: int| #[trigger] has(t, j, k) implies attempt_ok(o, att(t, j, k)) && linked(r, j, att(t, j, k)) by {
        if j != i || (k < d.past.len()) || (x is Start && k == d.past.len()) {
            assert(has(s, j, k));
            assert(att(t, j, k) == att(s, j, k));
        } else {
            lemma_sdk_current(o, s, i, x);
            assert(att(t, i, k) == e.cur);
        }
    }
    assert forall|j: int, k: int, l: int| #[trigger] has(t, j, k) && #[trigger] has(t, j, l) && k < l implies att(t, j, k).no < att(t, j, l).no by {
        if j == i && x is Start && l == count(d) {
            assert(has(s, i, k));
            assert(att(t, i, k) == att(s, i, k));
            assert(has(s, i, d.past.len() as int));
            if k < d.past.len() { assert(att(s, i, k).no < att(s, i, d.past.len() as int).no); }
        } else {
            assert(has(s, j, k) && has(s, j, l));
            assert(att(t, j, k).no == att(s, j, k).no && att(t, j, l).no == att(s, j, l).no);
        }
    }
    assert forall|p: Packet| #[trigger] t.net.contains(p) implies packet_ok(t, p) by { lemma_sdk_packet(o, s, t, i, x, p); }
    assert forall|j: int| 0 <= j < r.journal.len() implies entry_ok(t, #[trigger] r.journal[j]) by {
        assert(entry_ok(s, r.journal[j]));
        if let Entry::Note { note, by: Some(no) } = r.journal[j] {
            let m = OutMsg::Propose { id: note.id->Completion_0, value: note.value, ack: true };
            let k = choose|k: nat| #[trigger] spoke(s, r.streams[no - 1].dst, no, k, m);
            lemma_spoke_kept(s, t, r.streams[no - 1].dst, no, k, m);
        }
    }
    assert forall|k: int| 0 <= k < r.streams.len() && (#[trigger] r.streams[k]).got > 0 implies
        exists|l: int| #[trigger] has(t, r.streams[k].dst, l) && att(t, r.streams[k].dst, l).no == k + 1 by {
        let l = choose|l: int| #[trigger] has(s, r.streams[k].dst, l) && att(s, r.streams[k].dst, l).no == k + 1;
        assert(has(t, r.streams[k].dst, l));
    }
}

proof fn lemma_sdk_grown(o: Opts, s: Sys, t: Sys, i: int, x: Act)
    requires sys_inv(o, s), sdk_step(o, s, t, i, x),
    ensures grown(s, t),
{
    let d = s.sdks[i - 1];
    assert forall|j: int, k: int| #[trigger] has(s, j, k) implies has(t, j, k) && att(t, j, k).no == att(s, j, k).no && att(s, j, k).sent.is_prefix_of(att(t, j, k).sent) by {
        let a = att(s, j, k);
        assert(a.sent.take(a.sent.len() as int) =~= a.sent);
        if j == i && k == d.past.len() {
            if !(x is Start) { assert(att(t, i, k).sent.take(a.sent.len() as int) =~= a.sent); }
        }
    }
}

proof fn lemma_sdk_packet(o: Opts, s: Sys, t: Sys, i: int, x: Act, p: Packet)
    requires sys_inv(o, s), sdk_step(o, s, t, i, x), grown(s, t), t.net.contains(p),
    ensures packet_ok(t, p),
{
    let d = s.sdks[i - 1];
    if s.net.contains(p) {
        assert(packet_ok(s, p));
        if let Body::Up(m) = p.body { lemma_spoke_kept(s, t, p.src, p.no, p.idx, m); }
    } else {
        let out = emitted(o, d, x);
        let ps = up_packets(i, d.cur, out);
        assert(ps.contains(p));
        let q = choose|q: int| 0 <= q < ps.len() && ps[q] == p;
        assert(!(x is Start));
        let k = d.past.len() as int;
        assert(has(t, i, k));
        assert(att(t, i, k).sent == d.cur.sent + out);
        assert(att(t, i, k).sent[p.idx as int] == out[q]);
    }
}

/// The attempt that acted.
proof fn lemma_sdk_current(o: Opts, s: Sys, i: int, x: Act)
    requires sys_inv(o, s), 1 <= i <= s.sdks.len(), may(o, s.sdks[i - 1], x), wants(i, x) matches Some(p) ==> s.net.contains(p),
    ensures attempt_ok(o, then(o, s.sdks[i - 1], x).cur), linked(s.rt, i, then(o, s.sdks[i - 1], x).cur),
{
    let r = s.rt;
    let d = s.sdks[i - 1];
    let a = d.cur;
    let b = then(o, d, x).cur;
    let k = d.past.len() as int;
    assert(has(s, i, k) && att(s, i, k) == a);
    match x {
        Act::Start { no } => {
            lemma_new(o, no);
            lemma_blame_new(o, no);
            if on_stream(r, i, b) { lemma_opened(o, s, i, no); }
        },
        _ => {
            let e = event_of(x);
            lemma_step(o, a, e);
            lemma_blame_step(o, a, e);
            lemma_proposals_step(o, a, e);
            if let Act::Hear { no, idx, msg } = x {
                let p = Packet { src: 0, dst: i, no, idx, body: Body::Down(msg) };
                assert(packet_ok(s, p));
                lemma_hears(o, s, i);
            } else {
                lemma_apart(o, a, e);
                if on_stream(r, i, a) {
                    let got = r.streams[a.no - 1].got as int;
                    assert(b.sent.take(got) =~= a.sent.take(got));
                }
            }
        },
    }
}

/// A new attempt on a stream that has begun: nothing was taken from it yet.
proof fn lemma_opened(o: Opts, s: Sys, i: int, no: nat)
    requires sys_inv(o, s), 1 <= i <= s.sdks.len(), no > s.sdks[i - 1].cur.no, 1 <= no <= s.rt.streams.len(), s.rt.streams[no - 1].dst == i,
    ensures linked(s.rt, i, new_attempt(no)),
{
    let r = s.rt;
    let t = r.streams[no - 1];
    let a = new_attempt(no);
    let last = s.sdks[i - 1].past.len() as int;
    if t.got > 0 {
        let l = choose|l: int| #[trigger] has(s, i, l) && att(s, i, l).no == no;
        assert(has(s, i, last));
        if l < last { assert(att(s, i, l).no < att(s, i, last).no); }
    }
    assert(stream_ok(r, no - 1));
    assert(r.journal.take(0) =~= seq![]);
    assert(held(jcmds(r.journal.take(0))) =~= a.given);
    assert(a.arrived =~= jnotes(r.journal.take(0)));
    assert(a.arrived.take(0) =~= a.arrived);
    assert(a.sent.take(0) =~= seq![]);
    assert(t.wrote =~= commands(a.sent.take(0)));
}

proof fn lemma_hears(o: Opts, s: Sys, i: int)
    requires sys_inv(o, s), 1 <= i <= s.sdks.len(), ({
        let a = s.sdks[i - 1].cur;
        on_stream(s.rt, i, a) && a.received < s.rt.streams[a.no - 1].down.len()
    }),
    ensures ({
        let a = s.sdks[i - 1].cur;
        linked(s.rt, i, advance(o, a, Event::Receive(s.rt.streams[a.no - 1].down[a.received as int])))
    }),
{
    let r = s.rt;
    let a = s.sdks[i - 1].cur;
    let k = s.sdks[i - 1].past.len() as int;
    assert(has(s, i, k) && att(s, i, k) == a);
    let st = r.streams[a.no - 1];
    let m = a.received as int;
    let msg = st.down[m];
    assert(stream_ok(r, a.no - 1));
    let j = a.no - 1;
    assert((j + 1) as nat == a.no);
    assert(message_ok(r.journal, st, (j + 1) as nat, m));
    if m > 0 { assert(message_ok(r.journal, st, (j + 1) as nat, m - 1)); }
    if up(a) {
        assert forall|e: int| st.base <= e < r.journal.len() implies ack_fits(a.core, #[trigger] r.journal[e], a.no) by {
            assert(entry_ok(s, r.journal[e]));
            if let Entry::Note { note, by } = r.journal[e] {
                if let NoteId::Completion(id) = note.id {
                    if by == Some(a.no) && a.core.proposed.dom().contains(id) {
                        let want = OutMsg::Propose { id, value: note.value, ack: true };
                        let q = choose|q: nat| #[trigger] spoke(s, i, a.no, q, want);
                        lemma_spoke_by(o, s, i, k, q, want);
                        let p = choose|p: int| 0 <= p < a.sent.len() && #[trigger] a.sent[p] == (OutMsg::Propose { id, value: a.core.proposed[id], ack: true });
                        assert(proposes(a.sent[p], id) && proposes(a.sent[q as int], id));
                    }
                }
            }
        }
    }
    lemma_hear(o, r.journal, st, a.no, a);
    let b = advance(o, a, Event::Receive(msg));
    assert(b.sent.take(st.got as int) =~= a.sent.take(st.got as int));
}

pub proof fn lemma_sys_next(o: Opts, s: Sys, t: Sys)
    requires sys_inv(o, s), sys_next(o, s, t),
    ensures sys_inv(o, t),
{
    if exists|i: int, x: Act| #[trigger] sdk_step(o, s, t, i, x) {
        let (i, x) = choose|i: int, x: Act| #[trigger] sdk_step(o, s, t, i, x);
        lemma_sdk(o, s, t, i, x);
    } else {
        let x = choose|x: RtAct| #[trigger] rt_step(s, t, x);
        lemma_rt(o, s, t, x);
    }
}

} // verus!
