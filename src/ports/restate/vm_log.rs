//! The ghost journal of one endpoint: every attempt it ran, what crossed its boundary, and its log. Each action is recorded
//! whole. The messages of an action are recorded as sent when the state machine writes them; they cross the boundary when
//! the host takes the output.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_compose::node_cert_from;
use crate::protocol::ghost_log_handle::{apply_all, GHist, GLog};
use crate::protocol::ghost_log_io::{recvd_gains, recvd_same, sent_gains, sent_same, IoRec};
use crate::protocol::ghost_log_local::*;
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::Restate::types::{InMsg, OutMsg, Opts};
use crate::protocol::Restate::attempt::*;
use crate::protocol::Restate::system::*;
use crate::protocol::Restate::proto::{Label, Node, RestateP as P};

verus! {

pub type Log = Seq<Entry<P>>;

/// The packets the log says were taken in.
pub open spec fn rx(l: Log) -> Seq<Packet>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else { match l.last() { Entry::Recv(_, p) => rx(l.drop_last()).push(p), _ => rx(l.drop_last()) } }
}

/// The log records that `p` was sent.
pub open spec fn has_sent(l: Log, p: Packet) -> bool { exists|t: int| 0 <= t < l.len() && #[trigger] l[t] == Entry::<P>::Send(p.dst, p) }

pub open spec fn all_sent(l: Log, ps: Seq<Packet>) -> bool { forall|u: int| 0 <= u < ps.len() ==> has_sent(l, #[trigger] ps[u]) }

/// A receipt names the packet's sender.
pub open spec fn senders_named(l: Log) -> bool { forall|q: int| 0 <= q < l.len() && (#[trigger] l[q]) is Recv ==> l[q]->Recv_0 == l[q]->Recv_1.src }

pub open spec fn sdk_of(n: Node) -> Sdk { match n { Node::Sdk(d) => d, Node::Rt(_) => endpoint() } }

pub open spec fn trigger_of(me: int, x: Act) -> Entry<P> { match wants(me, x) { Some(p) => Entry::Recv(p.src, p), None => Entry::Tick } }

/// What an action takes in.
pub open spec fn gained(me: int, x: Act) -> Seq<Packet> { match wants(me, x) { Some(p) => seq![p], None => seq![] } }

pub struct Journal {
    pub log: Tracked<GLog<P>>,
    pub received: Tracked<GHist<Packet>>,
    pub sent: Tracked<GHist<Packet>>,
    pub input: Tracked<IoRec<Packet>>,
    pub output: Tracked<IoRec<Packet>>,
    /// How many messages of the attempt the host has taken.
    pub flushed: Ghost<nat>,
}

impl Journal {
    pub open spec fn me(&self) -> int { self.log@.consts().0 }
    pub open spec fn opts(&self) -> Opts { self.log@.consts().1 }
    pub open spec fn node(&self) -> Node { replay_from::<P>(Node::Sdk(endpoint()), self.log@@) }
    pub open spec fn sdk(&self) -> Sdk { sdk_of(self.node()) }

    /// The messages of the attempt that the host has not taken.
    pub open spec fn waiting(&self) -> Seq<OutMsg> { self.sdk().cur.sent.skip(self.flushed@ as int) }

    pub open spec fn inv(&self) -> bool {
        &&& self.me() >= 1 && self.node() is Sdk
        &&& self.log@.start() == Node::Sdk(endpoint()) && self.log@.perm() is None
        &&& node_cert_from::<P>(Node::Sdk(endpoint()), self.log@@, self.log@.consts())
        &&& log_inv_from::<P>(Node::Sdk(endpoint()), self.log@@, self.log@.consts()) && wf::<P>(self.log@@) && fully_closed::<P>(self.log@@)
        &&& self.received@@ == rx(self.log@@) && senders_named(self.log@@) && self.input@@ == self.received@@
        &&& all_sent(self.log@@, self.sent@@) && self.output@@ == self.sent@@
        &&& self.flushed@ <= self.sdk().cur.sent.len()
        &&& forall|i: int| 0 <= i < self.sdk().cur.sent.len() ==> has_sent(self.log@@, #[trigger] up_packets(self.me(), new_attempt(self.sdk().cur.no), self.sdk().cur.sent)[i])
    }

    /// The one action `x`, which the specification allows, was recorded, with what it took in. Nothing has left yet.
    pub open spec fn did(&self, old: Journal, x: Act) -> bool {
        &&& self.inv() && self.log@.consts() == old.log@.consts() && may(old.opts(), old.sdk(), x)
        &&& self.sdk() == then(old.opts(), old.sdk(), x)
        &&& recvd_gains(old.received@@, self.received@@, gained(old.me(), x)) && sent_same(old.sent@@, self.sent@@)
        &&& self.flushed@ == if x is Start { 0 } else { old.flushed@ }
        &&& log_grows::<P>(old.log@@, self.log@@)
    }

    pub fn new(Ghost(me): Ghost<int>, Ghost(o): Ghost<Opts>) -> (j: Self)
        requires me >= 1,
        ensures j.inv(), j.sdk() == endpoint(), j.me() == me, j.opts() == o, j.log@@.len() == 0, j.received@@.len() == 0, j.sent@@.len() == 0, j.flushed@ == 0,
    {
        let tracked log = GLog::<P>::new((me, o));
        proof {
            GLog::<P>::lemma_spec_of(seq![], (me, o));
            log.lemma_ok();
            lemma_routed_empty::<P>();
        }
        let tracked received = GHist::<Packet>::new(seq![]);
        let tracked sent = GHist::<Packet>::new(seq![]);
        let tracked input = IoRec::<Packet>::new();
        let tracked output = IoRec::<Packet>::new();
        Journal { log: Tracked(log), received: Tracked(received), sent: Tracked(sent), input: Tracked(input), output: Tracked(output), flushed: Ghost(0) }
    }

    /// An action of the endpoint that takes no message in. `None`: the call changed nothing.
    pub fn act(&mut self, Ghost(x): Ghost<Option<Act>>)
        requires old(self).inv(), x matches Some(x) ==> may(old(self).opts(), old(self).sdk(), x) && !(x is Hear),
        ensures match x { Some(x) => self.did(*old(self), x), None => *self == *old(self) },
    {
        proof {
            if let Some(x) = x {
                record(self.log.borrow_mut(), self.received.borrow_mut(), x);
                assert(old(self).received@@ + Seq::<Packet>::empty() =~= old(self).received@@);
                self.flushed@ = if x is Start { 0 } else { old(self).flushed@ };
                lemma_sent_kept(old(self).log@@, self.log@@, old(self).sent@@);
                lemma_attempt_sent(*old(self), *self, x);
            }
        }
    }

    /// The transport hands in the stream's next message.
    pub fn hear(&mut self, Ghost(m): Ghost<InMsg>)
        requires old(self).inv(),
        ensures self.did(*old(self), next_hear(old(self).sdk(), m)),
    {
        proof {
            let x = next_hear(self.sdk(), m);
            record(self.log.borrow_mut(), self.received.borrow_mut(), x);
            self.input.borrow_mut().cross(gained(old(self).me(), x));
            lemma_sent_kept(old(self).log@@, self.log@@, old(self).sent@@);
            lemma_attempt_sent(*old(self), *self, x);
        }
    }

    /// The host takes all that waits.
    pub fn flush(&mut self)
        requires old(self).inv(),
        ensures
            self.inv(), self.log@ == old(self).log@, self.sdk() == old(self).sdk(), recvd_same(old(self).received@@, self.received@@),
            sent_gains(old(self).sent@@, self.sent@@, leaving(*old(self))), self.waiting() == Seq::<OutMsg>::empty(),
    {
        proof {
            let ps = leaving(*self);
            let all = up_packets(self.me(), new_attempt(self.sdk().cur.no), self.sdk().cur.sent);
            let l = self.log@@;
            let s1 = self.sent@@ + ps;
            assert forall|u: int| 0 <= u < s1.len() implies has_sent(l, #[trigger] s1[u]) by {
                if u >= self.sent@@.len() { assert(s1[u] == all[u - self.sent@@.len() + self.flushed@]); }
            }
            self.sent.borrow_mut().extend_to(s1);
            self.output.borrow_mut().cross(ps);
            self.flushed@ = self.sdk().cur.sent.len();
            assert(self.waiting() =~= seq![]);
        }
    }
}

/// What the host takes now.
pub open spec fn leaving(j: Journal) -> Seq<Packet> {
    Seq::new(j.waiting().len(), |i: int| Packet { src: j.me(), dst: 0, no: j.sdk().cur.no, idx: (j.flushed@ + i) as nat, body: Body::Up(j.waiting()[i]) })
}

pub open spec fn next_hear(s: Sdk, m: InMsg) -> Act { Act::Hear { no: s.cur.no, idx: s.cur.received, msg: m } }

proof fn lemma_sent_kept(l0: Log, l1: Log, ps: Seq<Packet>)
    requires log_grows::<P>(l0, l1), all_sent(l0, ps),
    ensures all_sent(l1, ps),
{
    assert forall|u: int| 0 <= u < ps.len() implies has_sent(l1, #[trigger] ps[u]) by { lemma_has_sent_kept(l0, l1, ps[u]); }
}

proof fn lemma_has_sent_kept(l0: Log, l1: Log, p: Packet)
    requires log_grows::<P>(l0, l1), has_sent(l0, p),
    ensures has_sent(l1, p),
{
    let t = choose|t: int| 0 <= t < l0.len() && #[trigger] l0[t] == Entry::<P>::Send(p.dst, p);
    assert(l1.take(l0.len() as int)[t] == l0[t]);
    assert(l1[t] == l0[t]);
}

/// Everything the attempt sent is in the log, after an action as before it.
proof fn lemma_attempt_sent(a: Journal, b: Journal, x: Act)
    requires
        a.inv(), log_grows::<P>(a.log@@, b.log@@), b.me() == a.me(), b.sdk() == then(a.opts(), a.sdk(), x),
        all_sent(b.log@@, up_packets(a.me(), a.sdk().cur, emitted(a.opts(), a.sdk(), x))),
    ensures
        forall|i: int| 0 <= i < b.sdk().cur.sent.len() ==> has_sent(b.log@@, #[trigger] up_packets(b.me(), new_attempt(b.sdk().cur.no), b.sdk().cur.sent)[i]),
{
    let (s, t) = (a.sdk().cur, b.sdk().cur);
    let out = emitted(a.opts(), a.sdk(), x);
    let old = up_packets(a.me(), new_attempt(s.no), s.sent);
    let new = up_packets(a.me(), new_attempt(t.no), t.sent);
    if !(x is Start) {
        assert(t.sent == s.sent + out);
        assert forall|i: int| 0 <= i < t.sent.len() implies has_sent(b.log@@, #[trigger] new[i]) by {
            if i < s.sent.len() { assert(new[i] == old[i]); lemma_has_sent_kept(a.log@@, b.log@@, old[i]); }
            else { assert(new[i] == up_packets(a.me(), s, out)[i - s.sent.len()]); }
        }
    }
}

proof fn lemma_rx(l: Log, x: Entry<P>)
    ensures rx(l.push(x)) == match x { Entry::Recv(_, p) => rx(l).push(p), _ => rx(l) },
{
    assert(l.push(x).drop_last() =~= l);
}

/// One action, whole: its permission first, then its write, its messages, and the close.
#[verifier::spinoff_prover]
proof fn record(tracked g: &mut GLog<P>, tracked received: &mut GHist<Packet>, x: Act)
    requires
        old(g).start() == Node::Sdk(endpoint()), old(g).perm() is None, old(g).consts().0 >= 1, fully_closed::<P>(old(g)@),
        node_cert_from::<P>(Node::Sdk(endpoint()), old(g)@, old(g).consts()),
        replay_from::<P>(Node::Sdk(endpoint()), old(g)@) is Sdk, old(received)@ == rx(old(g)@), senders_named(old(g)@),
        may(old(g).consts().1, sdk_of(replay_from::<P>(Node::Sdk(endpoint()), old(g)@)), x),
    ensures
        g.start() == Node::Sdk(endpoint()), g.perm() is None, g.consts() == old(g).consts(), fully_closed::<P>(g@),
        node_cert_from::<P>(Node::Sdk(endpoint()), g@, g.consts()), log_inv_from::<P>(Node::Sdk(endpoint()), g@, g.consts()), wf::<P>(g@),
        replay_from::<P>(Node::Sdk(endpoint()), g@) == Node::Sdk(then(g.consts().1, sdk_of(replay_from::<P>(Node::Sdk(endpoint()), old(g)@)), x)),
        received@ == rx(g@), senders_named(g@), received@ == old(received)@ + gained(g.consts().0, x),
        all_sent(g@, up_packets(g.consts().0, sdk_of(replay_from::<P>(Node::Sdk(endpoint()), old(g)@)).cur, emitted(g.consts().1, sdk_of(replay_from::<P>(Node::Sdk(endpoint()), old(g)@)), x))),
        log_grows::<P>(old(g)@, g@),
{
    g.lemma_ok();
    let s0 = Node::Sdk(endpoint());
    let l = g@;
    let c = g.consts();
    let (me, o) = c;
    let s = sdk_of(replay_from::<P>(s0, l));
    let t = Node::Sdk(then(o, s, x));
    let e = trigger_of(me, x);
    let out = up_packets(me, s.cur, emitted(o, s, x));
    let label = Label::Sdk(me, x);
    let perm = Perm::<P> { label, post: t, sends: out };
    let w = seq![((), t)];
    assert(apply_all::<P>(replay_from::<P>(s0, l), w) == t) by {
        reveal_with_fuel(apply_all, 2);
        assert(w.drop_first() =~= seq![]);
    }
    lemma_seg_open_from::<P>(s0, l, e, c);
    lemma_push_opener_from::<P>(s0, l, e, c);
    lemma_routed_push_non_close::<P>(l, e);
    lemma_log_grows_push::<P>(l, e);
    lemma_rx(l, e);
    assert(P::action_holds(label, replay_from::<P>(s0, l), t, c, out));
    g.open_with(e, perm, w);
    if let Some(p) = wants(me, x) { received.push(p); }
    assert(received@ =~= old(received)@ + gained(me, x));

    let l1 = g@;
    let set = Entry::<P>::Set((), t);
    lemma_seg_set_from::<P>(s0, l1, (), t, c);
    lemma_push_plain_from::<P>(s0, l1, set, c);
    lemma_routed_push_non_close::<P>(l1, set);
    lemma_log_grows_push::<P>(l1, set);
    lemma_log_grows_trans::<P>(l, l1, l1.push(set));
    lemma_rx(l1, set);
    g.set_next((), t);
    assert(w.drop_first() =~= seq![]);
    assert(out.take(0) =~= seq![]);
    send_all(g, l, perm, 0);

    let l3 = g@;
    let close = Entry::<P>::Close(label);
    g.lemma_ok();
    g.lemma_owed();
    assert(seg_dsts_ok::<P>(l3, label));
    lemma_routed_push_close::<P>(l3, label);
    lemma_log_grows_push::<P>(l3, close);
    lemma_log_grows_trans::<P>(l, l3, l3.push(close));
    lemma_rx(l3, close);
    lemma_replay_from_push_passive::<P>(s0, l3, close);
    assert forall|u: int| 0 <= u < out.len() implies has_sent(l3.push(close), #[trigger] out[u]) by { lemma_has_sent_kept(l3, l3.push(close), out[u]); }
    g.close_done();
    g.lemma_ok();
}

/// The open action's messages from the `k`th on. All go to the runtime.
proof fn send_all(tracked g: &mut GLog<P>, l: Log, perm: Perm<P>, k: nat)
    requires
        old(g).perm() == Some(perm), old(g).owed() == Some(Seq::<((), Node)>::empty()), k <= perm.sends.len(), seg_sends::<P>(old(g)@) == perm.sends.take(k as int),
        forall|u: int| 0 <= u < perm.sends.len() ==> (#[trigger] perm.sends[u]).dst == 0,
        routed::<P>(old(g)@), last_boundary::<P>(old(g)@) == l.len(), log_grows::<P>(l, old(g)@),
        forall|t: int| l.len() <= t < old(g)@.len() && (#[trigger] old(g)@[t]) is Send ==> old(g)@[t]->Send_0 == 0,
        forall|u: int| 0 <= u < k ==> has_sent(old(g)@, #[trigger] perm.sends[u]),
    ensures
        g.perm() == Some(perm), g.owed() == old(g).owed(), g.start() == old(g).start(), g.consts() == old(g).consts(), seg_sends::<P>(g@) == perm.sends,
        routed::<P>(g@), last_boundary::<P>(g@) == l.len(), log_grows::<P>(l, g@), rx(g@) == rx(old(g)@), senders_named(old(g)@) ==> senders_named(g@),
        replay_from::<P>(g.start(), g@) == replay_from::<P>(old(g).start(), old(g)@),
        forall|t: int| l.len() <= t < g@.len() && (#[trigger] g@[t]) is Send ==> g@[t]->Send_0 == 0,
        forall|u: int| 0 <= u < perm.sends.len() ==> has_sent(g@, #[trigger] perm.sends[u]),
    decreases perm.sends.len() - k,
{
    if k < perm.sends.len() {
        g.lemma_ok();
        let l1 = g@;
        let m = perm.sends[k as int];
        let e = Entry::<P>::Send(0, m);
        lemma_seg_send_from::<P>(g.start(), l1, 0, m, g.consts());
        lemma_push_plain_from::<P>(g.start(), l1, e, g.consts());
        lemma_routed_push_non_close::<P>(l1, e);
        lemma_log_grows_push::<P>(l1, e);
        lemma_log_grows_trans::<P>(l, l1, l1.push(e));
        lemma_rx(l1, e);
        g.send(0, m);
        assert(perm.sends.take(k as int).push(m) =~= perm.sends.take(k as int + 1));
        assert forall|u: int| 0 <= u < k + 1 implies has_sent(g@, #[trigger] perm.sends[u]) by {
            if u < k { lemma_has_sent_kept(l1, g@, perm.sends[u]); } else { assert(g@[l1.len() as int] == Entry::<P>::Send(m.dst, m)); }
        }
        assert forall|t: int| l.len() <= t < g@.len() && (#[trigger] g@[t]) is Send implies g@[t]->Send_0 == 0 by { if t < l1.len() { assert(g@[t] == l1[t]); } }
        send_all(g, l, perm, k + 1);
    } else {
        assert(perm.sends.take(k as int) =~= perm.sends);
    }
}

} // verus!
