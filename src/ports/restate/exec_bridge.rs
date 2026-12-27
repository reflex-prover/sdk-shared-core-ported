//! The claim: the ported state machine at any number of endpoints, each called in any way and given up at any time.
//! - `theorem_exec_attempt`: whatever the runtime sends, every attempt of every endpoint has the property as far as one attempt
//!   can have it.
//! - `theorem_exec_restate`: with a runtime that does what the protocol documents, the attempts of an invocation have it together.
use vstd::prelude::*;
use super::endpoint::*;
use super::vm_log::*;
use crate::protocol::ghost_log_core::{self as gc, is_boundary, lemma_boundaries_basic, lemma_replay_over_marks_from, log_grows, replay_from, theorem_log_refines, trace_of, boundaries, fully_closed};
use crate::protocol::ghost_log_core::LogProtocol;
use crate::protocol::ghost_log_compose::{ComposeProtocol, behavior_of, causal, certs_ok, count, ds_at, ds_props, sched_ok, lemma_ds_at_props, node_cert_from, nsegs, seg_lo};
use crate::protocol::ghost_log_crash::*;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::{ExecBridge, NodeRun};
use crate::protocol::Restate::types::*;
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;
use crate::protocol::Restate::props::*;
use crate::protocol::Restate::inv::*;
use crate::protocol::Restate::step::*;
use crate::protocol::Restate::pair::*;
use crate::protocol::Restate::blame::*;
use crate::protocol::Restate::hear::lemma_proposals_step;
use crate::protocol::Restate::system::*;
use crate::protocol::Restate::outcome::*;
use crate::protocol::Restate::proto::*;

verus! {

pub type Run = NodeRun<RestateP, Packet>;

/// The states of an endpoint at the boundaries of the host's calls, and the times of the calls.
pub struct Calls {
    pub states: Seq<Endpoint>,
    pub ts: Seq<int>,
    pub te: Seq<int>,
}

pub open spec fn run_of(x: Calls) -> Run {
    NodeRun {
        logs: Seq::new(x.states.len(), |c: int| x.states[c].journal.log@@),
        sent: Seq::new(x.states.len(), |c: int| x.states[c].journal.sent@@),
        recvd: Seq::new(x.states.len(), |c: int| x.states[c].journal.received@@),
        ts: x.ts, te: x.te,
    }
}

/// Endpoint `i` begins with nothing, and each step is a call: `later` is what every one of them ensures, `start` after a crash
/// among them.
pub open spec fn calls_ok(cfg: Config, i: int, x: Calls) -> bool {
    &&& x.states.len() == x.ts.len() + 1 && x.te.len() == x.ts.len()
    &&& x.states[0].inv() && x.states[0].journal.log@.consts() == (i, cfg.o)
    &&& x.states[0].journal.log@@.len() == 0 && x.states[0].journal.sent@@.len() == 0 && x.states[0].journal.received@@.len() == 0
    &&& forall|c: int| 0 <= c < x.ts.len() ==> (#[trigger] x.states[c + 1]).later(x.states[c])
    &&& gx::timing_ok(run_of(x))
}

pub open spec fn last(x: Calls) -> Endpoint { x.states[x.ts.len() as int] }

proof fn lemma_calls(cfg: Config, i: int, x: Calls, c: int)
    requires calls_ok(cfg, i, x), 0 <= c < x.states.len(),
    ensures x.states[c].inv(), x.states[c].journal.log@.consts() == (i, cfg.o),
    decreases c,
{
    if c > 0 { lemma_calls(cfg, i, x, c - 1); assert(x.states[c - 1 + 1].later(x.states[c - 1])); }
}

// ---------------------------------------------------------------
// One attempt, any runtime
// ---------------------------------------------------------------

pub open spec fn all_ok(o: Opts, s: Sdk) -> bool { forall|k: int| 0 <= k < sdk_count(s) ==> attempt_ok(o, #[trigger] attempt(s, k)) }

pub open spec fn sdk_count(s: Sdk) -> int { s.past.len() as int + 1 }

proof fn lemma_acts_ok(me: int, o: Opts, tr: Seq<Node>, n: int)
    requires gc::is_behavior::<RestateP>(tr, (me, o)), tr[0] == Node::Sdk(endpoint()), 0 <= n < tr.len(),
    ensures tr[n] is Sdk, all_ok(o, sdk_of(tr[n])),
    decreases n,
{
    if n > 0 {
        lemma_acts_ok(me, o, tr, n - 1);
        assert(RestateP::next(tr[n - 1], tr[n - 1 + 1], (me, o)));
        let (label, sent) = choose|label: Label, sent: Seq<Packet>| #[trigger] RestateP::action_holds(label, tr[n - 1], tr[n], (me, o), sent);
        let x = match label { Label::Sdk(_, x) => x, Label::Rt(_) => arbitrary() };
        let s = sdk_of(tr[n - 1]);
        let t = sdk_of(tr[n]);
        assert(label is Sdk);
        assert(t == then(o, s, x));
        let a = s.cur;
        assert(attempt(s, s.past.len() as int) == a);
        assert forall|k: int| 0 <= k < sdk_count(t) implies attempt_ok(o, #[trigger] attempt(t, k)) by {
            match x {
                Act::Start { no } => {
                    if k <= s.past.len() { assert(attempt(t, k) == attempt(s, k)); } else { lemma_new(o, no); lemma_blame_new(o, no); }
                },
                _ => {
                    if k < s.past.len() { assert(attempt(t, k) == attempt(s, k)); } else {
                        lemma_step(o, a, event_of(x));
                        lemma_blame_step(o, a, event_of(x));
                        lemma_proposals_step(o, a, event_of(x));
                    }
                },
            }
        }
    } else {
        lemma_new(o, 0);
        lemma_blame_new(o, 0);
    }
}

/// The log of an endpoint is a behavior of the model, so every attempt that it ran keeps the invariant.
#[verifier::spinoff_prover]
pub proof fn lemma_attempts(e: Endpoint)
    requires e.inv(),
    ensures all_ok(e.journal.opts(), e.journal.sdk()),
{
    hide(attempt_ok);
    let (i, o) = e.journal.log@.consts();
    let l = e.journal.log@@;
    assert(RestateP::init() == Node::Sdk(endpoint()));
    theorem_log_refines::<RestateP>(l, (i, o));
    lemma_boundaries_basic::<RestateP>(l);
    let tr = trace_of::<RestateP>(l);
    let n = tr.len() - 1;
    assert(l.take(l.len() as int) =~= l);
    assert(l.take(0) =~= seq![]);
    lemma_closed_replay(RestateP::init(), l);
    assert(tr[n] == e.journal.node());
    lemma_acts_ok(i, o, tr, n);
}

/// ONE ATTEMPT. The runtime is arbitrary: `received` is any sequence of messages.
#[verifier::spinoff_prover]
pub proof fn theorem_exec_attempt(cfg: Config, i: int, x: Calls, c: int, k: int)
    requires calls_ok(cfg, i, x), 0 <= c < x.states.len(), 0 <= k < sdk_count(x.states[c].journal.sdk()),
    ensures good(cfg.o, attempt(x.states[c].journal.sdk(), k)),
{
    hide(good);
    hide(Endpoint::later);
    assert(good(cfg.o, attempt(x.states[c].journal.sdk(), k))) by {
        lemma_calls(cfg, i, x, c);
        let e = x.states[c];
        lemma_attempts(e);
        assert(attempt_ok(cfg.o, attempt(e.journal.sdk(), k)));
        lemma_good(cfg.o, attempt(e.journal.sdk(), k));
    }
}

// ---------------------------------------------------------------
// The invocation
// ---------------------------------------------------------------

/// The runtime's run: what it hands out is in its log, what the log takes was handed in, and the log is a behavior of the
/// runtime that the protocol documents (`runtime.rs`).
pub open spec fn runtime_ok(cfg: Config, r: Run) -> bool {
    &&& gx::node_ok::<RestateP, RestateWire>(RestateWire, cfg, 0, r) && gx::timing_ok(r)
    &&& node_cert_from::<RestateP>(RestateP::init_of(cfg, 0), gx::final_log(r), (0, cfg.o))
}

pub open spec fn whole(r: Run) -> CrashRun<RestateP, Packet> {
    CrashRun { r, keep: Seq::new(r.ts.len(), |c: int| all_pos(r.logs[c].len() as int)) }
}

/// Node 0 is the runtime.
pub open spec fn nodes(rt: Run, xs: Seq<Calls>) -> Seq<CrashRun<RestateP, Packet>> {
    Seq::new(xs.len() + 1, |i: int| if i == 0 { whole(rt) } else { whole(run_of(xs[i - 1])) })
}

pub open spec fn runs(rt: Run, xs: Seq<Calls>) -> Seq<Run> { Seq::new(xs.len() + 1, |i: int| if i == 0 { rt } else { run_of(xs[i - 1]) }) }

proof fn lemma_log_kept(r: Run, c: int, d: int)
    requires gx::shape_ok(r), forall|c: int| 0 <= c < gx::ncalls(r) ==> #[trigger] gx::call_ok(r, c), 0 <= c <= d <= gx::ncalls(r),
    ensures log_grows::<RestateP>(r.logs[c], r.logs[d]),
    decreases d - c,
{
    if c < d {
        lemma_log_kept(r, c, d - 1);
        assert(gx::call_ok(r, d - 1));
        gc::lemma_log_grows_trans::<RestateP>(r.logs[c], r.logs[d - 1], r.logs[d]);
    } else { gc::lemma_log_grows_refl::<RestateP>(r.logs[c]); }
}

/// An entry of the log after call `c` was there after it.
proof fn lemma_birth(cfg: Config, i: int, r: Run, c: int, d: int, p: int)
    requires cnode_ok::<RestateP, RestateWire>(RestateWire, cfg, i, whole(r)), 0 <= c <= d <= gx::ncalls(r), 0 <= p < r.logs[c].len(),
        forall|c: int| 0 <= c < gx::ncalls(r) ==> #[trigger] gx::call_ok(r, c),
    ensures born(whole(r), d, p) < c, p < r.logs[d].len(),
    decreases d,
{
    if c < d {
        lemma_birth(cfg, i, r, c, d - 1, p);
        assert(gx::call_ok(r, d - 1));
        lemma_born_step(whole(r), d - 1, p);
    } else { lemma_born_bounds(whole(r), c, p); }
}

/// A node that keeps its log is a node of a run with restarts, and what it hands out is in the log by then.
proof fn lemma_whole(cfg: Config, i: int, r: Run)
    requires gx::node_ok::<RestateP, RestateWire>(RestateWire, cfg, i, r),
    ensures
        cnode_ok::<RestateP, RestateWire>(RestateWire, cfg, i, whole(r)),
        forall|c: int, u: int| #[trigger] gx::handed_out(r, c, u) ==> exposed::<RestateP, RestateWire>(RestateWire, cfg, i, whole(r), c, r.sent[c + 1][u]),
{
    let x = whole(r);
    let n = gx::ncalls(r);
    assert forall|c: int| 0 <= c < n implies kept_ok::<RestateP>(r.logs[c], r.logs[c + 1], #[trigger] x.keep[c]) by {
        assert(gx::call_ok(r, c));
        let (a, b) = (r.logs[c], r.logs[c + 1]);
        assert(a =~= b.take(a.len() as int));
        lemma_kept_all::<RestateP>(a, b);
    }
    assert forall|c: int| 0 <= c < n implies gx::grows(#[trigger] r.sent[c], r.sent[c + 1]) by { assert(gx::call_ok(r, c)); }
    assert forall|c: int| 0 <= c < n implies gx::grows(#[trigger] r.recvd[c], r.recvd[c + 1]) by { assert(gx::call_ok(r, c)); }
    assert forall|c: int| 0 <= c <= n implies gx::recvs_read::<RestateP, RestateWire>(RestateWire, cfg, i, #[trigger] r.logs[c], r.recvd[c]) by {
        assert(gx::bound_ok::<RestateP, RestateWire>(RestateWire, cfg, i, r, c));
    }
    assert forall|c: int, u: int| #[trigger] gx::handed_out(r, c, u) implies exposed::<RestateP, RestateWire>(RestateWire, cfg, i, x, c, r.sent[c + 1][u]) by {
        assert(gx::bound_ok::<RestateP, RestateWire>(RestateWire, cfg, i, r, c + 1));
        let l = gx::final_log(r);
        let h = r.logs[c + 1].len() as int;
        lemma_log_kept(r, c + 1, n);
        assert(l.take(h) =~= r.logs[c + 1]);
        assert(RestateWire.recorded(cfg, i, l.take(h), r.sent[c + 1][u]));
        if h > 0 { lemma_birth(cfg, i, r, c + 1, n, h - 1); }
    }
}

/// An endpoint's calls are a node's run.
proof fn lemma_endpoint_node(cfg: Config, i: int, x: Calls)
    requires calls_ok(cfg, i, x), i >= 1,
    ensures
        gx::node_ok::<RestateP, RestateWire>(RestateWire, cfg, i, run_of(x)), node_cert_from::<RestateP>(RestateP::init_of(cfg, i), gx::final_log(run_of(x)), (i, cfg.o)),
{
    let r = run_of(x);
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies #[trigger] gx::call_ok(r, c) by {
        let (a, b) = (x.states[c], x.states[c + 1]);
        assert(b.later(a));
        assert(a.journal.sent@@ =~= b.journal.sent@@.take(a.journal.sent@@.len() as int));
        assert(a.journal.received@@ =~= b.journal.received@@.take(a.journal.received@@.len() as int));
    }
    assert forall|c: int| 0 <= c <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<RestateP, RestateWire>(RestateWire, cfg, i, r, c) by {
        lemma_calls(cfg, i, x, c);
        let j = x.states[c].journal;
        assert forall|u: int| 0 <= u < r.sent[c].len() implies RestateWire.recorded(cfg, i, r.logs[c], #[trigger] r.sent[c][u]) by { assert(has_sent(j.log@@, j.sent@@[u])); }
        lemma_rx_reads(j.log@@);
    }
    lemma_calls(cfg, i, x, gx::ncalls(r));
}

/// What a receipt in the log reads is among the packets taken in.
proof fn lemma_rx_reads(l: Log)
    ensures forall|q: int| 0 <= q < l.len() && (#[trigger] l[q]) is Recv ==> exists|t: int| 0 <= t < rx(l).len() && #[trigger] rx(l)[t] == l[q]->Recv_1,
    decreases l.len(),
{
    if l.len() > 0 {
        let m = l.drop_last();
        lemma_rx_reads(m);
        assert forall|q: int| 0 <= q < l.len() && (#[trigger] l[q]) is Recv implies exists|t: int| 0 <= t < rx(l).len() && #[trigger] rx(l)[t] == l[q]->Recv_1 by {
            if q < m.len() {
                assert(m[q] == l[q]);
                let t = choose|t: int| 0 <= t < rx(m).len() && #[trigger] rx(m)[t] == m[q]->Recv_1;
                assert(rx(l)[t] == rx(m)[t]);
            } else { assert(rx(l)[rx(m).len() as int] == l[q]->Recv_1); }
        }
    }
}

/// Every step of the model, from its beginning.
pub open spec fn reached(cfg: Config, b: Seq<Sys>) -> bool {
    &&& b.len() > 0 && b[0] == sys_init(cfg.n, cfg.input)
    &&& forall|k: int| 0 <= k < b.len() - 1 ==> #[trigger] sys_next(cfg.o, b[k], b[k + 1])
}

/// `sched` puts the segments of the logs in one order, which is a behavior of the model.
pub open spec fn composed(cfg: Config, logs: Seq<Log>, sched: Seq<int>) -> bool {
    &&& sched_ok::<RestateP>(cfg, logs, sched) && causal::<RestateP>(cfg, logs, sched) && reached(cfg, behavior_of::<RestateP>(cfg, logs, sched))
    &&& behavior_of::<RestateP>(cfg, logs, sched).len() == sched.len() + 1
    &&& forall|i: int| 0 <= i <= cfg.n ==> #[trigger] count(sched, i, sched.len() as int) == nsegs::<RestateP>(logs[i])
}

/// THE CLAIM. `xs` are the runs of the endpoints, `rt` is the run of the runtime. The transport hands an endpoint, or the
/// runtime, only what the other side has handed out before, to it (`net_ok`). Then there is a behavior of the model that ends in
/// the state that the endpoints and the runtime are in, and that state has the property.
#[verifier::spinoff_prover]
pub proof fn theorem_exec_restate(cfg: Config, rt: Run, xs: Seq<Calls>) -> (b: Seq<Sys>)
    requires
        xs.len() == cfg.n, runtime_ok(cfg, rt),
        forall|i: int| 1 <= i <= xs.len() ==> calls_ok(cfg, i, #[trigger] xs[i - 1]),
        gx::net_ok::<RestateP, RestateWire>(RestateWire, cfg, runs(rt, xs)),
    ensures
        reached(cfg, b), b.last().sdks.len() == xs.len(),
        forall|i: int| 1 <= i <= xs.len() ==> #[trigger] b.last().sdks[i - 1] == last(xs[i - 1]).journal.sdk(),
        Node::Rt(b.last().rt) == replay_from::<RestateP>(RestateP::init_of(cfg, 0), gx::final_log(rt)),
        invocation_ok(cfg.o, b.last()),
{
    hide(invocation_ok);
    hide(sys_next);
    hide(certs_ok);
    hide(cexec_ok);
    hide(sched_ok);
    hide(causal);
    hide(runtime_ok);
    hide(gx::net_ok);
    hide(count);
    hide(nsegs);
    hide(calls_ok);
    let ns = nodes(rt, xs);
    let logs = cfinals(ns);
    lemma_nodes(cfg, rt, xs);
    assert(exists|s: Seq<int>| composed(cfg, logs, s)) by {
        let s = theorem_crash_run::<RestateP, RestateWire>(RestateWire, cfg, ns);
        assert(composed(cfg, logs, s));
    }
    let sched = choose|s: Seq<int>| composed(cfg, logs, s);
    let b = behavior_of::<RestateP>(cfg, logs, sched);
    let n = sched.len() as int;
    assert(b.last().sdks.len() == xs.len()) by { lemma_ds_at_props::<RestateP>(cfg, logs, sched, n); }
    assert(Node::Rt(b.last().rt) == replay_from::<RestateP>(RestateP::init_of(cfg, 0), gx::final_log(rt))) by {
        lemma_end(cfg, logs, sched, 0);
        assert(RestateP::node_of(b[n], 0) == replay_from::<RestateP>(RestateP::init_of(cfg, 0), logs[0]));
    }
    assert forall|i: int| 1 <= i <= xs.len() implies #[trigger] b.last().sdks[i - 1] == last(xs[i - 1]).journal.sdk() by {
        lemma_end(cfg, logs, sched, i);
        assert(RestateP::node_of(b[n], i) == replay_from::<RestateP>(RestateP::init_of(cfg, i), logs[i]));
        assert(ns[i] == whole(run_of(xs[i - 1])));
        lemma_last(cfg, i, xs[i - 1]);
    }
    assert(invocation_ok(cfg.o, b.last())) by { theorem_model(cfg, b, n); }
    b
}

/// The log of an endpoint ends in the state the endpoint is in.
proof fn lemma_last(cfg: Config, i: int, x: Calls)
    requires calls_ok(cfg, i, x), i >= 1,
    ensures replay_from::<RestateP>(RestateP::init_of(cfg, i), gx::final_log(whole(run_of(x)).r)) == Node::Sdk(last(x).journal.sdk()),
{
    lemma_calls(cfg, i, x, x.ts.len() as int);
    assert(gx::final_log(whole(run_of(x)).r) == last(x).journal.log@@);
}

/// The behavior ends where each log ends.
proof fn lemma_end(cfg: Config, logs: Seq<Log>, sched: Seq<int>, i: int)
    requires
        certs_ok::<RestateP>(cfg, logs), sched_ok::<RestateP>(cfg, logs, sched), causal::<RestateP>(cfg, logs, sched), 0 <= i <= cfg.n,
        count(sched, i, sched.len() as int) == nsegs::<RestateP>(logs[i]),
    ensures RestateP::node_of(behavior_of::<RestateP>(cfg, logs, sched)[sched.len() as int], i) == replay_from::<RestateP>(RestateP::init_of(cfg, i), logs[i]),
{
    hide(sys_inv);
    hide(node_cert_from);
    let l = logs[i];
    let n = sched.len() as int;
    lemma_ds_at_props::<RestateP>(cfg, logs, sched, n);
    let ds = behavior_of::<RestateP>(cfg, logs, sched)[n];
    assert(ds == ds_at::<RestateP>(cfg, logs, sched, n));
    assert(ds_props::<RestateP>(cfg, logs, sched, n, ds));
    assert(RestateP::node_of(ds, i) == replay_from::<RestateP>(RestateP::init_of(cfg, i), l.take(seg_lo::<RestateP>(l, nsegs::<RestateP>(l)))));
    assert(fully_closed::<RestateP>(l)) by { reveal(node_cert_from); assert(node_cert_from::<RestateP>(RestateP::init_of(cfg, i), l, RestateP::consts(cfg, i))); }
    lemma_closed_replay(RestateP::init_of(cfg, i), l);
}

/// At the last boundary of a closed log the state is the log's: only marks may follow.
proof fn lemma_closed_replay(s0: Node, l: Log)
    requires fully_closed::<RestateP>(l),
    ensures
        replay_from::<RestateP>(s0, l.take(boundaries::<RestateP>(l)[boundaries::<RestateP>(l).len() - 1])) == replay_from::<RestateP>(s0, l),
        seg_lo::<RestateP>(l, nsegs::<RestateP>(l)) == boundaries::<RestateP>(l)[boundaries::<RestateP>(l).len() - 1],
{
    lemma_boundaries_basic::<RestateP>(l);
    let q = boundaries::<RestateP>(l).last();
    lemma_replay_over_marks_from::<RestateP>(s0, l, q, l.len() as int);
    assert(l.take(l.len() as int) =~= l);
}

/// The endpoints and the runtime meet what the run model asks.
proof fn lemma_nodes(cfg: Config, rt: Run, xs: Seq<Calls>)
    requires
        xs.len() == cfg.n, runtime_ok(cfg, rt),
        forall|i: int| 1 <= i <= xs.len() ==> calls_ok(cfg, i, #[trigger] xs[i - 1]),
        gx::net_ok::<RestateP, RestateWire>(RestateWire, cfg, runs(rt, xs)),
    ensures certs_ok::<RestateP>(cfg, cfinals(nodes(rt, xs))), cexec_ok::<RestateP, RestateWire>(RestateWire, cfg, nodes(rt, xs)),
{
    let ns = nodes(rt, xs);
    let rs = runs(rt, xs);
    let logs = cfinals(ns);
    let w = RestateWire;
    assert forall|i: int| 0 <= i < rs.len() implies gx::node_ok::<RestateP, RestateWire>(w, cfg, i, #[trigger] rs[i])
        && node_cert_from::<RestateP>(RestateP::init_of(cfg, i), gx::final_log(rs[i]), (i, cfg.o)) && gx::timing_ok(rs[i]) by {
        if i > 0 { assert(calls_ok(cfg, i, xs[i - 1])); lemma_endpoint_node(cfg, i, xs[i - 1]); }
    }
    assert forall|i: int| 0 <= i < ns.len() implies cnode_ok::<RestateP, RestateWire>(w, cfg, i, #[trigger] ns[i]) by {
        assert(ns[i] == whole(rs[i]));
        lemma_whole(cfg, i, rs[i]);
    }
    assert forall|i: int| 0 <= i < ns.len() implies gx::timing_ok((#[trigger] ns[i]).r) by { assert(ns[i].r == rs[i]); }
    assert forall|i: int, c: int, t: int| 0 <= i < ns.len() && #[trigger] gx::handed_in(ns[i].r, c, t) implies
        w.dst(cfg, ns[i].r.recvd[c + 1][t]) == i
        && exists|j: int, c2: int, u: int| 0 <= j < ns.len() && #[trigger] gx::handed_out(ns[j].r, c2, u)
            && ns[j].r.sent[c2 + 1][u] == ns[i].r.recvd[c + 1][t] && ns[j].r.te[c2] < ns[i].r.ts[c]
            && exposed::<RestateP, RestateWire>(w, cfg, j, ns[j], c2, ns[i].r.recvd[c + 1][t]) by { lemma_net(cfg, rt, xs, i, c, t); }
    assert forall|i: int| 0 <= i < RestateP::n(cfg) implies node_cert_from::<RestateP>(RestateP::init_of(cfg, i), #[trigger] logs[i], RestateP::consts(cfg, i)) by {
        assert(logs[i] == gx::final_log(rs[i]));
    }
}

/// A packet handed in was handed out before, and is in the log of the node that did.
proof fn lemma_net(cfg: Config, rt: Run, xs: Seq<Calls>, i: int, c: int, t: int)
    requires
        forall|j: int| 0 <= j < runs(rt, xs).len() ==> gx::node_ok::<RestateP, RestateWire>(RestateWire, cfg, j, #[trigger] runs(rt, xs)[j]),
        gx::net_ok::<RestateP, RestateWire>(RestateWire, cfg, runs(rt, xs)), 0 <= i < runs(rt, xs).len(), gx::handed_in(nodes(rt, xs)[i].r, c, t),
    ensures ({
        let ns = nodes(rt, xs);
        &&& RestateWire.dst(cfg, ns[i].r.recvd[c + 1][t]) == i
        &&& exists|j: int, c2: int, u: int| 0 <= j < ns.len() && #[trigger] gx::handed_out(ns[j].r, c2, u)
            && ns[j].r.sent[c2 + 1][u] == ns[i].r.recvd[c + 1][t] && ns[j].r.te[c2] < ns[i].r.ts[c]
            && exposed::<RestateP, RestateWire>(RestateWire, cfg, j, ns[j], c2, ns[i].r.recvd[c + 1][t])
    }),
{
    let ns = nodes(rt, xs);
    let rs = runs(rt, xs);
    assert(ns[i].r == rs[i]);
    assert(gx::handed_in(rs[i], c, t));
    let (j, c2, u) = choose|j: int, c2: int, u: int| 0 <= j < rs.len() && #[trigger] gx::handed_out(rs[j], c2, u)
        && rs[j].sent[c2 + 1][u] == rs[i].recvd[c + 1][t] && rs[j].te[c2] < rs[i].ts[c];
    assert(ns[j] == whole(rs[j]));
    assert(gx::node_ok::<RestateP, RestateWire>(RestateWire, cfg, j, rs[j]));
    lemma_whole(cfg, j, rs[j]);
    assert(gx::handed_out(ns[j].r, c2, u));
}

} // verus!
