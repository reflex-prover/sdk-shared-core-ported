//! The model as a ghost-log protocol: node 0 is the runtime, node `i` the endpoint `i`. One segment of a node's log is
//! one action, opened by the packet it consumes.
use vstd::prelude::*;
use crate::protocol::ghost_log_core as gc;
use crate::protocol::ghost_log_core::{LogProtocol, group_trigger, is_mark};
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_compose::{ComposeProtocol, node_cert_from, nsegs, seg_lo, seg_hi, seg_sent, seg_trig, seg_label,
    seg_pre_from, seg_post_from, lemma_seg_facts, lemma_boundaries_adjacent};
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::ExecBridge;
use super::types::*;
use super::core::*;
use super::attempt::*;
use super::runtime::*;
use super::system::*;
use super::outcome::*;

verus! {

pub struct RestateP;

pub enum Node {
    Rt(Runtime),
    Sdk(Sdk),
}

/// The node, and what it does.
pub enum Label {
    Rt(RtAct),
    Sdk(int, Act),
}

pub struct Config {
    /// The number of endpoints.
    pub n: nat,
    pub o: Opts,
    /// The input of the invocation.
    pub input: Cmd,
}

pub open spec fn log_wants(label: Label) -> Option<Packet> { match label { Label::Rt(x) => rt_wants(x), Label::Sdk(me, x) => wants(me, x) } }

impl LogProtocol for RestateP {
    type State = Node;
    type Field = ();
    type Value = Node;
    type Label = Label;
    type Msg = Packet;
    /// The node's index, and the options of its state machines.
    type Consts = (int, Opts);
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }

    open spec fn init() -> Node { Node::Sdk(endpoint()) }
    open spec fn apply(s: Node, f: (), v: Node) -> Node { v }
    open spec fn enabled(s: Node, e: gc::Entry<RestateP>) -> bool { true }
    open spec fn action_holds(label: Label, s: Node, s_: Node, c: (int, Opts), sent: Seq<Packet>) -> bool {
        match (label, s) {
            (Label::Rt(x), Node::Rt(r)) => c.0 == 0 && rt_can(r, x) && s_ == Node::Rt(rt_then(r, x)) && sent == down_packets(r, x),
            (Label::Sdk(me, x), Node::Sdk(d)) => c.0 == me && me >= 1 && may(c.1, d, x) && s_ == Node::Sdk(then(c.1, d, x))
                && sent == up_packets(me, d.cur, emitted(c.1, d, x)),
            _ => false,
        }
    }
    open spec fn init_ok(s: Node, c: (int, Opts)) -> bool { true }
    open spec fn next(s: Node, s_: Node, c: (int, Opts)) -> bool { exists|label: Label, sent: Seq<Packet>| #[trigger] Self::action_holds(label, s, s_, c, sent) }
    proof fn lemma_init_ok(c: (int, Opts)) {}
    proof fn lemma_action_next(label: Label, s: Node, s_: Node, c: (int, Opts), sent: Seq<Packet>) {}
}

impl LocalInv for RestateP {
    open spec fn label_compatible(label: Label, trigger: Option<gc::Entry<RestateP>>) -> bool {
        match log_wants(label) { Some(p) => trigger == Some(gc::Entry::<RestateP>::Recv(p.src, p)), None => trigger == Some(gc::Entry::<RestateP>::Tick) }
    }
    open spec fn dst_ok(label: Label, trigger: Option<gc::Entry<RestateP>>, dst: int) -> bool { label is Sdk ==> dst == 0 }
}

pub open spec fn consumed_of(log: Seq<gc::Entry<RestateP>>, k: int) -> Option<Packet> {
    match seg_trig::<RestateP>(log, k) { Some(gc::Entry::Recv(_, p)) => Some(p), _ => None }
}

impl ComposeProtocol for RestateP {
    type Cfg = Config;
    type DState = Sys;

    open spec fn n(cfg: Config) -> int { cfg.n as int + 1 }
    open spec fn cfg_ok(cfg: Config) -> bool { true }
    open spec fn consts(cfg: Config, i: int) -> (int, Opts) { (i, cfg.o) }
    open spec fn init_of(cfg: Config, i: int) -> Node { if i == 0 { Node::Rt(sys_init(cfg.n, cfg.input).rt) } else { Node::Sdk(endpoint()) } }
    open spec fn node_of(ds: Sys, i: int) -> Node { if i == 0 { Node::Rt(ds.rt) } else { Node::Sdk(ds.sdks[i - 1]) } }
    open spec fn dinit(cfg: Config) -> Sys { sys_init(cfg.n, cfg.input) }
    open spec fn dstep(cfg: Config, ds: Sys, i: int, log: Seq<gc::Entry<RestateP>>, k: int) -> Sys {
        let post = seg_post_from::<RestateP>(Self::init_of(cfg, i), log, k);
        let net = ds.net.union(seg_sent::<RestateP>(log, k).to_set());
        match post { Node::Rt(r) => Sys { rt: r, net, ..ds }, Node::Sdk(d) => Sys { sdks: ds.sdks.update(i - 1, d), net, ..ds } }
    }
    open spec fn dnext(cfg: Config, ds: Sys, ds_: Sys) -> bool { sys_next(cfg.o, ds, ds_) }
    open spec fn dinv(cfg: Config, ds: Sys) -> bool { sys_inv(cfg.o, ds) && ds.sdks.len() == cfg.n }
    open spec fn admits(cfg: Config, ds: Sys, i: int, log: Seq<gc::Entry<RestateP>>, k: int) -> bool {
        consumed_of(log, k) matches Some(p) ==> ds.net.contains(p)
    }

    proof fn lemma_init(cfg: Config) { lemma_sys_init(cfg.o, cfg.n, cfg.input); }

    proof fn lemma_step(cfg: Config, ds: Sys, i: int, log: Seq<gc::Entry<RestateP>>, k: int) {
        let c = Self::consts(cfg, i);
        lemma_seg_facts::<RestateP>(Self::init_of(cfg, i), log, c, k);
        let ds_ = Self::dstep(cfg, ds, i, log, k);
        let label = seg_label::<RestateP>(log, k);
        if let Some(p) = log_wants(label) { assert(consumed_of(log, k) == Some(p)); assert(ds.net.contains(p)); }
        match label {
            Label::Rt(x) => { assert(rt_step(ds, ds_, x)); },
            Label::Sdk(me, x) => { assert(sdk_step(cfg.o, ds, ds_, i, x)); },
        }
        lemma_sys_next(cfg.o, ds, ds_);
    }
}

impl RunProtocol for RestateP {
    type Pkt = Packet;

    open spec fn consumed(cfg: Config, i: int, log: Seq<gc::Entry<RestateP>>, k: int) -> Option<Packet> { consumed_of(log, k) }
    open spec fn emits(cfg: Config, j: int, log: Seq<gc::Entry<RestateP>>, k: int, p: Packet) -> bool { seg_sent::<RestateP>(log, k).contains(p) }
    open spec fn in_net(cfg: Config, ds: Sys, p: Packet) -> bool { ds.net.contains(p) }
    open spec fn node_scope(cfg: Config, i: int, log: Seq<gc::Entry<RestateP>>) -> bool { true }

    proof fn lemma_emits_in_net(cfg: Config, ds: Sys, j: int, log: Seq<gc::Entry<RestateP>>, k: int, p: Packet) {
        assert(seg_sent::<RestateP>(log, k).to_set().contains(p));
    }
    proof fn lemma_in_net_kept(cfg: Config, ds: Sys, j: int, log: Seq<gc::Entry<RestateP>>, k: int, p: Packet) {}
    proof fn lemma_admits(cfg: Config, ds: Sys, i: int, log: Seq<gc::Entry<RestateP>>, k: int) {}
}

/// The hosts carry the packets: the codec and the transport are theirs (docs/ghost-log/restate/spec.md).
pub struct RestateWire;

impl ExecBridge<RestateP> for RestateWire {
    type Wire = Packet;

    open spec fn reads(&self, cfg: Config, i: int, e: gc::Entry<RestateP>, w: Packet) -> bool { e == gc::Entry::<RestateP>::Recv(w.src, w) }
    open spec fn recorded(&self, cfg: Config, j: int, l: Seq<gc::Entry<RestateP>>, w: Packet) -> bool {
        exists|t: int| 0 <= t < l.len() && #[trigger] l[t] == gc::Entry::<RestateP>::Send(w.dst, w)
    }
    open spec fn dst(&self, cfg: Config, w: Packet) -> int { w.dst }
    open spec fn is_rcv(&self, e: gc::Entry<RestateP>) -> bool { e is Recv }
    open spec fn rcv_pos(&self, cfg: Config, log: Seq<gc::Entry<RestateP>>, k: int) -> int { gx::trig_pos::<RestateP>(log, k) }
    open spec fn at_close(&self) -> bool { false }

    proof fn lemma_consumed_pos(&self, cfg: Config, i: int, log: Seq<gc::Entry<RestateP>>, k: int) {
        lemma_boundaries_adjacent::<RestateP>(log, k);
        gx::lemma_opener_pos::<RestateP>(log, seg_hi::<RestateP>(log, k) - 1);
    }

    proof fn lemma_bridge(&self, cfg: Config, i: int, li: Seq<gc::Entry<RestateP>>, k: int, j: int, lj: Seq<gc::Entry<RestateP>>, h: int, w: Packet) {
        lemma_boundaries_adjacent::<RestateP>(li, k);
        gx::lemma_opener_pos::<RestateP>(li, seg_hi::<RestateP>(li, k) - 1);
        assert(RestateP::consumed(cfg, i, li, k) == Some(w));
        let lh = lj.take(h);
        let t = choose|t: int| 0 <= t < lh.len() && #[trigger] lh[t] == gc::Entry::<RestateP>::Send(w.dst, w);
        assert(lj[t] == lh[t]);
        let m = gx::lemma_seg_containing::<RestateP>(lj, t);
        lemma_boundaries_adjacent::<RestateP>(lj, m);
        gx::lemma_send_between::<RestateP>(lj, seg_lo::<RestateP>(lj, m), seg_hi::<RestateP>(lj, m), t);
        assert(RestateP::emits(cfg, j, lj, m, RestateP::consumed(cfg, i, li, k)->Some_0));
        assert(0 <= m < nsegs::<RestateP>(lj) && seg_lo::<RestateP>(lj, m) <= t < seg_hi::<RestateP>(lj, m) && t < h
            && !is_mark::<RestateP>(lj[t]) && RestateP::emits(cfg, j, lj, m, RestateP::consumed(cfg, i, li, k)->Some_0));
    }
}

/// THE MODEL: every reachable state of the runtime and the endpoints has the property.
pub proof fn theorem_model(cfg: Config, b: Seq<Sys>, n: int)
    requires 0 <= n < b.len(), b[0] == sys_init(cfg.n, cfg.input), forall|k: int| 0 <= k < b.len() - 1 ==> #[trigger] sys_next(cfg.o, b[k], b[k + 1]),
    ensures sys_inv(cfg.o, b[n]), invocation_ok(cfg.o, b[n]),
    decreases n,
{
    if n > 0 {
        theorem_model(cfg, b, n - 1);
        assert(sys_next(cfg.o, b[n - 1], b[n - 1 + 1]));
        lemma_sys_next(cfg.o, b[n - 1], b[n]);
    } else { lemma_sys_init(cfg.o, cfg.n, cfg.input); }
    lemma_invocation(cfg.o, b[n]);
}

} // verus!
