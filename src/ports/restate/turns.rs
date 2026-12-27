//! The turns of an await point, as the port takes them: several notifications in one call.
use vstd::prelude::*;
use super::async_results_state::*;
use super::messages::{fut, UnresolvedFuture};
use super::resolve::*;
use super::walk::*;
use crate::protocol::Restate::types::{cancel_handle, cancel_id, Bytes, Fut, Hints, NoteId, OutMsg, Opts, Tree, Value};
use crate::protocol::Restate::core::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub proof fn lemma_looks_kept(c: Core, n: nat)
    ensures ({
        let d = looks(c, n);
        &&& d == (Core { queue: d.queue, ready: d.ready, ..c })
        &&& c.ready.dom().contains(cancel_id()) ==> d.ready.dom().contains(cancel_id())
    }),
    decreases n,
{
    if n > 0 { lemma_looks_kept(c, (n - 1) as nat); }
}

/// `n` turns and then `k` looks are `n + k` turns.
pub proof fn lemma_goes_looks(o: Opts, c: Core, f: Fut, n: nat, k: nat)
    requires keeps(o, c, f, n), forall|j: nat| j < k ==> #[trigger] turn(o, looks(goes(o, c, f, n), j), f) is Look,
    ensures goes(o, c, f, n + k) == looks(goes(o, c, f, n), k), keeps(o, c, f, n + k), goes_out(o, c, f, n + k) == goes_out(o, c, f, n),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_goes_looks(o, c, f, n, j);
        assert(turn(o, looks(goes(o, c, f, n), j), f) is Look);
        assert(goes_out(o, c, f, n + k) =~= goes_out(o, c, f, n));
        assert forall|i: nat| i < n + k implies moves(#[trigger] turn(o, goes(o, c, f, i), f)) by { if i == n + j { } }
    }
}

/// One more turn.
pub proof fn lemma_goes_one(o: Opts, c: Core, f: Fut, n: nat)
    requires keeps(o, c, f, n), moves(turn(o, goes(o, c, f, n), f)),
    ensures
        keeps(o, c, f, n + 1), goes(o, c, f, n + 1) == go(o, goes(o, c, f, n), f),
        goes_out(o, c, f, n + 1) == goes_out(o, c, f, n) + go_out(o, goes(o, c, f, n), f),
{
    assert forall|i: nat| i < n + 1 implies moves(#[trigger] turn(o, goes(o, c, f, i), f)) by { if i == n { } }
}

pub proof fn lemma_unknown_child(cs: Seq<Child>, i: int)
    requires 0 <= i <= cs.len(), forall|j: int| 0 <= j < i ==> (#[trigger] cs[j]).id is Some, i < cs.len() ==> cs[i].id is None,
    ensures unknown_child(cs) == i,
    decreases i,
{
    if i > 0 {
        assert forall|j: int| 0 <= j < i - 1 implies (#[trigger] cs.drop_first()[j]).id is Some by { assert(cs[j + 1].id is Some); }
        assert(cs[0].id is Some);
        lemma_unknown_child(cs.drop_first(), i - 1);
    }
}

pub proof fn lemma_watched(o: Opts, c: Core, f: Fut, w: Fut)
    requires w == with_cancel(o, f), c.handles.dom().contains(cancel_handle()), c.handles[cancel_handle()] == cancel_id(),
    ensures
        eval(c, w) is Pending <==> eval(c, f) is Pending && !cancelling(o, c),
        forall|h: nat| h != cancel_handle() ==> (#[trigger] leaf(w, h) <==> leaf(f, h)), leaf(f, cancel_handle()) ==> leaf(w, cancel_handle()), o.implicit ==> leaf(w, cancel_handle()),
{
    if o.implicit {
        lemma_leaf(w, cancel_handle());
        assert(children(w)[children(w).len() - 1] == Fut::One(cancel_handle()));
        let one = Fut::One(cancel_handle());
        let fs = children(w);
        lemma_evals(c, fs);
        lemma_settle_among(w, evals(c, fs));
        let rs = evals(c, fs);
        assert(eval(c, one) is Pending <==> !cancelling(o, c));
        if w == Fut::First(seq![f, one]) {
            assert(fs[0] == f && fs[1] == one);
            assert(rs[0] == eval(c, f) && rs[1] == eval(c, one));
            assert forall|h: nat| h != cancel_handle() implies (#[trigger] leaf(w, h) <==> leaf(f, h)) by {
                lemma_leaf(w, h);
                if leaf(f, h) { assert(leaf(children(w)[0], h)); }
                if leaf(w, h) { let i = choose|i: int| 0 <= i < children(w).len() && leaf(#[trigger] children(w)[i], h); if i == 1 { assert(leaf(one, h)); } }
            }
        } else {
            assert(fs[0] == one);
            assert(rs[0] == eval(c, one));
            lemma_evals(c, children(f));
            assert(eval(c, f) is Pending);
            assert forall|h: nat| h != cancel_handle() implies (#[trigger] leaf(w, h) <==> leaf(f, h)) by {
                lemma_leaf(w, h);
                lemma_leaf(f, h);
                if leaf(w, h) { let i = choose|i: int| 0 <= i < children(w).len() && leaf(#[trigger] children(w)[i], h); assert(leaf(one, h)); }
            }
        }
    }
}

pub open spec fn some_run(c: Core, w: Fut, started: bool) -> bool {
    exists|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending && c.runs.dom().contains(h) && c.runs[h] == started
}

/// The tree `t` names what the port waits for, and settles with it.
pub open spec fn tells(c: Core, w: Fut, t: Tree) -> bool {
    &&& forall|id: NoteId| #[trigger] names(t, id) <==> exists|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending && c.handles.dom().contains(h) && c.handles[h] == id
    &&& exists|g: Fut| #[trigger] trims(c, w, g) && t == wire(c.handles, g)
}

/// The closure of a run executes, or the acknowledgements to come settle `w`.
pub open spec fn at_work(c: Core, w: Fut) -> bool { (exists|h: nat| #[trigger] c.runs.dom().contains(h) && c.runs[h]) || would(c, w) is Done }

pub open spec fn due(o: Opts, c: Core, w: Fut) -> bool {
    &&& o.ver >= 7 && exists|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending
    &&& match o.hints { Hints::Always => true, Hints::WhenIdle => !at_work(c, w), Hints::Never => false }
}

pub open spec fn hints(o: Opts, c: Core, w: Fut, hint: Option<(Tree, bool)>) -> bool {
    match hint { Some((t, b)) => due(o, c, w) && tells(c, w, t) && b == at_work(c, w), None => !due(o, c, w) }
}

/// How the port's `do_progress` on `w` ends when nothing more has arrived.
pub open spec fn stops(o: Opts, c: Core, w: Fut, e: End) -> bool {
    if c.phase is Replay { e == End::Fail(570) }
    else if some_run(c, w, false) { match e { End::Run(h) => leaf(w, h) && state_of(c, h) is Pending && c.runs.dom().contains(h) && !c.runs[h], _ => false } }
    else if !c.input_closed { match e { End::Wait { input, run, hint } => input && run == some_run(c, w, true) && hints(o, c, w, hint), _ => false } }
    else if reading(c) { e == End::Fail(500) }
    else if some_run(c, w, true) { e == (End::Wait { input: false, run: true, hint: None }) }
    else { match e { End::Suspend(t) => tells(c, w, t), _ => false } }
}

pub proof fn lemma_stops_ends(o: Opts, c: Core, f: Fut, w: Fut, e: End)
    requires
        stops(o, c, w, e), !c.runs.dom().contains(cancel_handle()), turn(o, c, f) == (if c.phase is Replay { Turn::Fail(570) } else { Turn::Stuck }),
        forall|h: nat| h != cancel_handle() ==> (#[trigger] leaf(w, h) <==> leaf(target(o, c, f), h)), leaf(target(o, c, f), cancel_handle()) ==> leaf(w, cancel_handle()),
        c.handles.dom().contains(cancel_handle()), c.handles[cancel_handle()] == cancel_id(), o.implicit && !cancelling(o, c) ==> leaf(w, cancel_handle()),
        w == watch(o, c, f),
    ensures ends(o, c, f, e),
{
    if !(c.phase is Replay) {
        assert(some_run(c, w, false) == startable(o, c, f)) by {
            if some_run(c, w, false) {
                let h = choose|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending && c.runs.dom().contains(h) && c.runs[h] == false;
                assert(awaited(o, c, f, h));
            }
            if startable(o, c, f) {
                let h = choose|h: nat| #[trigger] awaited(o, c, f, h) && c.runs.dom().contains(h) && !c.runs[h];
                assert(leaf(w, h));
            }
        }
        assert(some_run(c, w, true) == running(o, c, f)) by {
            if some_run(c, w, true) {
                let h = choose|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending && c.runs.dom().contains(h) && c.runs[h] == true;
                assert(awaited(o, c, f, h));
            }
            if running(o, c, f) {
                let h = choose|h: nat| #[trigger] awaited(o, c, f, h) && c.runs.dom().contains(h) && c.runs[h];
                assert(leaf(w, h));
            }
        }
        assert forall|t: Tree| #[trigger] tells(c, w, t) implies describes(o, c, f, t) by {
            lemma_describes(o, c, f, w, t);
        }
    }
}

proof fn lemma_describes(o: Opts, c: Core, f: Fut, w: Fut, t: Tree)
    requires
        tells(c, w, t), w == watch(o, c, f), c.handles.dom().contains(cancel_handle()), c.handles[cancel_handle()] == cancel_id(),
        forall|h: nat| h != cancel_handle() ==> (#[trigger] leaf(w, h) <==> leaf(target(o, c, f), h)), leaf(target(o, c, f), cancel_handle()) ==> leaf(w, cancel_handle()),
        o.implicit && !cancelling(o, c) ==> leaf(w, cancel_handle()),
    ensures describes(o, c, f, t),
{
    assert forall|id: NoteId| #[trigger] names(t, id) <==> (exists|h: nat| #[trigger] awaited(o, c, f, h) && c.handles.dom().contains(h) && c.handles[h] == id)
            || o.implicit && !cancelling(o, c) && id == cancel_id() by {
        if names(t, id) {
            let h = choose|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending && c.handles.dom().contains(h) && c.handles[h] == id;
            if h != cancel_handle() || !(o.implicit && !cancelling(o, c)) { assert(leaf(target(o, c, f), h)); assert(awaited(o, c, f, h)); }
        }
        if exists|h: nat| #[trigger] awaited(o, c, f, h) && c.handles.dom().contains(h) && c.handles[h] == id {
            let h = choose|h: nat| #[trigger] awaited(o, c, f, h) && c.handles.dom().contains(h) && c.handles[h] == id;
            assert(leaf(w, h));
        }
        if o.implicit && !cancelling(o, c) && id == cancel_id() { assert(state_of(c, cancel_handle()) is Pending); assert(leaf(w, cancel_handle())); }
    }
}

/// What the wire form of a future names: the ids of its leaves.
pub proof fn lemma_names(m: Map<nat, NoteId>, f: Fut, id: NoteId)
    ensures names(wire(m, f), id) <==> exists|h: nat| #[trigger] leaf(f, h) && m.dom().contains(h) && m[h] == id,
    decreases f, 1nat,
{
    match f {
        Fut::One(h) => {
            lemma_noted(blank(1), m, h, id);
            assert(!names(blank(1), id));
            assert(leaf(f, h));
        },
        _ => {
            let fs = children(f);
            let kind: nat = match f { Fut::Unknown(_) => 0, Fut::First(_) => 1, Fut::All(_) => 2, Fut::Any(_) => 3, _ => 4 };
            assert(decreases_to!(f => fs));
            lemma_names_all(m, kind, fs, id);
            if names(wire(m, f), id) {
                let (i, h) = choose|i: int, h: nat| 0 <= i < fs.len() && #[trigger] leaf(fs[i], h) && m.dom().contains(h) && m[h] == id;
                lemma_leaf(f, h);
                assert(leaf(f, h));
            }
            if exists|h: nat| #[trigger] leaf(f, h) && m.dom().contains(h) && m[h] == id {
                let h = choose|h: nat| #[trigger] leaf(f, h) && m.dom().contains(h) && m[h] == id;
                lemma_leaf(f, h);
                let i = choose|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h);
                assert(leaf(fs[i], h));
            }
        },
    }
}

proof fn lemma_names_all(m: Map<nat, NoteId>, kind: nat, fs: Seq<Fut>, id: NoteId)
    ensures names(wires(m, kind, fs), id) <==> exists|i: int, h: nat| 0 <= i < fs.len() && #[trigger] leaf(fs[i], h) && m.dom().contains(h) && m[h] == id,
    decreases fs, 0nat,
{
    if fs.len() == 0 { assert(!names(blank(kind), id)); } else {
        let t = wires(m, kind, fs.drop_last());
        let n = fs.len() - 1;
        lemma_names_all(m, kind, fs.drop_last(), id);
        lemma_names(m, fs.last(), id);
        match fs.last() {
            Fut::One(h) => { lemma_noted(t, m, h, id); assert(leaf(fs[n], h)); },
            _ => { lemma_nested(t, wire(m, fs.last()), id); },
        }
        if exists|i: int, h: nat| 0 <= i < fs.drop_last().len() && #[trigger] leaf(fs.drop_last()[i], h) && m.dom().contains(h) && m[h] == id {
            let (i, h) = choose|i: int, h: nat| 0 <= i < fs.drop_last().len() && #[trigger] leaf(fs.drop_last()[i], h) && m.dom().contains(h) && m[h] == id;
            assert(leaf(fs[i], h));
        }
        if exists|h: nat| #[trigger] leaf(fs.last(), h) && m.dom().contains(h) && m[h] == id {
            let h = choose|h: nat| #[trigger] leaf(fs.last(), h) && m.dom().contains(h) && m[h] == id;
            assert(leaf(fs[n], h));
        }
        if exists|i: int, h: nat| 0 <= i < fs.len() && #[trigger] leaf(fs[i], h) && m.dom().contains(h) && m[h] == id {
            let (i, h) = choose|i: int, h: nat| 0 <= i < fs.len() && #[trigger] leaf(fs[i], h) && m.dom().contains(h) && m[h] == id;
            if i < n { assert(leaf(fs.drop_last()[i], h)); } else { assert(leaf(fs.last(), h)); }
        }
    }
}

proof fn lemma_pushed_has<A>(s: Seq<A>, x: A, y: A)
    ensures s.push(x).contains(y) <==> s.contains(y) || x == y,
{
    let t = s.push(x);
    if s.contains(y) { let k = choose|k: int| 0 <= k < s.len() && s[k] == y; assert(t[k] == y); }
    if x == y { assert(t[s.len() as int] == y); }
    if t.contains(y) { let k = choose|k: int| 0 <= k < t.len() && t[k] == y; if k < s.len() { assert(s[k] == y); } }
}

proof fn lemma_noted(t: Tree, m: Map<nat, NoteId>, h: nat, id: NoteId)
    ensures names(noted(t, m, h), id) <==> names(t, id) || m.dom().contains(h) && m[h] == id,
{
    if m.dom().contains(h) {
        match (m[h], id) {
            (NoteId::Completion(i), NoteId::Completion(j)) => { lemma_pushed_has(t.completions, i, j); },
            (NoteId::Signal(i), NoteId::Signal(j)) => { lemma_pushed_has(t.signals, i, j); },
            (NoteId::Named(i), NoteId::Named(j)) => { lemma_pushed_has(t.names, i, j); },
            _ => {},
        }
        assert(noted(t, m, h).nested == t.nested);
    }
}

proof fn lemma_nested(t: Tree, x: Tree, id: NoteId)
    ensures names(Tree { nested: t.nested.push(x), ..t }, id) <==> names(t, id) || names(x, id),
{
    let u = Tree { nested: t.nested.push(x), ..t };
    let n = t.nested.len() as int;
    if names(x, id) { assert(names(u.nested[n], id)); }
    if exists|j: int| 0 <= j < t.nested.len() && names(#[trigger] t.nested[j], id) {
        let j = choose|j: int| 0 <= j < t.nested.len() && names(#[trigger] t.nested[j], id);
        assert(names(u.nested[j], id));
    }
    if exists|j: int| 0 <= j < u.nested.len() && names(#[trigger] u.nested[j], id) {
        let j = choose|j: int| 0 <= j < u.nested.len() && names(#[trigger] u.nested[j], id);
        if j < n { assert(names(t.nested[j], id)); }
    }
}

/// The wire form of what is left of `w` tells all of it.
pub proof fn lemma_tells(c: Core, w: Fut, g: Fut)
    requires trims(c, w, g),
    ensures tells(c, w, wire(c.handles, g)),
{
    let t = wire(c.handles, g);
    assert forall|id: NoteId| #[trigger] names(t, id) <==> exists|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending && c.handles.dom().contains(h) && c.handles[h] == id by {
        lemma_names(c.handles, g, id);
        if names(t, id) { let h = choose|h: nat| #[trigger] leaf(g, h) && c.handles.dom().contains(h) && c.handles[h] == id; assert(leaf(w, h)); }
        if exists|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending && c.handles.dom().contains(h) && c.handles[h] == id {
            let h = choose|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending && c.handles.dom().contains(h) && c.handles[h] == id;
            assert(leaf(g, h));
        }
    }
}

/// Handles are `u32`.
pub proof fn lemma_leaf_small(u: UnresolvedFuture, h: nat)
    requires leaf(fut(u), h),
    ensures h <= u32::MAX,
    decreases u,
{
    if !(u is Single) {
        lemma_kids(u);
        lemma_leaf(fut(u), h);
        let i = choose|i: int| 0 <= i < children(fut(u)).len() && leaf(#[trigger] children(fut(u))[i], h);
        assert(children(fut(u))[i] == fut(kids(u)[i]));
        assert(decreases_to!(u => kids(u)[i]));
        lemma_leaf_small(kids(u)[i], h);
    }
}

} // verus!
