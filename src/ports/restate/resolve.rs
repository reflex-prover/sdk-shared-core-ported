//! What the await point's walk over a future proves: a future cut down to its pending part stands for the whole one, now
//! and after more notifications.
use vstd::prelude::*;
use crate::protocol::Restate::types::{Fut, NoteId, Value};
use crate::protocol::Restate::core::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// Every queue of deliveries holds one.
pub open spec fn full(ready: Map<NoteId, Seq<Value>>) -> bool {
    forall|id: NoteId| #[trigger] ready.dom().contains(id) ==> ready[id].len() > 0
}

pub proof fn lemma_pushed_full(ready: Map<NoteId, Seq<Value>>, id: NoteId, v: Value)
    requires full(ready),
    ensures full(pushed(ready, id, v)), pushed(ready, id, v).dom() == ready.dom().insert(id),
        forall|j: NoteId| #[trigger] ready.dom().contains(j) ==> pushed(ready, id, v)[j][0] == ready[j][0],
{
    assert(pushed(ready, id, v).dom() =~= ready.dom().insert(id));
}

pub proof fn lemma_look_later(c: Core)
    requires full(c.ready), c.queue.len() > 0,
    ensures later(c, look(c)), full(look(c).ready), look(c).handles == c.handles,
{
    lemma_pushed_full(c.ready, c.queue[0].id, c.queue[0].value);
}

/// `f` with other children.
pub open spec fn with(f: Fut, fs: Seq<Fut>) -> Fut {
    match f { Fut::One(_) => f, Fut::First(_) => Fut::First(fs), Fut::All(_) => Fut::All(fs), Fut::Any(_) => Fut::Any(fs), Fut::Every(_) => Fut::Every(fs), Fut::Unknown(_) => Fut::Unknown(fs) }
}

pub proof fn lemma_done_stays(c: Core, d: Core, f: Fut)
    requires later(c, d), eval(c, f) is Done,
    ensures eval(d, f) == eval(c, f),
    decreases f,
{
    if !(f is One) {
        let fs = children(f);
        lemma_evals(c, fs);
        lemma_evals(d, fs);
        assert forall|i: int| 0 <= i < fs.len() implies #[trigger] evals(d, fs)[i] == evals(c, fs)[i] by {
            assert(evals(c, fs)[i] is Done);
            lemma_child(f, i);
            lemma_done_stays(c, d, fs[i]);
        }
        assert(evals(d, fs) =~= evals(c, fs));
    }
}

pub proof fn lemma_child(f: Fut, i: int)
    requires 0 <= i < children(f).len(), !(f is One),
    ensures decreases_to!(f => children(f)[i]),
{}

pub open spec fn evals_as(c: Core, f: Fut, g: Fut) -> bool { forall|d: Core| #[trigger] later(c, d) ==> eval(d, g) == eval(d, f) }

pub open spec fn waits_as(c: Core, f: Fut, g: Fut) -> bool { forall|h: nat| state_of(c, h) is Pending ==> (#[trigger] leaf(g, h) <==> leaf(f, h)) }

pub open spec fn woulds_as(c: Core, f: Fut, g: Fut) -> bool { forall|d: Core| #[trigger] later(c, d) ==> would(d, g) == would(d, f) }

/// `g` stands for `f` from `c` on.
pub open spec fn stands(c: Core, f: Fut, g: Fut) -> bool { evals_as(c, f, g) && waits_as(c, f, g) && woulds_as(c, f, g) }

/// No part of `g` has settled.
pub open spec fn unsettled(c: Core, g: Fut) -> bool { forall|h: nat| #[trigger] leaf(g, h) ==> state_of(c, h) is Pending }

pub proof fn lemma_woulds(c: Core, fs: Seq<Fut>)
    ensures woulds(c, fs).len() == fs.len(), forall|i: int| 0 <= i < fs.len() ==> #[trigger] woulds(c, fs)[i] == would(c, fs[i]),
    decreases fs.len(),
{
    if fs.len() > 0 { lemma_woulds(c, fs.drop_last()); }
}

/// What has settled does not wait for acknowledgements.
pub proof fn lemma_done_would(c: Core, f: Fut)
    requires eval(c, f) is Done,
    ensures would(c, f) == eval(c, f),
    decreases f,
{
    if !(f is One) {
        let fs = children(f);
        lemma_evals(c, fs);
        lemma_woulds(c, fs);
        assert forall|i: int| 0 <= i < fs.len() implies #[trigger] woulds(c, fs)[i] == evals(c, fs)[i] by {
            assert(evals(c, fs)[i] is Done);
            lemma_child(f, i);
            lemma_done_would(c, fs[i]);
        }
        assert(woulds(c, fs) =~= evals(c, fs));
    }
}

/// Child `j` of the cut-down future stands for the child `p[j]` of `f`, and every other child of `f` is spent.
pub open spec fn covers(c: Core, f: Fut, gs: Seq<Fut>, p: Seq<int>) -> bool {
    let fs = children(f);
    &&& p.len() == gs.len()
    &&& forall|j: int| #![trigger p[j]] #![trigger gs[j]] 0 <= j < gs.len() ==> 0 <= p[j] < fs.len() && stands(c, fs[p[j]], gs[j])
    &&& forall|a: int| 0 <= a < fs.len() ==> #[trigger] spent(f, eval(c, fs[a])) || p.contains(a)
}

pub proof fn lemma_done_leaves(c: Core, f: Fut, h: nat)
    requires eval(c, f) is Done, leaf(f, h),
    ensures state_of(c, h) is Done,
    decreases f,
{
    if !(f is One) {
        let fs = children(f);
        lemma_evals(c, fs);
        let i = choose|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h);
        assert(evals(c, fs)[i] is Done);
        lemma_child(f, i);
        lemma_done_leaves(c, fs[i], h);
    }
}

pub proof fn lemma_leaf(f: Fut, h: nat)
    requires !(f is One),
    ensures leaf(f, h) <==> exists|i: int| 0 <= i < children(f).len() && leaf(#[trigger] children(f)[i], h),
{
    let fs = children(f);
    if leaf(f, h) {
        let i = choose|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h);
        assert(leaf(children(f)[i], h));
    }
    if exists|i: int| 0 <= i < children(f).len() && leaf(#[trigger] children(f)[i], h) {
        let i = choose|i: int| 0 <= i < children(f).len() && leaf(#[trigger] children(f)[i], h);
        match f {
            Fut::One(_) => {},
            Fut::First(v) => { assert(v == fs && leaf(v[i], h)); },
            Fut::All(v) => { assert(v == fs && leaf(v[i], h)); },
            Fut::Any(v) => { assert(v == fs && leaf(v[i], h)); },
            Fut::Every(v) => { assert(v == fs && leaf(v[i], h)); },
            Fut::Unknown(v) => { assert(v == fs && leaf(v[i], h)); },
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_covers_waits(c: Core, f: Fut, gs: Seq<Fut>, p: Seq<int>)
    requires !(f is One), covers(c, f, gs, p),
    ensures waits_as(c, f, with(f, gs)),
{
    hide(evals_as);
    hide(woulds_as);
    let fs = children(f);
    let g = with(f, gs);
    assert(children(g) == gs);
    assert forall|h: nat| state_of(c, h) is Pending implies (#[trigger] leaf(g, h) <==> leaf(f, h)) by {
        lemma_leaf(f, h);
        lemma_leaf(g, h);
        if leaf(g, h) {
            let j = choose|j: int| 0 <= j < children(g).len() && leaf(#[trigger] children(g)[j], h);
            assert(stands(c, fs[p[j]], gs[j]));
            assert(leaf(fs[p[j]], h));
        }
        if leaf(f, h) {
            let a = choose|a: int| 0 <= a < children(f).len() && leaf(#[trigger] children(f)[a], h);
            if spent(f, eval(c, fs[a])) { lemma_done_leaves(c, fs[a], h); }
            assert(p.contains(a));
            let j = choose|j: int| 0 <= j < p.len() && p[j] == a;
            assert(stands(c, fs[p[j]], gs[j]));
            assert(leaf(gs[j], h));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_covers_evals(c: Core, f: Fut, gs: Seq<Fut>, p: Seq<int>)
    requires !(f is One), covers(c, f, gs, p),
    ensures evals_as(c, f, with(f, gs)),
{
    hide(waits_as);
    hide(woulds_as);
    let fs = children(f);
    let g = with(f, gs);
    assert(children(g) == gs);
    assert forall|d: Core| #[trigger] later(c, d) implies eval(d, g) == eval(d, f) by {
        lemma_evals(d, fs);
        lemma_evals(d, gs);
        let (r, s) = (evals(d, fs), evals(d, gs));
        assert forall|j: int| 0 <= j < s.len() implies among(r, #[trigger] s[j]) by { assert(stands(c, fs[p[j]], gs[j])); assert(r[p[j]] == s[j]); }
        assert forall|a: int| 0 <= a < r.len() implies spent(f, #[trigger] r[a]) || among(s, r[a]) by {
            if spent(f, eval(c, fs[a])) { lemma_done_stays(c, d, fs[a]); } else {
                assert(p.contains(a));
                let j = choose|j: int| 0 <= j < p.len() && p[j] == a;
                assert(stands(c, fs[p[j]], gs[j]));
                assert(s[j] == r[a]);
            }
        }
        lemma_settle_less(f, r, s);
        assert(settle(f, s) == settle(g, s));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_covers_woulds(c: Core, f: Fut, gs: Seq<Fut>, p: Seq<int>)
    requires !(f is One), covers(c, f, gs, p),
    ensures woulds_as(c, f, with(f, gs)),
{
    hide(waits_as);
    hide(evals_as);
    let fs = children(f);
    let g = with(f, gs);
    assert(children(g) == gs);
    assert forall|d: Core| #[trigger] later(c, d) implies would(d, g) == would(d, f) by {
        lemma_woulds(d, fs);
        lemma_woulds(d, gs);
        let (r, s) = (woulds(d, fs), woulds(d, gs));
        assert forall|j: int| 0 <= j < s.len() implies among(r, #[trigger] s[j]) by { assert(stands(c, fs[p[j]], gs[j])); assert(r[p[j]] == s[j]); }
        assert forall|a: int| 0 <= a < r.len() implies spent(f, #[trigger] r[a]) || among(s, r[a]) by {
            if spent(f, eval(c, fs[a])) { lemma_done_stays(c, d, fs[a]); lemma_done_would(d, fs[a]); } else {
                assert(p.contains(a));
                let j = choose|j: int| 0 <= j < p.len() && p[j] == a;
                assert(stands(c, fs[p[j]], gs[j]));
                assert(s[j] == r[a]);
            }
        }
        lemma_settle_less(f, r, s);
        assert(settle(f, s) == settle(g, s));
    }
}

pub open spec fn among(rs: Seq<Res>, x: Res) -> bool { exists|j: int| 0 <= j < rs.len() && #[trigger] rs[j] == x }

/// Only the states that occur among the children matter.
pub proof fn lemma_settle_among(f: Fut, rs: Seq<Res>)
    requires !(f is One),
    ensures settle(f, rs) == match f {
        Fut::All(_) => if among(rs, Res::Cut) { Res::Cut } else if among(rs, Res::Pending) { Res::Pending } else { Res::Done(true) },
        Fut::Any(_) => if among(rs, Res::Cut) || among(rs, Res::Done(true)) { Res::Cut } else if among(rs, Res::Pending) { Res::Pending } else { Res::Done(false) },
        Fut::Every(_) => if among(rs, Res::Cut) || among(rs, Res::Done(false)) { Res::Cut } else if among(rs, Res::Pending) { Res::Pending } else { Res::Done(true) },
        _ => if among(rs, Res::Cut) || among(rs, Res::Done(true)) || among(rs, Res::Done(false)) { Res::Cut } else { Res::Pending },
    },
{
    assert forall|i: int| 0 <= i < rs.len() implies among(rs, #[trigger] rs[i]) by {}
    assert forall|i: int| 0 <= i < rs.len() implies
        rs[i] is Cut || rs[i] is Pending || rs[i] == Res::Done(true) || #[trigger] rs[i] == Res::Done(false) by {}
}

pub proof fn lemma_settle_less(f: Fut, r: Seq<Res>, s: Seq<Res>)
    requires
        !(f is One),
        forall|j: int| 0 <= j < s.len() ==> among(r, #[trigger] s[j]),
        forall|a: int| 0 <= a < r.len() ==> spent(f, #[trigger] r[a]) || among(s, r[a]),
    ensures settle(f, r) == settle(f, s),
{
    lemma_settle_among(f, r);
    lemma_settle_among(f, s);
    assert forall|x: Res| #[trigger] among(s, x) implies among(r, x) by { let j = choose|j: int| 0 <= j < s.len() && #[trigger] s[j] == x; assert(among(r, s[j])); }
    assert forall|x: Res| #[trigger] among(r, x) && !spent(f, x) implies among(s, x) by { let a = choose|a: int| 0 <= a < r.len() && #[trigger] r[a] == x; assert(spent(f, r[a]) || among(s, r[a])); }
}

pub proof fn lemma_covers(c: Core, f: Fut, gs: Seq<Fut>, p: Seq<int>)
    requires !(f is One), covers(c, f, gs, p),
    ensures stands(c, f, with(f, gs)),
{
    lemma_covers_evals(c, f, gs, p);
    lemma_covers_waits(c, f, gs, p);
    lemma_covers_woulds(c, f, gs, p);
}

/// The children that are left are those that are not spent, each without what has settled.
#[verifier::spinoff_prover]
pub proof fn lemma_covers_shaved(c: Core, f: Fut, gs: Seq<Fut>, p: Seq<int>)
    requires
        !(f is One), p.len() == gs.len(),
        forall|j: int| #![trigger p[j]] #![trigger gs[j]] 0 <= j < gs.len() ==> 0 <= p[j] < children(f).len() && eval(c, children(f)[p[j]]) is Pending && shaved(c, children(f)[p[j]], gs[j]),
        forall|a: int| 0 <= a < children(f).len() ==> #[trigger] spent(f, eval(c, children(f)[a])) || p.contains(a),
    ensures shaved(c, f, with(f, gs)),
{
    let fs = children(f);
    let g = with(f, gs);
    assert(children(g) == gs);
    assert forall|y: Fut| #[trigger] gs.contains(y) implies exists|x: Fut| #[trigger] fs.contains(x) && !spent(f, eval(c, x)) && shaved(c, x, y) by {
        let j = choose|j: int| 0 <= j < gs.len() && gs[j] == y;
        assert(fs.contains(fs[p[j]]));
    }
    assert forall|x: Fut| #[trigger] fs.contains(x) && !spent(f, eval(c, x)) implies exists|y: Fut| #[trigger] gs.contains(y) && shaved(c, x, y) by {
        let i = choose|i: int| 0 <= i < fs.len() && fs[i] == x;
        assert(p.contains(i));
        let j = choose|j: int| 0 <= j < p.len() && p[j] == i;
        assert(gs.contains(gs[j]));
    }
    lemma_shaved(c, f, g);
}

/// `shaved`, one level deep.
pub proof fn lemma_shaved(c: Core, f: Fut, g: Fut)
    requires
        !(f is One), reads_alike(f, g),
        forall|y: Fut| #[trigger] children(g).contains(y) ==> exists|x: Fut| #[trigger] children(f).contains(x) && !spent(f, eval(c, x)) && shaved(c, x, y),
        forall|x: Fut| #[trigger] children(f).contains(x) && !spent(f, eval(c, x)) ==> exists|y: Fut| #[trigger] children(g).contains(y) && shaved(c, x, y),
    ensures shaved(c, f, g),
{}

/// What the child `y` of `g` is left of.
pub proof fn lemma_left_of(c: Core, f: Fut, g: Fut, y: Fut) -> (x: Fut)
    requires !(f is One), shaved(c, f, g), children(g).contains(y),
    ensures children(f).contains(x), !spent(f, eval(c, x)), shaved(c, x, y),
{
    let fs = children(f);
    let gs = children(g);
    assert(gs.contains(y));
    choose|x: Fut| #[trigger] fs.contains(x) && !spent(f, eval(c, x)) && shaved(c, x, y)
}

/// What is left of the child `x` of `f`.
pub proof fn lemma_leaves(c: Core, f: Fut, g: Fut, x: Fut) -> (y: Fut)
    requires !(f is One), shaved(c, f, g), children(f).contains(x), !spent(f, eval(c, x)),
    ensures children(g).contains(y), shaved(c, x, y),
{
    let fs = children(f);
    let gs = children(g);
    assert(fs.contains(x));
    choose|y: Fut| #[trigger] gs.contains(y) && shaved(c, x, y)
}

pub proof fn lemma_shaved_kind(c: Core, f: Fut, g: Fut)
    requires shaved(c, f, g),
    ensures f is One ==> g == f, !(f is One) ==> reads_alike(f, g),
{}

pub proof fn lemma_child_of(f: Fut, x: Fut)
    requires children(f).contains(x), !(f is One),
    ensures decreases_to!(f => x),
{}

/// What is left gives control back when the whole does.
#[verifier::spinoff_prover]
proof fn lemma_shaved_evals(c: Core, d: Core, f: Fut, g: Fut)
    requires shaved(c, f, g), later(c, d),
    ensures eval(d, g) == eval(d, f),
    decreases f,
{
    hide(shaved);
    hide(eval);
    hide(later);
    lemma_shaved_kind(c, f, g);
    if !(f is One) {
        let fs = children(f);
        let gs = children(g);
        lemma_evals(d, fs);
        lemma_evals(d, gs);
        let (r, s) = (evals(d, fs), evals(d, gs));
        assert forall|j: int| 0 <= j < s.len() implies among(r, #[trigger] s[j]) by {
            let y = gs[j];
            assert(gs.contains(y));
            let x = lemma_left_of(c, f, g, y);
            let i = choose|i: int| 0 <= i < fs.len() && fs[i] == x;
            lemma_child_of(f, x);
            lemma_shaved_evals(c, d, x, y);
            assert(r[i] == s[j]);
        }
        assert forall|i: int| 0 <= i < r.len() implies spent(f, #[trigger] r[i]) || among(s, r[i]) by {
            let x = fs[i];
            assert(fs.contains(x));
            if spent(f, eval(c, x)) { lemma_done_stays(c, d, x); } else {
                let y = lemma_leaves(c, f, g, x);
                let j = choose|j: int| 0 <= j < gs.len() && gs[j] == y;
                lemma_child_of(f, x);
                lemma_shaved_evals(c, d, x, y);
                assert(s[j] == r[i]);
            }
        }
        lemma_settle_less(f, r, s);
        assert(settle(f, s) == settle(g, s));
        lemma_node(d, f);
        lemma_node(d, g);
    }
}

proof fn lemma_node(d: Core, f: Fut)
    requires !(f is One),
    ensures eval(d, f) == settle(f, evals(d, children(f))),
{}

/// What was left of `f` at `b`, shaved again at `c`.
#[verifier::spinoff_prover]
pub proof fn lemma_shaved_trans(b: Core, c: Core, f: Fut, g: Fut, k: Fut)
    requires later(b, c), shaved(b, f, g), shaved(c, g, k),
    ensures shaved(c, f, k),
    decreases f,
{
    hide(shaved);
    hide(eval);
    hide(later);
    lemma_shaved_kind(b, f, g);
    lemma_shaved_kind(c, g, k);
    if !(f is One) {
        assert forall|z: Fut| #[trigger] children(k).contains(z) implies exists|x: Fut| #[trigger] children(f).contains(x) && !spent(f, eval(c, x)) && shaved(c, x, z) by {
            let y = lemma_left_of(c, g, k, z);
            let x = lemma_left_of(b, f, g, y);
            lemma_child_of(f, x);
            lemma_shaved_evals(b, c, x, y);
            lemma_shaved_trans(b, c, x, y, z);
        }
        assert forall|x: Fut| #[trigger] children(f).contains(x) && !spent(f, eval(c, x)) implies exists|z: Fut| #[trigger] children(k).contains(z) && shaved(c, x, z) by {
            if spent(f, eval(b, x)) { lemma_done_stays(b, c, x); }
            let y = lemma_leaves(b, f, g, x);
            lemma_shaved_evals(b, c, x, y);
            let z = lemma_leaves(c, g, k, y);
            lemma_child_of(f, x);
            lemma_shaved_trans(b, c, x, y, z);
        }
        lemma_shaved(c, f, k);
    }
}

pub proof fn lemma_stands_same(c: Core, f: Fut)
    ensures stands(c, f, f),
{}

pub proof fn lemma_later_same(c: Core)
    ensures later(c, c),
{}

pub proof fn lemma_later_trans(b: Core, c: Core, d: Core)
    requires later(b, c), later(c, d),
    ensures later(b, d),
{
    assert forall|h: nat| (#[trigger] state_of(b, h)) is Done implies state_of(d, h) == state_of(b, h) by { assert(state_of(c, h) is Done); }
}

/// What stood for `f` from `b` on, cut down further at `c`.
pub proof fn lemma_stands_trans(b: Core, c: Core, f: Fut, g: Fut, k: Fut)
    requires later(b, c), stands(b, f, g), stands(c, g, k),
    ensures stands(c, f, k),
{
    assert forall|d: Core| #[trigger] later(c, d) implies eval(d, k) == eval(d, f) && would(d, k) == would(d, f) by { lemma_later_trans(b, c, d); }
    assert forall|h: nat| state_of(c, h) is Pending implies (#[trigger] leaf(k, h) <==> leaf(f, h)) by {
        assert(!(state_of(b, h) is Done));
        assert(state_of(b, h) is Pending);
        assert(leaf(g, h) <==> leaf(f, h));
    }
}

} // verus!
