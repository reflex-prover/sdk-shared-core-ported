//! The loop of `_try_resolve_future` over the children of one combinator, as an invariant.
use vstd::prelude::*;
use super::messages::{fut, UnresolvedFuture};
use super::resolve::*;
use crate::protocol::Restate::types::Fut;
use crate::protocol::Restate::core::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub open spec fn kids(f: UnresolvedFuture) -> Seq<UnresolvedFuture> {
    match f {
        UnresolvedFuture::Single(_) => seq![],
        UnresolvedFuture::FirstCompleted(v) => v@,
        UnresolvedFuture::AllCompleted(v) => v@,
        UnresolvedFuture::FirstSucceededOrAllFailed(v) => v@,
        UnresolvedFuture::AllSucceededOrFirstFailed(v) => v@,
        UnresolvedFuture::Unknown(v) => v@,
    }
}

pub open spec fn futs(v: Seq<UnresolvedFuture>) -> Seq<Fut> { Seq::new(v.len(), |i: int| fut(v[i])) }

pub proof fn lemma_kids(f: UnresolvedFuture)
    requires !(f is Single),
    ensures children(fut(f)) == futs(kids(f)), !(fut(f) is One),
{
    assert(children(fut(f)) =~= futs(kids(f)));
}

/// `g` is what is left of `f`, and stands for it.
pub open spec fn remains(c: Core, f: Fut, g: Fut) -> bool { stands(c, f, g) && unsettled(c, g) && shaved(c, f, g) }

/// `v` is what is left of the children `v0` of the future `f`; the first `i` have been looked at. `p` says which they were.
pub open spec fn walk(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>, i: int) -> bool {
    &&& !(f is One) && children(f) == futs(v0)
    &&& p.len() == v.len() && 0 <= i <= v.len()
    &&& forall|j: int| #![trigger p[j]] 0 <= j < v.len() ==> 0 <= p[j] < v0.len()
    &&& forall|j: int| #![trigger p[j]] #![trigger v[j]] i <= j < v.len() ==> v[j] == v0[p[j]]
    &&& forall|j: int| #![trigger p[j]] #![trigger v[j]] 0 <= j < i ==> eval(c, fut(v0[p[j]])) is Pending && remains(c, fut(v0[p[j]]), fut(v[j]))
    &&& forall|a: int| 0 <= a < v0.len() ==> #[trigger] spent(f, eval(c, fut(v0[a]))) || p.contains(a)
}

pub proof fn lemma_walk_start(c: Core, f: UnresolvedFuture, p: Seq<int>)
    requires !(f is Single), p == Seq::new(kids(f).len(), |j: int| j),
    ensures walk(c, fut(f), kids(f), kids(f), p, 0),
{
    lemma_kids(f);
    assert forall|a: int| 0 <= a < kids(f).len() implies p.contains(a) by { assert(p[a] == a); }
}

pub proof fn lemma_walk_next(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>, i: int, g: UnresolvedFuture)
    requires walk(c, f, v0, v, p, i), i < v.len(), eval(c, fut(v[i])) is Pending, remains(c, fut(v[i]), fut(g)),
    ensures walk(c, f, v0, v.update(i, g), p, i + 1),
{
    assert(v[i] == v0[p[i]]);
}

/// The next child is one of the first ones, untouched.
pub proof fn lemma_walk_at(c: Core, f0: UnresolvedFuture, v: Seq<UnresolvedFuture>, p: Seq<int>, i: int)
    requires walk(c, fut(f0), kids(f0), v, p, i), i < v.len(), !(f0 is Single),
    ensures decreases_to!(f0 => v[i]),
{
    assert(v[i] == kids(f0)[p[i]]);
}

pub proof fn lemma_with(f: UnresolvedFuture, g: UnresolvedFuture)
    requires
        f is FirstCompleted && g is FirstCompleted || f is Unknown && g is Unknown || f is AllCompleted && g is AllCompleted
            || f is FirstSucceededOrAllFailed && g is FirstSucceededOrAllFailed || f is AllSucceededOrFirstFailed && g is AllSucceededOrFirstFailed,
    ensures fut(g) == with(fut(f), futs(kids(g))),
{
    lemma_kids(g);
}

pub open spec fn dropped<A>(s: Seq<A>, i: int) -> Seq<A> { s.update(i, s.last()).drop_last() }

pub proof fn lemma_walk_drop(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>, i: int, g: UnresolvedFuture)
    requires walk(c, f, v0, v, p, i), i < v.len(), spent(f, eval(c, fut(v[i]))),
    ensures walk(c, f, v0, dropped(v.update(i, g), i), dropped(p, i), i),
{
    let (w, q) = (dropped(v.update(i, g), i), dropped(p, i));
    let n = v.len() - 1;
    assert(v[i] == v0[p[i]]);
    assert forall|j: int| 0 <= j < w.len() implies (#[trigger] q[j]) == p[if j == i { n } else { j }] && (j > i || (j == i && i < n) ==> w[j] == v[if j == i { n } else { j }]) by {}
    assert forall|j: int| #![trigger q[j]] #![trigger w[j]] i <= j < w.len() implies w[j] == v0[q[j]] by { assert(v[if j == i { n } else { j }] == v0[p[if j == i { n } else { j }]]); }
    assert forall|j: int| #![trigger q[j]] #![trigger w[j]] 0 <= j < i implies eval(c, fut(v0[q[j]])) is Pending && remains(c, fut(v0[q[j]]), fut(w[j])) by {
        assert(q[j] == p[j] && w[j] == v[j]);
    }
    assert forall|a: int| 0 <= a < v0.len() implies #[trigger] spent(f, eval(c, fut(v0[a]))) || q.contains(a) by {
        if !spent(f, eval(c, fut(v0[a]))) {
            assert(p.contains(a));
            let j = choose|j: int| 0 <= j < p.len() && p[j] == a;
            assert(j != i);
            assert(q[if j == n { i } else { j }] == a);
        }
    }
}

/// What a combinator without pending children is.
pub open spec fn settled(f: Fut) -> Res {
    match f { Fut::All(_) => Res::Done(true), Fut::Any(_) => Res::Done(false), Fut::Every(_) => Res::Done(true), _ => Res::Pending }
}

pub proof fn lemma_walk_end(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>)
    requires walk(c, f, v0, v, p, v.len() as int),
    ensures eval(c, f) == (if v.len() == 0 { settled(f) } else { Res::Pending }), remains(c, f, with(f, futs(v))),
{
    let fs = children(f);
    let rs = evals(c, fs);
    lemma_evals(c, fs);
    lemma_settle_among(f, rs);
    assert forall|a: int| 0 <= a < rs.len() implies spent(f, #[trigger] rs[a]) || (rs[a] is Pending && v.len() > 0) by {
        assert(rs[a] == eval(c, fut(v0[a])));
        if !spent(f, eval(c, fut(v0[a]))) {
            let j = choose|j: int| 0 <= j < p.len() && p[j] == a;
            assert(eval(c, fut(v0[p[j]])) is Pending);
        }
    }
    if v.len() > 0 {
        assert(eval(c, fut(v0[p[0]])) is Pending);
        assert(rs[p[0]] is Pending);
        assert(among(rs, Res::Pending));
    } else {
        assert(!among(rs, Res::Pending));
    }
    assert(!among(rs, Res::Cut));
    assert(eval(c, f) == settle(f, rs));
    let gs = futs(v);
    assert forall|a: int| 0 <= a < fs.len() implies #[trigger] spent(f, eval(c, fs[a])) || p.contains(a) by { assert(spent(f, eval(c, fut(v0[a]))) || p.contains(a)); }
    assert forall|j: int| #![trigger p[j]] #![trigger gs[j]] 0 <= j < gs.len() implies 0 <= p[j] < fs.len() && stands(c, fs[p[j]], gs[j]) by { assert(remains(c, fut(v0[p[j]]), fut(v[j]))); }
    lemma_covers(c, f, gs, p);
    assert forall|j: int| #![trigger p[j]] #![trigger gs[j]] 0 <= j < gs.len() implies 0 <= p[j] < fs.len() && eval(c, fs[p[j]]) is Pending && shaved(c, fs[p[j]], gs[j]) by {
        assert(eval(c, fut(v0[p[j]])) is Pending && remains(c, fut(v0[p[j]]), fut(v[j])));
    }
    lemma_covers_shaved(c, f, gs, p);
    let g = with(f, gs);
    assert forall|h: nat| #[trigger] leaf(g, h) implies state_of(c, h) is Pending by {
        lemma_leaf(g, h);
        let j = choose|j: int| 0 <= j < children(g).len() && leaf(#[trigger] children(g)[j], h);
        assert(eval(c, fut(v0[p[j]])) is Pending && remains(c, fut(v0[p[j]]), fut(v[j])));
        assert(leaf(fut(v[j]), h));
    }
}

/// Where the children that are left will stand once the results of runs are acknowledged.
pub open spec fn acked(c: Core, v0: Seq<UnresolvedFuture>, p: Seq<int>, i: int) -> Seq<Res> { Seq::new(i as nat, |j: int| would(c, fut(v0[p[j]]))) }

pub proof fn lemma_acked_next(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>, i: int)
    requires walk(c, f, v0, v, p, i), i < v.len(),
    ensures forall|x: Res| #[trigger] among(acked(c, v0, p, i + 1), x) <==> among(acked(c, v0, p, i), x) || x == would(c, fut(v[i])),
{
    let (s, t) = (acked(c, v0, p, i), acked(c, v0, p, i + 1));
    assert(v[i] == v0[p[i]]);
    assert(t =~= s.push(would(c, fut(v[i]))));
    assert forall|x: Res| #[trigger] among(t, x) <==> among(s, x) || x == would(c, fut(v[i])) by {
        if among(s, x) { let j = choose|j: int| 0 <= j < s.len() && #[trigger] s[j] == x; assert(t[j] == x); }
        if x == would(c, fut(v[i])) { assert(t[i] == x); }
        if among(t, x) { let j = choose|j: int| 0 <= j < t.len() && #[trigger] t[j] == x; if j < i { assert(s[j] == x); } }
    }
}

pub proof fn lemma_acked_drop(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>, i: int)
    requires walk(c, f, v0, v, p, i), i < v.len(),
    ensures acked(c, v0, dropped(p, i), i) == acked(c, v0, p, i),
{
    assert(acked(c, v0, dropped(p, i), i) =~= acked(c, v0, p, i));
}

/// Where the whole will stand.
pub proof fn lemma_acked_end(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>)
    requires walk(c, f, v0, v, p, v.len() as int),
    ensures ({
        let s = acked(c, v0, p, v.len() as int);
        &&& !among(s, Res::Cut) && (v.len() == 0 ==> forall|x: Res| !#[trigger] among(s, x))
        &&& would(c, f) == match f {
                Fut::All(_) => if among(s, Res::Pending) { Res::Pending } else { Res::Done(true) },
                Fut::Any(_) => if among(s, Res::Done(true)) { Res::Done(true) } else if among(s, Res::Pending) { Res::Pending } else { Res::Done(false) },
                Fut::Every(_) => if among(s, Res::Done(false)) { Res::Done(false) } else if among(s, Res::Pending) { Res::Pending } else { Res::Done(true) },
                _ => if among(s, Res::Done(true)) || among(s, Res::Done(false)) { Res::Done(true) } else { Res::Pending },
            }
    }),
{
    let fs = children(f);
    let (r, s) = (woulds(c, fs), acked(c, v0, p, v.len() as int));
    lemma_woulds(c, fs);
    assert forall|j: int| 0 <= j < s.len() implies among(r, #[trigger] s[j]) && !(s[j] is Cut) by { assert(r[p[j]] == s[j]); lemma_would_uncut(c, fut(v0[p[j]])); }
    assert forall|a: int| 0 <= a < r.len() implies spent(f, #[trigger] r[a]) || among(s, r[a]) by {
        assert(r[a] == would(c, fut(v0[a])));
        if spent(f, eval(c, fut(v0[a]))) { lemma_done_would(c, fut(v0[a])); } else {
            let j = choose|j: int| 0 <= j < p.len() && p[j] == a;
            assert(s[j] == r[a]);
        }
    }
    lemma_settle_less(f, r, s);
    lemma_settle_among(f, s);
}

proof fn lemma_would_uncut(c: Core, f: Fut)
    ensures !(would(c, f) is Cut),
{}

/// A child that short-circuits, or settles a combinator of its own accord.
pub proof fn lemma_walk_cut(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>, i: int)
    requires walk(c, f, v0, v, p, i), i < v.len(), ({
        let r = eval(c, fut(v[i]));
        r is Cut || match f { Fut::All(_) => false, Fut::Any(_) => r == Res::Done(true), Fut::Every(_) => r == Res::Done(false), _ => r is Done }
    }),
    ensures eval(c, f) is Cut,
{
    let rs = evals(c, children(f));
    lemma_evals(c, children(f));
    lemma_settle_among(f, rs);
    assert(v[i] == v0[p[i]]);
    assert(among(rs, rs[p[i]]));
}

} // verus!
