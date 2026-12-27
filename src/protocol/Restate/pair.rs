//! Two attempts at one journal. A replay is told what the live run was told (R2), and it fails with 570 by divergence only if
//! the program did something else (the converse of R3).
use vstd::prelude::*;
use super::types::*;
use super::core::*;
use super::attempt::*;
use super::point::*;
use super::props::*;
use super::inv::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// The commands the first `n` acts of `a` used.
pub open spec fn used_by(o: Opts, a: Attempt, n: int) -> nat { follow(o, a.arrived, a.obs.take(n)).cmds }

/// The first `n` acts of `x` and `y` used commands that both have, and they are the same.
pub open spec fn on_record(o: Opts, x: Attempt, y: Attempt, n: int) -> bool {
    let k = used_by(o, x, n);
    k <= x.issued.len() && k <= y.issued.len() && x.issued.take(k as int) == y.issued.take(k as int)
}

/// R2, for two attempts: as long as the program does the same, it is told the same.
pub open spec fn retold(o: Opts, x: Attempt, y: Attempt) -> bool {
    forall|n: int| #[trigger] same_acts(x.obs, y.obs, n) && 0 <= n && x.steady && y.steady && on_record(o, x, y, n) ==> same_answers(x.obs, y.obs, n)
}

pub proof fn lemma_cmds_grow(o: Opts, arr: Seq<Note>, obs: Seq<Obs>, n: int)
    requires 0 <= n <= obs.len(),
    ensures follow(o, arr, obs.take(n)).cmds <= follow(o, arr, obs).cmds,
    decreases obs.len() - n,
{
    if n < obs.len() {
        lemma_cmds_grow(o, arr, obs, n + 1);
        assert(obs.take(n + 1).drop_last() =~= obs.take(n));
        let p = follow(o, arr, obs.take(n));
        if let Op::Await(f) = obs[n].op { lemma_goes_cmds(o, p, arr, f, obs[n].turns); }
    } else { assert(obs.take(n) =~= obs); }
}

proof fn lemma_goes_cmds(o: Opts, p: Point, arr: Seq<Note>, f: Fut, n: nat)
    ensures point_goes(o, p, arr, f, n).cmds >= p.cmds,
    decreases n,
{
    if n > 0 { lemma_goes_cmds(o, p, arr, f, (n - 1) as nat); }
}

/// What the first `n` acts were told needs only the commands they used.
pub proof fn lemma_told_cut(o: Opts, arr: Seq<Note>, cmds: Seq<Cmd>, obs: Seq<Obs>, n: int)
    requires 0 <= n <= obs.len(), all_told(o, arr, cmds, obs), follow(o, arr, obs.take(n)).cmds <= cmds.len(),
    ensures all_told(o, arr, cmds.take(follow(o, arr, obs.take(n)).cmds as int), obs.take(n)),
{
    hide(told); hide(point_step); hide(follow);
    let cut = obs.take(n);
    let k = follow(o, arr, cut).cmds;
    assert forall|i: int| 0 <= i < cut.len() implies told(o, follow(o, arr, cut.take(i)), arr, cmds.take(k as int), #[trigger] cut[i]) by {
        assert(cut.take(i) =~= obs.take(i));
        assert(cut[i] == obs[i]);
        lemma_cmds_grow(o, arr, cut, i + 1);
        assert(cut.take(i + 1).drop_last() =~= cut.take(i));
        assert(follow(o, arr, cut.take(i + 1)) == point_step(o, follow(o, arr, cut.take(i)), arr, cut[i])) by { reveal(follow); }
        lemma_told_fewer(o, follow(o, arr, cut.take(i)), arr, cmds, k, cut[i]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_told_fewer(o: Opts, p: Point, arr: Seq<Note>, cmds: Seq<Cmd>, k: nat, x: Obs)
    requires told(o, p, arr, cmds, x), k <= cmds.len(), point_step(o, p, arr, x).cmds <= k,
    ensures told(o, p, arr, cmds.take(k as int), x),
{
    hide(turn); hide(go);
    if let Op::Await(f) = x.op {
        assert forall|j: nat| j < x.turns implies turn_ok(o, #[trigger] point_goes(o, p, arr, f, j), arr, cmds.take(k as int), f) by {
            let q = point_goes(o, p, arr, f, j);
            assert(turn_ok(o, q, arr, cmds, f));
            lemma_goes_later(o, p, arr, f, j + 1, x.turns);
            assert(point_goes(o, p, arr, f, j + 1) == point_go(o, q, arr, f));
        }
    }
}

proof fn lemma_goes_later(o: Opts, p: Point, arr: Seq<Note>, f: Fut, m: nat, n: nat)
    requires m <= n,
    ensures point_goes(o, p, arr, f, m).cmds <= point_goes(o, p, arr, f, n).cmds,
    decreases n,
{
    if m < n { lemma_goes_later(o, p, arr, f, m, (n - 1) as nat); }
}

/// The first `n` acts of two attempts lead to one point, seen in the longer order of notifications.
#[verifier::spinoff_prover]
pub proof fn lemma_together(o: Opts, x: Attempt, y: Attempt, arr: Seq<Note>, n: int)
    requires story_ok(o, x), story_ok(o, y), x.steady, y.steady, x.arrived.is_prefix_of(arr), y.arrived.is_prefix_of(arr),
        0 <= n, same_acts(x.obs, y.obs, n), on_record(o, x, y, n),
    ensures same_answers(x.obs, y.obs, n),
        follow(o, x.arrived, x.obs.take(n)) == follow(o, y.arrived, y.obs.take(n)),
        follow(o, arr, x.obs.take(n)) == follow(o, x.arrived, x.obs.take(n)),
{
    hide(told); hide(point_step); hide(same_op);
    let k = used_by(o, x, n) as int;
    let (cx, cy) = (x.obs.take(n), y.obs.take(n));
    let c = x.issued.take(k);
    lemma_told_cut(o, x.arrived, x.issued, x.obs, n);
    assert(c.is_prefix_of(c)) by { assert(c.take(k) =~= c); }
    lemma_told_more(o, x.arrived, arr, c, c, cx);
    lemma_told_prefix(o, y.arrived, y.issued, y.obs, n);
    let all = y.issued;
    assert(all.is_prefix_of(all)) by { assert(all.take(all.len() as int) =~= all); }
    lemma_told_more(o, y.arrived, arr, all, all, cy);
    assert(journals_agree(c, all)) by {
        assert forall|i: int| 0 <= i < c.len() && 0 <= i < all.len() implies #[trigger] c[i] == all[i] by { assert(c[i] == y.issued.take(k)[i]); }
    }
    assert forall|i: int| 0 <= i < cx.len() implies same_op(#[trigger] cx[i].op, cy[i].op) by { assert(same_op(x.obs[i].op, y.obs[i].op)); }
    lemma_same_story(o, arr, c, all, cx, cy);
    assert forall|i: int| 0 <= i < n implies (#[trigger] x.obs[i]).out == y.obs[i].out by { assert(cx[i].out == cy[i].out); }
}

/// The acts of an attempt used commands it has.
pub proof fn lemma_used(o: Opts, x: Attempt, n: int)
    requires story_ok(o, x), x.steady, 0 <= n <= x.obs.len(),
    ensures used_by(o, x, n) <= x.issued.len(),
    decreases n,
{
    let obs = x.obs.take(n);
    if n > 0 {
        lemma_used(o, x, n - 1);
        assert(obs.drop_last() =~= x.obs.take(n - 1));
        let p = follow(o, x.arrived, x.obs.take(n - 1));
        assert(told(o, p, x.arrived, x.issued, x.obs[n - 1]));
        if let Op::Await(f) = x.obs[n - 1].op { lemma_goes_used(o, p, x.arrived, x.issued, f, x.obs[n - 1].turns); }
    } else { assert(obs =~= seq![]); }
}

proof fn lemma_goes_used(o: Opts, p: Point, arr: Seq<Note>, cmds: Seq<Cmd>, f: Fut, n: nat)
    requires turns_ok(o, p, arr, cmds, f, n), p.cmds <= cmds.len(),
    ensures point_goes(o, p, arr, f, n).cmds <= cmds.len(),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        assert(turn_ok(o, point_goes(o, p, arr, f, m), arr, cmds, f));
        assert forall|k: nat| k < m implies turn_ok(o, #[trigger] point_goes(o, p, arr, f, k), arr, cmds, f) by {}
        lemma_goes_used(o, p, arr, cmds, f, m);
    }
}

/// The same act at the same point uses as many commands, whatever answers it.
proof fn lemma_step_used(o: Opts, p: Point, arr: Seq<Note>, c1: Seq<Cmd>, c2: Seq<Cmd>, x: Obs, y: Obs)
    requires told(o, p, arr, c1, x), told(o, p, arr, c2, y), same_op(x.op, y.op),
    ensures point_step(o, p, arr, x).cmds == point_step(o, p, arr, y).cmds,
{
    if let Op::Await(f) = x.op { lemma_await_same(o, p, arr, c1, c2, f, x.turns, y.turns); }
}

/// Two attempts that did the same used as many commands, if those that both have are the same. So `y` has all that `x` used.
#[verifier::spinoff_prover]
pub proof fn lemma_used_same(o: Opts, x: Attempt, y: Attempt, arr: Seq<Note>, n: int)
    requires story_ok(o, x), story_ok(o, y), x.steady, y.steady, x.arrived.is_prefix_of(arr), y.arrived.is_prefix_of(arr),
        0 <= n, same_acts(x.obs, y.obs, n),
        forall|k: int| 0 <= k <= used_by(o, x, n) && k <= y.issued.len() ==> x.issued.take(k) == #[trigger] y.issued.take(k),
    ensures used_by(o, x, n) == used_by(o, y, n), used_by(o, x, n) <= y.issued.len(),
    decreases n,
{
    hide(told); hide(point_step); hide(same_op);
    lemma_used(o, x, n);
    lemma_used(o, y, n);
    let (cx, cy) = (x.obs.take(n), y.obs.take(n));
    if n > 0 {
        let m = n - 1;
        assert(cx.take(m) =~= x.obs.take(m));
        assert(cx.drop_last() =~= x.obs.take(m));
        assert(cy.drop_last() =~= y.obs.take(m));
        lemma_cmds_grow(o, x.arrived, cx, m);
        assert(same_acts(x.obs, y.obs, m));
        lemma_used(o, x, m);
        lemma_used_same(o, x, y, arr, m);
        lemma_together(o, x, y, arr, m);
        let p = follow(o, x.arrived, x.obs.take(m));
        assert(told(o, p, x.arrived, x.issued, x.obs[m]));
        assert(told(o, p, y.arrived, y.issued, y.obs[m]));
        lemma_told_prefix(o, x.arrived, x.issued, x.obs, m);
        assert(x.issued.is_prefix_of(x.issued)) by { assert(x.issued.take(x.issued.len() as int) =~= x.issued); }
        assert(y.issued.is_prefix_of(y.issued)) by { assert(y.issued.take(y.issued.len() as int) =~= y.issued); }
        lemma_told_more(o, x.arrived, arr, x.issued, x.issued, x.obs.take(m));
        lemma_told_step(o, p, x.arrived, arr, x.issued, x.issued, x.obs[m]);
        lemma_told_step(o, p, y.arrived, arr, y.issued, y.issued, y.obs[m]);
        assert(same_op(x.obs[m].op, y.obs[m].op));
        lemma_step_used(o, p, arr, x.issued, y.issued, x.obs[m], y.obs[m]);
        assert(cx.last() == x.obs[m] && cy.last() == y.obs[m]);
    } else { assert(cx =~= seq![]); assert(cy =~= seq![]); }
}

proof fn lemma_told_prefix(o: Opts, arr: Seq<Note>, cmds: Seq<Cmd>, obs: Seq<Obs>, n: int)
    requires 0 <= n <= obs.len(), all_told(o, arr, cmds, obs),
    ensures all_told(o, arr, cmds, obs.take(n)),
{
    let cut = obs.take(n);
    assert forall|i: int| 0 <= i < cut.len() implies told(o, follow(o, arr, cut.take(i)), arr, cmds, #[trigger] cut[i]) by {
        assert(cut.take(i) =~= obs.take(i));
        assert(cut[i] == obs[i]);
    }
}

/// R2 for a pair, from the order of their notifications.
pub proof fn lemma_retold(o: Opts, x: Attempt, y: Attempt, arr: Seq<Note>)
    requires inv(o, x), inv(o, y), x.arrived.is_prefix_of(arr), y.arrived.is_prefix_of(arr),
    ensures retold(o, x, y),
{
    assert forall|n: int| #[trigger] same_acts(x.obs, y.obs, n) && 0 <= n && x.steady && y.steady && on_record(o, x, y, n)
        implies same_answers(x.obs, y.obs, n) by {
        lemma_together(o, x, y, arr, n);
    }
}

} // verus!
