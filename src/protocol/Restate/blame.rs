//! The converse of R3: of programs that keep to their awaits, a replay fails with 570 by divergence (`broke`) only if it did something else than the
//! attempt that wrote the journal. An ephemeral read in a replay is a 570 too, and no divergence. (R2 alone would let a replay fail where the live run went on.)
use vstd::prelude::*;
use super::types::*;
use super::core::*;
use super::attempt::*;
use super::point::*;
use super::props::*;
use super::inv::*;
use super::step::*;
use super::pair::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// At `p` the journal holds a command that `op` does not lead to.
pub open spec fn contradicts(o: Opts, p: Point, arr: Seq<Note>, cmds: Seq<Cmd>, given: Seq<Held>, op: Op) -> bool {
    match op {
        Op::Ask(ask, lax) => p.cmds < given.len() && !could_stand(o, p, ask, lax, given[p.cmds as int]),
        Op::Await(f) => exists|n: nat| #[trigger] turns_ok(o, p, arr, cmds, f, n) && {
            let q = point_goes(o, p, arr, f, n);
            q.cmds < given.len() && match turn(o, at(q, arr), f) {
                Turn::Stuck => true,
                Turn::Kill(t) => !could_stand(o, q, cancel_ask(t), false, given[q.cmds as int]),
                _ => false,
            }
        },
        _ => p.cmds < given.len(),
    }
}

/// `held` is of the call's type and, if it can be read, agrees with it.
pub open spec fn could_stand(o: Opts, p: Point, ask: Ask, lax: bool, held: Held) -> bool {
    type_fits(ask, held.ty) && (held.cmd matches Some(u) ==> agrees(wanted(p.c, ask, u), u, lax || o.lax))
}

pub open spec fn blame_ok(o: Opts, a: Attempt) -> bool {
    &&& forall|i: int| 0 <= i < a.obs.len() - 1 ==> !((#[trigger] a.obs[i]).op is Stop)
    &&& up(a) ==> forall|i: int| 0 <= i < a.obs.len() ==> !((#[trigger] a.obs[i]).op is Stop)
    &&& a.broke matches Some(op) ==> op is Ask || op is Await || op is Stop
    &&& a.steady ==> {
        let p = follow(o, a.arrived, a.obs);
        &&& a.obs.len() > 0 && a.obs.last().op is Stop ==> p.cmds == a.issued.len()
        &&& a.broke matches Some(op) ==> contradicts(o, p, a.arrived, a.issued, a.given, op)
    }
}

pub proof fn lemma_blame_new(o: Opts, no: nat)
    ensures blame_ok(o, new_attempt(no)),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_blame_step(o: Opts, a: Attempt, e: Event)
    requires inv(o, a), open_ok(o, a), blame_ok(o, a), can(o, a, e),
    ensures blame_ok(o, advance(o, a, e)),
{
    hide(describes);
    hide(names);
    hide(open_ok);
    hide(settles);
    let b = advance(o, a, e);
    if !up(a) {
        assert(b.obs == a.obs && b.arrived == a.arrived && b.issued == a.issued && b.given == a.given && b.broke == a.broke);
    } else {
        if b.obs != a.obs { assert(b.obs.drop_last() =~= a.obs); }
        if diverges(o, a, e) && b.steady { lemma_broke(o, a, e); }
        if e is Stop && b.steady && b.obs != a.obs { lemma_blame_stop(o, a); }
    }
}

/// A program that ends has used the whole journal.
#[verifier::spinoff_prover]
proof fn lemma_blame_stop(o: Opts, a: Attempt)
    requires inv(o, a), open_ok(o, a), up(a), can(o, a, Event::Stop), advance(o, a, Event::Stop).steady, advance(o, a, Event::Stop).obs != a.obs,
    ensures ({ let b = advance(o, a, Event::Stop); follow(o, b.arrived, b.obs).cmds == b.issued.len() }),
{
    hide(describes);
    hide(names);
    let b = advance(o, a, Event::Stop);
    assert(b.obs.drop_last() =~= a.obs);
    lemma_step(o, a, Event::Stop);
    assert(follow(o, b.arrived, b.obs) == point_step(o, follow(o, b.arrived, a.obs), b.arrived, b.obs.last()));
    let (f, n) = pending(a);
    assert(point_goes(o, follow(o, a.arrived, a.obs), a.arrived, f, 0) == follow(o, a.arrived, a.obs));
}

#[verifier::spinoff_prover]
proof fn lemma_broke(o: Opts, a: Attempt, e: Event)
    requires inv(o, a), up(a), can(o, a, e), diverges(o, a, e), a.steady, keeps_await(a, e),
    ensures ({
        let b = advance(o, a, e);
        contradicts(o, follow(o, b.arrived, b.obs), b.arrived, b.issued, b.given, op_of(e))
    }),
{
    hide(all_told); hide(follow); hide(turn); hide(go);
    let b = advance(o, a, e);
    let c = a.core;
    let arr = a.arrived;
    let p = follow(o, arr, a.obs);
    let (g, m) = pending(a);
    match e {
        Event::Ask { ask, lax, used } => {
            assert(point_goes(o, p, arr, g, 0) == p);
            assert(p == here(a));
            assert(c.replay[0] == a.given[a.issued.len() as int]);
            if let Some(u) = a.given[a.issued.len() as int].cmd { assert(wanted(p.c, ask, u) == wanted(c, ask, u)); }
        },
        Event::Poll { f, turns, end } => {
            let w = walked(o, a, f, turns);
            assert(keeps(o, c, f, turns)) by { reveal(turn); }
            lemma_walked(o, a, f, turns);
            let n = turns_of(a) + turns;
            let q = point_goes(o, p, arr, f, n);
            assert(q == here(w));
            assert(turns_ok(o, p, arr, b.issued, f, n)) by { assert(b.issued == w.issued); }
            assert(w.core.phase is Replay) by { reveal(turn); }
            lemma_stuck_at(o, w, f);
        },
        _ => {
            assert(point_goes(o, p, arr, g, 0) == p);
            assert(p == here(a));
        },
    }
}

/// A replay that cannot go on, seen from the point.
proof fn lemma_stuck_at(o: Opts, w: Attempt, f: Fut)
    requires inv(o, w), w.core.phase is Replay, w.given.len() > 0, turn(o, w.core, f) == Turn::Fail(mismatch()),
    ensures ({
        let q = here(w);
        let t = turn(o, at(q, w.arrived), f);
        q.cmds < w.given.len() && match t {
            Turn::Stuck => true,
            Turn::Kill(id) => !could_stand(o, q, cancel_ask(id), false, w.given[q.cmds as int]),
            _ => false,
        }
    }),
{
    let c = w.core;
    let q = here(w);
    let d = at(q, w.arrived);
    lemma_eval_same(c, d, f);
    assert(c.replay[0] == w.given[w.issued.len() as int]);
    assert(d.queue == c.queue);
    if turn(o, d, f) is Kill {
        let id = turn(o, d, f)->Kill_0;
        if let Some(u) = c.replay[0].cmd { assert(wanted(q.c, cancel_ask(id), u) == wanted(c, cancel_ask(id), u)); }
    }
}

/// The same act, times apart: those are read from the clock.
pub open spec fn exactly(x: Op, y: Op) -> bool {
    match (x, y) {
        (Op::Ask(Ask::Issue { cmd: a, count: m }, l), Op::Ask(Ask::Issue { cmd: b, count: n }, k)) => l == k && m == n && a == (Cmd { time: a.time, ..b }),
        _ => x == y,
    }
}

/// The journal `y` was given is what `x` wrote or replayed, and everything `x` heard is in it.
pub open spec fn replays(y: Attempt, x: Attempt) -> bool {
    &&& y.given.len() <= x.issued.len()
    &&& forall|i: int| 0 <= i < y.given.len() ==> #[trigger] y.given[i] == (Held { ty: x.issued[i].ty, cmd: Some(x.issued[i]) })
    &&& x.arrived.is_prefix_of(y.arrived)
}

/// The program of `y` did what the program of `x` did, up to the act that made the replay fail.
pub open spec fn repeats(y: Attempt, x: Attempt) -> bool {
    &&& y.broke is Some && y.obs.len() < x.obs.len()
    &&& forall|i: int| 0 <= i < y.obs.len() ==> exactly(#[trigger] x.obs[i].op, y.obs[i].op)
    &&& exactly(x.obs[y.obs.len() as int].op, y.broke->Some_0)
}

#[verifier::spinoff_prover]
pub proof fn theorem_no_false_mismatch(o: Opts, x: Attempt, y: Attempt)
    requires inv(o, x), blame_ok(o, x), inv(o, y), blame_ok(o, y), x.steady, y.steady, replays(y, x), y.issued.len() <= y.given.len(),
    ensures !repeats(y, x),
{
    hide(told); hide(point_step); hide(follow); hide(turn); hide(contradicts); hide(stands_for); hide(could_stand);
    if repeats(y, x) {
        let n = y.obs.len() as int;
        let arr = y.arrived;
        let cx = x.obs.take(n);
        let all = x.issued;
        assert(all.is_prefix_of(all)) by { assert(all.take(all.len() as int) =~= all); }
        lemma_told_more(o, x.arrived, arr, all, all, x.obs);
        assert forall|i: int| 0 <= i < cx.len() implies told(o, follow(o, arr, cx.take(i)), arr, all, #[trigger] cx[i]) by {
            assert(cx.take(i) =~= x.obs.take(i));
            assert(cx[i] == x.obs[i]);
        }
        assert forall|i: int| 0 <= i < cx.len() implies same_op(#[trigger] cx[i].op, y.obs[i].op) by { assert(exactly(x.obs[i].op, y.obs[i].op)); }
        assert(journals_agree(all, y.issued)) by {
            assert forall|i: int| 0 <= i < all.len() && 0 <= i < y.issued.len() implies #[trigger] all[i] == y.issued[i] by {
                assert(y.given[i].cmd == Some(y.issued[i]));
            }
        }
        lemma_same_story(o, arr, all, y.issued, cx, y.obs);
        let p = follow(o, arr, cx);
        assert(told(o, p, arr, all, x.obs[n]));
        if x.obs[n].op is Stop {
            assert(n == x.obs.len() - 1);
            assert(x.obs.drop_last() =~= cx);
            assert(follow(o, x.arrived, x.obs).cmds == x.issued.len());
            assert(follow(o, arr, x.obs) == point_step(o, p, arr, x.obs[n])) by { reveal(follow); }
            assert(p.cmds == x.issued.len()) by { reveal(point_step); }
        }
        lemma_clash(o, p, arr, all, y.issued, y.given, x.obs[n], y.broke->Some_0);
    }
}

/// What was told at `p` is no contradiction at `p`.
#[verifier::spinoff_prover]
proof fn lemma_clash(o: Opts, p: Point, arr: Seq<Note>, cmds: Seq<Cmd>, mine: Seq<Cmd>, given: Seq<Held>, x: Obs, op: Op)
    requires told(o, p, arr, cmds, x), exactly(x.op, op), given.len() <= cmds.len(),
        forall|i: int| 0 <= i < given.len() ==> #[trigger] given[i] == (Held { ty: cmds[i].ty, cmd: Some(cmds[i]) }),
        x.op is Stop ==> p.cmds == cmds.len(),
        op is Ask || op is Await || op is Stop,
        contradicts(o, p, arr, mine, given, op),
    ensures false,
{
    hide(turn);
    match (x.op, op) {
        (Op::Ask(a, lax), Op::Ask(b, k)) => {
            let u = cmds[p.cmds as int];
            assert(given[p.cmds as int].ty == u.ty);
        },
        (Op::Await(f), Op::Await(g)) => {
            let n = choose|n: nat| #[trigger] turns_ok(o, p, arr, mine, f, n) && {
                let q = point_goes(o, p, arr, f, n);
                q.cmds < given.len() && match turn(o, at(q, arr), f) {
                    Turn::Stuck => true,
                    Turn::Kill(t) => !could_stand(o, q, cancel_ask(t), false, given[q.cmds as int]),
                    _ => false,
                }
            };
            let t = x.turns;
            if t < n { assert(turn_ok(o, point_goes(o, p, arr, f, t), arr, mine, f)); }
            if n < t {
                let q = point_goes(o, p, arr, f, n);
                assert(turn_ok(o, q, arr, cmds, f));
                assert(given[q.cmds as int].ty == cmds[q.cmds as int].ty);
            }
        },
        _ => {},
    }
}

} // verus!
