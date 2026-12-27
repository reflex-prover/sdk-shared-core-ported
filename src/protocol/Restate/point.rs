//! R2: where the program stands is a function of the order of the notifications and of what the program did. It does not
//! depend on how many notifications had arrived when it did it, so a replay cannot tell the program anything else.
use vstd::prelude::*;
use super::types::*;
use super::core::*;
use super::attempt::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// The part of an attempt the program can see.
pub open spec fn visible(c: Core) -> Core {
    Core { phase: Phase::Live, replay: seq![], queue: seq![], eager: no_eager(), proposed: Map::empty(), runs: Map::empty(),
        reads: Map::empty(), next_read: 1, input_closed: false, tried: untried(), ..c }
}

/// The await point, with the notifications and the commands before it.
pub struct Point {
    pub c: Core,
    pub seen: nat,
    pub cmds: nat,
}

pub open spec fn origin() -> Point { Point { c: visible(fresh()), seen: 0, cmds: 0 } }

/// The point, with the notifications `arr`.
pub open spec fn at(p: Point, arr: Seq<Note>) -> Core { Core { queue: arr.skip(p.seen as int), ..p.c } }

pub open spec fn point_go(o: Opts, p: Point, arr: Seq<Note>, f: Fut) -> Point {
    let t = turn(o, at(p, arr), f);
    Point { c: visible(go(o, at(p, arr), f)), seen: if t is Look { p.seen + 1 } else { p.seen }, cmds: if t is Kill { p.cmds + 1 } else { p.cmds } }
}

pub open spec fn point_goes(o: Opts, p: Point, arr: Seq<Note>, f: Fut, n: nat) -> Point
    decreases n,
{
    if n == 0 { p } else { point_go(o, point_goes(o, p, arr, f, (n - 1) as nat), arr, f) }
}

pub open spec fn point_step(o: Opts, p: Point, arr: Seq<Note>, x: Obs) -> Point {
    match (x.op, x.out) {
        (Op::Ask(ask, _), Out::Answer(u, _)) => Point { c: visible(issued(o, p.c, ask, u)), cmds: p.cmds + 1, ..p },
        (Op::Listen(name), _) => Point { c: visible(listen(p.c, name)), ..p },
        (Op::Await(f), Out::Cancelled) => {
            let q = point_goes(o, p, arr, f, x.turns);
            Point { c: visible(take(q.c, cancel_handle())), ..q }
        },
        (Op::Await(f), _) => point_goes(o, p, arr, f, x.turns),
        (Op::Take(h), Out::Took(Some(_))) => Point { c: visible(took(o, p.c, h)), ..p },
        _ => p,
    }
}

/// Where `obs` leads.
pub open spec fn follow(o: Opts, arr: Seq<Note>, obs: Seq<Obs>) -> Point
    decreases obs.len(),
{
    if obs.len() == 0 { origin() } else { point_step(o, follow(o, arr, obs.drop_last()), arr, obs.last()) }
}

/// The command `u` of the journal stands for the call `ask` made at `p`.
pub open spec fn stands_for(o: Opts, p: Point, ask: Ask, lax: bool, u: Cmd) -> bool {
    type_fits(ask, u.ty) && agrees(wanted(p.c, ask, u), u, lax || o.lax)
}

/// `n` turns at `f` from `p` keep control, and the children are cancelled by the journal's commands.
pub open spec fn turns_ok(o: Opts, p: Point, arr: Seq<Note>, cmds: Seq<Cmd>, f: Fut, n: nat) -> bool {
    forall|k: nat| k < n ==> turn_ok(o, #[trigger] point_goes(o, p, arr, f, k), arr, cmds, f)
}

pub open spec fn turn_ok(o: Opts, q: Point, arr: Seq<Note>, cmds: Seq<Cmd>, f: Fut) -> bool {
    let t = turn(o, at(q, arr), f);
    &&& moves(t)
    &&& t matches Turn::Kill(id) ==> q.cmds < cmds.len() && stands_for(o, q, cancel_ask(id), false, cmds[q.cmds as int])
}

/// What the program was told is what the point says.
pub open spec fn told(o: Opts, p: Point, arr: Seq<Note>, cmds: Seq<Cmd>, x: Obs) -> bool {
    &&& p.seen <= arr.len()
    &&& match x.op {
        Op::Ask(ask, lax) => x.out matches Out::Answer(u, h) && h == p.c.next_handle && p.cmds < cmds.len() && u == cmds[p.cmds as int]
            && stands_for(o, p, ask, lax, u),
        Op::Listen(_) => x.out == Out::Handle(p.c.next_handle),
        Op::Await(f) => {
            let q = point_goes(o, p, arr, f, x.turns);
            &&& turns_ok(o, p, arr, cmds, f, x.turns)
            &&& match turn(o, at(q, arr), f) { Turn::Ready => x.out is Ready, Turn::Cancelled => x.out is Cancelled, _ => false }
        },
        Op::Take(h) => x.out == Out::Took(offer(o, p.c, h)),
        Op::Peek(h) => x.out == Out::Is(offer(o, p.c, h) is Some),
        Op::Stop => x.out is Stopped,
    }
}

pub open spec fn all_told(o: Opts, arr: Seq<Note>, cmds: Seq<Cmd>, obs: Seq<Obs>) -> bool {
    forall|i: int| 0 <= i < obs.len() ==> told(o, follow(o, arr, obs.take(i)), arr, cmds, #[trigger] obs[i])
}

// ---------------------------------------------------------------
// Only the handles and the deliveries count
// ---------------------------------------------------------------

#[verifier::spinoff_prover]
pub proof fn lemma_eval_same(c: Core, d: Core, f: Fut)
    requires c.ready == d.ready, c.handles == d.handles,
    ensures eval(c, f) == eval(d, f),
    decreases f,
{
    hide(settle);
    match f {
        Fut::One(h) => {},
        Fut::First(fs) | Fut::Unknown(fs) | Fut::All(fs) | Fut::Any(fs) | Fut::Every(fs) => {
            lemma_evals(c, fs);
            lemma_evals(d, fs);
            assert forall|i: int| 0 <= i < fs.len() implies eval(c, #[trigger] fs[i]) == eval(d, fs[i]) by { lemma_eval_same(c, d, fs[i]); }
            assert(evals(c, fs) =~= evals(d, fs));
        },
    }
}

/// `p` is where the attempt's core `c` stands among the notifications `arr`.
pub open spec fn stands(c: Core, p: Point, arr: Seq<Note>) -> bool {
    &&& visible(c) == p.c
    &&& p.seen <= arr.len()
    &&& c.queue == arr.skip(p.seen as int)
}

/// A turn that keeps control, or settles, is the same turn at the point.
pub proof fn lemma_turn(o: Opts, c: Core, p: Point, arr: Seq<Note>, f: Fut)
    requires stands(c, p, arr), runs_code(c), moves(turn(o, c, f)) || turn(o, c, f) is Ready || turn(o, c, f) is Cancelled,
    ensures
        turn(o, at(p, arr), f) == turn(o, c, f),
        moves(turn(o, c, f)) ==> stands(go(o, c, f), point_go(o, p, arr, f), arr) && runs_code(go(o, c, f)),
{
    let d = at(p, arr);
    lemma_eval_same(c, d, f);
    assert(c.ready == p.c.ready && c.handles == p.c.handles && c.children == p.c.children && c.next_cid == p.c.next_cid && c.next_handle == p.c.next_handle);
    let t = turn(o, c, f);
    if t is Kill {
        let id = t->Kill_0;
        assert(numbered(c.next_cid, 0) =~= Seq::<nat>::empty());
        assert(verdict(o, d, cancel_ask(id), false) is None);
        assert(turn(o, d, f) == t);
        assert(visible(go(o, c, f)) =~= visible(go(o, d, f)));
        assert(go(o, c, f).queue == c.queue);
    } else if t is Look {
        assert(arr.skip(p.seen as int).drop_first() =~= arr.skip(p.seen as int + 1));
        assert(visible(go(o, c, f)) =~= visible(go(o, d, f)));
    } else if t is Learn {
        assert(visible(go(o, c, f)) =~= visible(go(o, d, f)));
    }
}

// ---------------------------------------------------------------
// More notifications change nothing that has been told
// ---------------------------------------------------------------

proof fn lemma_turn_more(o: Opts, p: Point, a: Seq<Note>, b: Seq<Note>, f: Fut)
    requires a.is_prefix_of(b), p.seen <= a.len(), p.c == visible(p.c),
        moves(turn(o, at(p, a), f)) || turn(o, at(p, a), f) is Ready || turn(o, at(p, a), f) is Cancelled,
    ensures
        turn(o, at(p, b), f) == turn(o, at(p, a), f),
        moves(turn(o, at(p, a), f)) ==> point_go(o, p, b, f) == point_go(o, p, a, f) && point_go(o, p, a, f).seen <= a.len()
            && point_go(o, p, a, f).c == visible(point_go(o, p, a, f).c),
{
    lemma_eval_same(at(p, a), at(p, b), f);
    let t = turn(o, at(p, a), f);
    if t is Look { assert(a[p.seen as int] == b[p.seen as int]); }
    assert(visible(go(o, at(p, a), f)) =~= visible(go(o, at(p, b), f)));
}

pub proof fn lemma_goes_more(o: Opts, p: Point, a: Seq<Note>, b: Seq<Note>, cmds: Seq<Cmd>, more: Seq<Cmd>, f: Fut, n: nat)
    requires a.is_prefix_of(b), cmds.is_prefix_of(more), p.seen <= a.len(), p.c == visible(p.c), turns_ok(o, p, a, cmds, f, n),
    ensures
        point_goes(o, p, b, f, n) == point_goes(o, p, a, f, n),
        point_goes(o, p, a, f, n).seen <= a.len(), point_goes(o, p, a, f, n).c == visible(point_goes(o, p, a, f, n).c),
        turns_ok(o, p, b, more, f, n),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_goes_more(o, p, a, b, cmds, more, f, m);
        let q = point_goes(o, p, a, f, m);
        assert(turn_ok(o, q, a, cmds, f));
        lemma_turn_more(o, q, a, b, f);
        assert(turn_ok(o, q, b, more, f));
        assert forall|k: nat| k < n implies turn_ok(o, #[trigger] point_goes(o, p, b, f, k), b, more, f) by {}
    }
}

/// One act: what it was told holds with more notifications and more commands.
#[verifier::spinoff_prover]
pub proof fn lemma_told_step(o: Opts, p: Point, a: Seq<Note>, b: Seq<Note>, cmds: Seq<Cmd>, more: Seq<Cmd>, x: Obs)
    requires a.is_prefix_of(b), cmds.is_prefix_of(more), p.c == visible(p.c), told(o, p, a, cmds, x),
    ensures told(o, p, b, more, x), point_step(o, p, b, x) == point_step(o, p, a, x), point_step(o, p, a, x).seen <= a.len(),
        point_step(o, p, a, x).c == visible(point_step(o, p, a, x).c),
{
    hide(turn); hide(go); hide(turn_ok);
    if let Op::Await(f) = x.op {
        lemma_goes_more(o, p, a, b, cmds, more, f, x.turns);
        lemma_turn_more(o, point_goes(o, p, a, f, x.turns), a, b, f);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_told_more(o: Opts, a: Seq<Note>, b: Seq<Note>, cmds: Seq<Cmd>, more: Seq<Cmd>, obs: Seq<Obs>)
    requires a.is_prefix_of(b), cmds.is_prefix_of(more), all_told(o, a, cmds, obs),
    ensures all_told(o, b, more, obs), follow(o, b, obs) == follow(o, a, obs), follow(o, a, obs).seen <= a.len(),
        follow(o, a, obs).c == visible(follow(o, a, obs).c),
    decreases obs.len(),
{
    hide(told); hide(point_step);
    if obs.len() > 0 {
        let d = obs.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies told(o, follow(o, a, d.take(i)), a, cmds, #[trigger] d[i]) by {
            assert(d.take(i) =~= obs.take(i)); assert(d[i] == obs[i]);
        }
        lemma_told_more(o, a, b, cmds, more, d);
        assert(obs.take(d.len() as int) =~= d);
        assert(told(o, follow(o, a, d), a, cmds, obs[d.len() as int]));
        lemma_told_step(o, follow(o, a, d), a, b, cmds, more, obs.last());
        assert forall|i: int| 0 <= i < obs.len() implies told(o, follow(o, b, obs.take(i)), b, more, #[trigger] obs[i]) by {
            if i < d.len() { assert(d.take(i) =~= obs.take(i)); assert(d[i] == obs[i]); } else { assert(obs.take(i) =~= d); }
        }
    }
}

// ---------------------------------------------------------------
// The same acts are told the same
// ---------------------------------------------------------------

/// The same act of the program: times and payloads apart, which are its own.
pub open spec fn same_op(x: Op, y: Op) -> bool {
    match (x, y) {
        (Op::Ask(Ask::Issue { cmd: a, count: m }, _), Op::Ask(Ask::Issue { cmd: b, count: n }, _)) =>
            m == n && a == (Cmd { time: a.time, payload: a.payload, ..b }),
        (Op::Ask(a, _), Op::Ask(b, _)) => a == b,
        _ => x == y,
    }
}

pub open spec fn journals_agree(a: Seq<Cmd>, b: Seq<Cmd>) -> bool {
    forall|i: int| 0 <= i < a.len() && 0 <= i < b.len() ==> #[trigger] a[i] == b[i]
}

pub proof fn lemma_await_same(o: Opts, p: Point, arr: Seq<Note>, c1: Seq<Cmd>, c2: Seq<Cmd>, f: Fut, m: nat, n: nat)
    requires turns_ok(o, p, arr, c1, f, m), turns_ok(o, p, arr, c2, f, n),
        !moves(turn(o, at(point_goes(o, p, arr, f, m), arr), f)),
        !moves(turn(o, at(point_goes(o, p, arr, f, n), arr), f)),
    ensures m == n,
{
    if m < n { assert(turn_ok(o, point_goes(o, p, arr, f, m), arr, c2, f)); }
    if n < m { assert(turn_ok(o, point_goes(o, p, arr, f, n), arr, c1, f)); }
}

/// The same call, answered by the same command, leads to the same point.
proof fn lemma_ask_same(o: Opts, c: Core, a: Ask, b: Ask, u: Cmd)
    requires same_op(Op::Ask(a, false), Op::Ask(b, false)),
    ensures visible(issued(o, c, a, u)) == visible(issued(o, c, b, u)),
{
    assert(visible(issued(o, c, a, u)) =~= visible(issued(o, c, b, u)));
}

/// One act more.
#[verifier::spinoff_prover]
proof fn lemma_same_step(o: Opts, p: Point, arr: Seq<Note>, c1: Seq<Cmd>, c2: Seq<Cmd>, x: Obs, y: Obs)
    requires told(o, p, arr, c1, x), told(o, p, arr, c2, y), journals_agree(c1, c2), same_op(x.op, y.op),
    ensures point_step(o, p, arr, x) == point_step(o, p, arr, y), x.out == y.out,
{
    match (x.op, y.op) {
        (Op::Await(f), Op::Await(g)) => { lemma_await_same(o, p, arr, c1, c2, f, x.turns, y.turns); },
        (Op::Ask(a, _), Op::Ask(b, _)) => {
            let (u, v) = (x.out->Answer_0, y.out->Answer_0);
            assert(c1[p.cmds as int] == c2[p.cmds as int]);
            assert(u == v);
            lemma_ask_same(o, p.c, a, b, u);
        },
        _ => {},
    }
}

/// On one order of notifications, the same acts lead to the same point and are told the same.
pub proof fn lemma_same_story(o: Opts, arr: Seq<Note>, c1: Seq<Cmd>, c2: Seq<Cmd>, x: Seq<Obs>, y: Seq<Obs>)
    requires all_told(o, arr, c1, x), all_told(o, arr, c2, y), journals_agree(c1, c2), x.len() == y.len(),
        forall|i: int| 0 <= i < x.len() ==> same_op(#[trigger] x[i].op, y[i].op),
    ensures follow(o, arr, x) == follow(o, arr, y), forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i]).out == y[i].out,
    decreases x.len(),
{
    hide(told); hide(point_step); hide(same_op); hide(journals_agree);
    if x.len() > 0 {
        let (dx, dy) = (x.drop_last(), y.drop_last());
        let n = dx.len() as int;
        assert forall|i: int| 0 <= i < n implies told(o, follow(o, arr, dx.take(i)), arr, c1, #[trigger] dx[i]) by {
            assert(dx.take(i) =~= x.take(i)); assert(dx[i] == x[i]);
        }
        assert forall|i: int| 0 <= i < n implies told(o, follow(o, arr, dy.take(i)), arr, c2, #[trigger] dy[i]) by {
            assert(dy.take(i) =~= y.take(i)); assert(dy[i] == y[i]);
        }
        assert forall|i: int| 0 <= i < n implies same_op(#[trigger] dx[i].op, dy[i].op) by { assert(same_op(x[i].op, y[i].op)); }
        lemma_same_story(o, arr, c1, c2, dx, dy);
        let p = follow(o, arr, dx);
        assert(x.take(n) =~= dx && y.take(n) =~= dy);
        assert(told(o, p, arr, c1, x[n]) && told(o, p, arr, c2, y[n]));
        assert(same_op(x[n].op, y[n].op));
        lemma_same_step(o, p, arr, c1, c2, x[n], y[n]);
        assert forall|i: int| 0 <= i < x.len() implies (#[trigger] x[i]).out == y[i].out by {
            if i < n { assert(dx[i] == x[i] && dy[i] == y[i]); assert(dx[i].out == dy[i].out); }
        }
    }
}

/// R2. Two attempts whose notifications come in one order, and whose journals agree where both have one: as long as the
/// program does the same, it is told the same, by the same notifications, however many had arrived.
pub proof fn theorem_same_order(o: Opts, a1: Seq<Note>, a2: Seq<Note>, c1: Seq<Cmd>, c2: Seq<Cmd>, x: Seq<Obs>, y: Seq<Obs>)
    requires all_told(o, a1, c1, x), all_told(o, a2, c2, y), a1.is_prefix_of(a2) || a2.is_prefix_of(a1), journals_agree(c1, c2),
        x.len() == y.len(), forall|i: int| 0 <= i < x.len() ==> same_op(#[trigger] x[i].op, y[i].op),
    ensures
        follow(o, a1, x) == follow(o, a2, y),
        forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i]).out == y[i].out,
{
    assert(c1.is_prefix_of(c1) && c2.is_prefix_of(c2)) by { assert(c1.take(c1.len() as int) =~= c1); assert(c2.take(c2.len() as int) =~= c2); }
    if a1.is_prefix_of(a2) {
        lemma_told_more(o, a1, a2, c1, c1, x);
        lemma_same_story(o, a2, c1, c2, x, y);
    } else {
        lemma_told_more(o, a2, a1, c2, c2, y);
        lemma_same_story(o, a1, c1, c2, x, y);
    }
}

} // verus!
