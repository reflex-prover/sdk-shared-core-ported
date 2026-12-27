//! Every action of an attempt keeps the invariants of `inv`.
use vstd::prelude::*;
use super::types::*;
use super::core::*;
use super::attempt::*;
use super::point::*;
use super::props::*;
use super::inv::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// The bookkeeping of a step that ends the attempt.
pub open spec fn finishes(a: Attempt, b: Attempt) -> bool {
    &&& b.core.phase is Over
    &&& b.given == a.given && b.arrived == a.arrived && b.seen == a.seen && b.issued == a.issued
    &&& b.local == a.local && b.names == a.names && b.taken == a.taken
}

pub proof fn lemma_finish(o: Opts, a: Attempt, b: Attempt, out: Seq<OutMsg>)
    requires
        inv(o, a), finishes(a, b), b.sent == a.sent + out, commands(out).len() == 0,
        up(a) ==> (b.broke is Some ==> a.sent.len() == 0 && out == error(o, mismatch()) && b.failed == Some(mismatch())),
        !up(a) ==> out.len() == 0 && b.broke == a.broke && b.failed == a.failed,
        b.steady ==> a.steady && (b.obs == a.obs || (up(a) && a.wait is None && b.obs.len() > 0 && b.obs.drop_last() == a.obs
            && b.obs.last() == (Obs { op: Op::Stop, out: Out::Stopped, turns: 0 }))),
    ensures inv(o, b),
{
    hide(all_told); hide(follow); hide(turns_ok);
    lemma_commands_add(a.sent, out);
    assert(commands(b.sent) =~= commands(a.sent));
    if up(a) && b.broke is Some { assert(a.sent + out =~= out); }
    if !up(a) { assert(a.sent + out =~= a.sent); }
    assert forall|id: NoteId| #[trigger] in_order(b, id) by { assert(in_order(a, id)); }
    if b.steady && b.obs != a.obs { lemma_finish_story(o, a, b); }
}

proof fn lemma_finish_story(o: Opts, a: Attempt, b: Attempt)
    requires story_ok(o, a), up(a), a.steady, a.wait is None, queue_ok(a), b.arrived == a.arrived, b.issued == a.issued,
        b.obs.len() > 0, b.obs.drop_last() == a.obs, b.obs.last() == (Obs { op: Op::Stop, out: Out::Stopped, turns: 0 }),
    ensures all_told(o, b.arrived, b.issued, b.obs),
{
    hide(all_told); hide(follow);
    let (f, n) = pending(a);
    assert(a.issued.is_prefix_of(a.issued)) by { assert(a.issued.take(a.issued.len() as int) =~= a.issued); }
    assert(a.arrived.is_prefix_of(a.arrived)) by { assert(a.arrived.take(a.arrived.len() as int) =~= a.arrived); }
    lemma_told_more(o, a.arrived, a.arrived, a.issued, a.issued, a.obs);
    lemma_obs_push(o, a, b, b.obs.last());
}

/// One more answer.
pub proof fn lemma_obs_push(o: Opts, a: Attempt, b: Attempt, x: Obs)
    requires all_told(o, a.arrived, a.issued, a.obs), a.arrived == b.arrived, a.issued.is_prefix_of(b.issued),
        b.obs.len() > 0, b.obs.drop_last() == a.obs, b.obs.last() == x,
        told(o, follow(o, a.arrived, a.obs), b.arrived, b.issued, x),
    ensures all_told(o, b.arrived, b.issued, b.obs),
        follow(o, b.arrived, b.obs) == point_step(o, follow(o, a.arrived, a.obs), b.arrived, x),
{
    assert(a.arrived.is_prefix_of(a.arrived)) by { assert(a.arrived.take(a.arrived.len() as int) =~= a.arrived); }
    lemma_told_more(o, a.arrived, a.arrived, a.issued, b.issued, a.obs);
    assert forall|i: int| 0 <= i < b.obs.len() implies told(o, follow(o, b.arrived, b.obs.take(i)), b.arrived, b.issued, #[trigger] b.obs[i]) by {
        if i < a.obs.len() {
            assert(b.obs.take(i) =~= a.obs.take(i)); assert(b.obs[i] == a.obs[i]);
        } else { assert(b.obs.take(i) =~= a.obs); }
    }
}

/// An act that is told what the point says, and leads where the point leads.
#[verifier::spinoff_prover]
pub proof fn lemma_story_push(o: Opts, a: Attempt, b: Attempt, x: Obs)
    requires story_ok(o, a), up(a), a.steady, a.wait is None, b.wait is None, b.arrived == a.arrived, b.obs == a.obs.push(x),
        a.issued.is_prefix_of(b.issued),
        told(o, here(a), a.arrived, b.issued, x),
        up(b) ==> point_step(o, here(a), a.arrived, x) == here(b) && b.seen <= b.arrived.len() && b.core.queue == b.arrived.skip(b.seen as int),
    ensures story_ok(o, b),
{
    hide(all_told); hide(follow); hide(told); hide(point_step);
    let p = follow(o, a.arrived, a.obs);
    let (f, n) = pending(a);
    assert(point_goes(o, p, a.arrived, f, 0) == p);
    assert(p == here(a));
    assert(b.obs.drop_last() =~= a.obs);
    lemma_obs_push(o, a, b, x);
    let (g, m) = pending(b);
    let r = follow(o, b.arrived, b.obs);
    assert(point_goes(o, r, b.arrived, g, 0) == r);
}

// ---------------------------------------------------------------
// Receiving
// ---------------------------------------------------------------

pub open spec fn same_history(a: Attempt, b: Attempt) -> bool {
    &&& b.issued == a.issued && b.local == a.local && b.names == a.names && b.taken == a.taken && b.obs == a.obs && b.seen == a.seen
}

pub proof fn lemma_receive(o: Opts, a: Attempt, m: InMsg)
    requires inv(o, a),
    ensures inv(o, advance(o, a, Event::Receive(m))),
{
    let e = Event::Receive(m);
    let c = a.core;
    let b = advance(o, a, e);
    if !up(a) || refused(c, m) is Some {
        let out = outputs(o, a, e);
        if up(a) { lemma_commands_one(out[0]); assert(out =~= seq![out[0]]); }
        lemma_finish(o, a, b, out);
    } else {
        assert(b.sent =~= a.sent);
        lemma_receive_history(o, a, m);
        lemma_receive_story(o, a, m);
    }
}

proof fn lemma_receive_history(o: Opts, a: Attempt, m: InMsg)
    requires inv(o, a), up(a), refused(a.core, m) is None,
    ensures ({
        let b = advance(o, a, Event::Receive(m));
        queue_ok(b) && journal_ok(b) && sent_ok(o, b) && names_ok(b) && ledger_ok(b)
    }),
{
    let b = advance(o, a, Event::Receive(m));
    let c = a.core;
    assert(b.sent =~= a.sent);
    assert(a.arrived.is_prefix_of(b.arrived)) by { assert(b.arrived.take(a.arrived.len() as int) =~= a.arrived); }
    assert(b.arrived.skip(a.seen as int) =~= match note_of(c, m) { Some(n) => c.queue.push(n), None => c.queue });
    assert(b.arrived.take(a.seen as int) =~= a.arrived.take(a.seen as int));
    if c.phase is Loading || c.phase is Start {
        assert(b.given.skip(0) =~= b.given);
        assert(b.issued.skip(0) =~= a.issued.skip(0));
        assert(visible(b.core) =~= visible(c));
    }
    assert forall|id: NoteId| #[trigger] in_order(b, id) by { assert(in_order(a, id)); lemma_values_prefix(a.arrived, b.arrived, id); }
    assert forall|id: NoteId| #[trigger] kept(b, id) by { assert(kept(a, id)); }
}

#[verifier::spinoff_prover]
proof fn lemma_receive_story(o: Opts, a: Attempt, m: InMsg)
    requires story_ok(o, a), queue_ok(a), up(a), refused(a.core, m) is None,
    ensures story_ok(o, advance(o, a, Event::Receive(m))),
{
    hide(all_told); hide(follow); hide(moves); hide(turn); hide(go);
    let b = advance(o, a, Event::Receive(m));
    let more = match note_of(a.core, m) { Some(n) => a.arrived.push(n), None => a.arrived };
    assert(b.arrived == more);
    assert(visible(b.core) =~= visible(a.core));
    assert(more.skip(a.seen as int) =~= match note_of(a.core, m) { Some(n) => a.core.queue.push(n), None => a.core.queue });
    if a.steady {
        assert(a.arrived.is_prefix_of(more)) by { assert(more.take(a.arrived.len() as int) =~= a.arrived); }
        assert(a.issued.is_prefix_of(a.issued)) by { assert(a.issued.take(a.issued.len() as int) =~= a.issued); }
        lemma_told_more(o, a.arrived, more, a.issued, a.issued, a.obs);
        let p = follow(o, a.arrived, a.obs);
        let (f, n) = pending(a);
        lemma_goes_more(o, p, a.arrived, more, a.issued, a.issued, f, n);
    }
}

// ---------------------------------------------------------------
// One turn at an await point
// ---------------------------------------------------------------

/// The attempt after one turn at `f` that keeps control.
pub open spec fn turned(o: Opts, a: Attempt, f: Fut) -> Attempt {
    let c = a.core;
    let t = turn(o, c, f);
    Attempt {
        core: go(o, c, f), wait: Some((f, turns_of(a) + 1)),
        seen: if t is Look { a.seen + 1 } else { a.seen },
        issued: match t { Turn::Kill(id) => a.issued.push(kill_cmd(c, id)), _ => a.issued },
        sent: a.sent + go_out(o, c, f), ..a
    }
}

pub proof fn lemma_turned(o: Opts, a: Attempt, f: Fut)
    requires inv(o, a), runs_code(a.core), moves(turn(o, a.core, f)), a.steady ==> a.wait is Some && a.wait->Some_0.0 == f,
    ensures inv(o, turned(o, a, f)), runs_code(turned(o, a, f).core),
{
    let t = turn(o, a.core, f);
    if t is Look { lemma_turned_look(o, a, f); } else if t is Learn { lemma_turned_learn(o, a, f); } else { lemma_turned_kill(o, a, f); }
    lemma_turned_story(o, a, f);
}

/// Where a steady attempt stands, as a point.
pub open spec fn here(a: Attempt) -> Point { Point { c: visible(a.core), seen: a.seen, cmds: a.issued.len() } }

#[verifier::spinoff_prover]
proof fn lemma_turned_story(o: Opts, a: Attempt, f: Fut)
    requires story_ok(o, a), up(a), runs_code(a.core), moves(turn(o, a.core, f)), a.steady ==> a.wait is Some && a.wait->Some_0.0 == f,
    ensures story_ok(o, turned(o, a, f)),
{
    hide(all_told); hide(follow); hide(turn); hide(go); hide(moves); hide(go_out);
    let b = turned(o, a, f);
    if a.steady {
        let n = turns_of(a);
        let arr = a.arrived;
        let p = follow(o, arr, a.obs);
        let q = point_goes(o, p, arr, f, n);
        assert(q == here(a));
        lemma_turn(o, a.core, q, arr, f);
        assert(arr.is_prefix_of(arr)) by { assert(arr.take(arr.len() as int) =~= arr); }
        lemma_turned_shape(o, a, f);
        lemma_told_more(o, arr, arr, a.issued, b.issued, a.obs);
        assert(point_goes(o, p, arr, f, n + 1) == point_go(o, q, arr, f));
        lemma_goes_more(o, p, arr, arr, a.issued, b.issued, f, n);
        assert forall|k: nat| k < n + 1 implies turn_ok(o, #[trigger] point_goes(o, p, arr, f, k), arr, b.issued, f) by {
            if k == n { lemma_kill_stands(o, a, f); }
        }
    }
}

proof fn lemma_kill_stands(o: Opts, a: Attempt, f: Fut)
    requires moves(turn(o, a.core, f)), turn(o, at(here(a), a.arrived), f) == turn(o, a.core, f),
    ensures turn_ok(o, here(a), a.arrived, turned(o, a, f).issued, f),
{
    if let Turn::Kill(id) = turn(o, a.core, f) {
        let u = kill_cmd(a.core, id);
        assert(verdict(o, a.core, cancel_ask(id), false) is None);
        assert(numbered(a.core.next_cid, 0) =~= Seq::<nat>::empty());
        lemma_stands(o, a.core, a.issued.len(), a.seen, cancel_ask(id), false, u);
        assert(turned(o, a, f).issued[a.issued.len() as int] == u);
    }
}

/// The journal's next command, or the one the call writes, stands for the call.
proof fn lemma_stands(o: Opts, c: Core, cmds: nat, seen: nat, ask: Ask, lax: bool, u: Cmd)
    requires runs_code(c), verdict(o, c, ask, lax) is None,
        c.phase is Replay ==> c.replay[0].cmd == Some(u),
        c.phase is Live ==> writes(c, ask, u) || (ask is Issue && u == wanted(c, ask, u)),
    ensures stands_for(o, Point { c: visible(c), seen, cmds }, ask, lax, u),
{
    let p = Point { c: visible(c), seen, cmds };
    assert(wanted(p.c, ask, u) == wanted(c, ask, u));
    if c.phase is Live { assert(wanted(c, ask, u).ty == u.ty); }
}

proof fn lemma_turned_shape(o: Opts, a: Attempt, f: Fut)
    ensures ({
        let b = turned(o, a, f);
        let t = turn(o, a.core, f);
        &&& a.issued.is_prefix_of(b.issued)
        &&& b.issued.len() == if t is Kill { a.issued.len() + 1 } else { a.issued.len() }
        &&& b.seen == if t is Look { a.seen + 1 } else { a.seen }
    }),
{
    let b = turned(o, a, f);
    assert(b.issued.take(a.issued.len() as int) =~= a.issued);
}

proof fn lemma_turned_learn(o: Opts, a: Attempt, f: Fut)
    requires inv(o, a), runs_code(a.core), turn(o, a.core, f) is Learn,
    ensures ({ let b = turned(o, a, f); queue_ok(b) && journal_ok(b) && sent_ok(o, b) && names_ok(b) && ledger_ok(b) }),
{
    let b = turned(o, a, f);
    assert(b.sent =~= a.sent);
    assert forall|id: NoteId| #[trigger] in_order(b, id) by { assert(in_order(a, id)); }
    assert forall|id: NoteId| #[trigger] kept(b, id) by { assert(kept(a, id)); }
}

proof fn lemma_turned_look(o: Opts, a: Attempt, f: Fut)
    requires inv(o, a), runs_code(a.core), turn(o, a.core, f) is Look,
    ensures ({ let b = turned(o, a, f); queue_ok(b) && journal_ok(b) && sent_ok(o, b) && names_ok(b) && ledger_ok(b) }),
{
    let b = turned(o, a, f);
    let n = a.core.queue[0];
    assert(b.sent =~= a.sent);
    assert(n == a.arrived[a.seen as int]);
    assert(a.arrived.skip(a.seen as int).drop_first() =~= a.arrived.skip(a.seen as int + 1));
    assert(a.arrived.take(a.seen as int + 1) =~= a.arrived.take(a.seen as int).push(n));
    assert forall|id: NoteId| #[trigger] in_order(b, id) by { assert(in_order(a, id)); }
    assert forall|id: NoteId| #[trigger] kept(b, id) by {
        assert(kept(a, id));
        let v = values(a.arrived.take(a.seen as int), id);
        lemma_values_push(a.arrived.take(a.seen as int), n, id);
        if n.id == id {
            if is_signal(id) {
                let left = if a.core.ready.dom().contains(id) { a.core.ready[id] } else { seq![] };
                assert((values(notes(a.taken), id) + left).push(n.value) =~= values(notes(a.taken), id) + left.push(n.value));
                assert(seq![].push(n.value) =~= seq![n.value]);
            } else {
                assert(v.push(n.value).take(1) =~= if v.len() == 0 { seq![n.value] } else { v.take(1) });
                assert(v.take(0) =~= seq![]);
            }
        }
    }
}

proof fn lemma_turned_kill(o: Opts, a: Attempt, f: Fut)
    requires inv(o, a), runs_code(a.core), turn(o, a.core, f) is Kill,
    ensures ({ let b = turned(o, a, f); queue_ok(b) && journal_ok(b) && sent_ok(o, b) && names_ok(b) && ledger_ok(b) }),
{
    let b = turned(o, a, f);
    let t = turn(o, a.core, f)->Kill_0;
    lemma_issue_journal(o, a, cancel_ask(t), kill_cmd(a.core, t), b);
    assert forall|id: NoteId| #[trigger] in_order(b, id) by { assert(in_order(a, id)); }
    assert forall|id: NoteId| #[trigger] kept(b, id) by { assert(kept(a, id)); }
}

/// The journal and what is sent, when a command is issued.
pub proof fn lemma_issue_journal(o: Opts, a: Attempt, ask: Ask, u: Cmd, b: Attempt)
    requires inv(o, a), runs_code(a.core), exists|lax: bool| verdict(o, a.core, ask, lax) is None,
        a.core.phase is Replay ==> a.core.replay[0].cmd == Some(u),
        b.given == a.given, b.arrived == a.arrived, b.issued == a.issued.push(u), b.sent == a.sent + issued_out(a.core, u),
        b.core.phase == popped(a.core).phase, b.core.replay == popped(a.core).replay, b.failed == a.failed, b.broke == a.broke,
    ensures journal_ok(b), sent_ok(o, b),
{
    let c = a.core;
    let out = issued_out(c, u);
    lemma_commands_add(a.sent, out);
    if c.phase is Live {
        lemma_commands_one(OutMsg::Cmd(u));
        assert(a.issued.push(u).skip(a.given.len() as int) =~= a.issued.skip(a.given.len() as int) + seq![u]);
    } else {
        assert(a.sent + out =~= a.sent);
        assert(c.replay[0] == a.given[a.issued.len() as int]);
        assert(a.given.skip(a.issued.len() as int).drop_first() =~= a.given.skip(a.issued.len() as int + 1));
        assert(a.issued.push(u).skip(a.issued.len() as int + 1) =~= seq![]);
        assert(a.issued.skip(a.issued.len() as int) =~= seq![]);
    }
}

// ---------------------------------------------------------------
// Calls
// ---------------------------------------------------------------

pub proof fn lemma_ask(o: Opts, a: Attempt, ask: Ask, lax: bool, used: Option<Cmd>)
    requires inv(o, a), can(o, a, Event::Ask { ask, lax, used }),
    ensures inv(o, advance(o, a, Event::Ask { ask, lax, used })),
{
    let e = Event::Ask { ask, lax, used };
    let c = a.core;
    let b = advance(o, a, e);
    match used {
        None => {
            let out = outputs(o, a, e);
            lemma_commands_one(out[0]);
            assert(out =~= seq![out[0]]);
            lemma_finish(o, a, b, out);
        },
        Some(u) => {
            assert(!diverges(o, a, e));
            if c.phase is Live { assert(outputs(o, a, e).last() == OutMsg::Cmd(u)); }
            assert(b.failed is None);
            lemma_issue_journal(o, a, ask, u, b);
            lemma_ask_names(o, a, ask, lax, u);
            lemma_ask_ledger(o, a, ask, lax, u);
            lemma_ask_story(o, a, ask, lax, u);
        },
    }
}

proof fn lemma_ask_names(o: Opts, a: Attempt, ask: Ask, lax: bool, u: Cmd)
    requires inv(o, a), can(o, a, Event::Ask { ask, lax, used: Some(u) }),
    ensures names_ok(advance(o, a, Event::Ask { ask, lax, used: Some(u) })),
{
    let c = a.core;
    let b = advance(o, a, Event::Ask { ask, lax, used: Some(u) });
    let n = result_count(ask);
    lemma_with_handles(c.handles, c.next_handle, c.next_cid, n);
    lemma_with_handles(a.names, c.next_handle, c.next_cid, n);
    lemma_used(o, c, ask, lax, u);
    lemma_names_grow(a, b, n, eager_ty(u.ty), u.payload->Some_0);
}

/// Only a state read is answered at once.
pub proof fn lemma_used(o: Opts, c: Core, ask: Ask, lax: bool, u: Cmd)
    requires runs_code(c), issuable(ask), answers(o, c, ask, lax, u),
    ensures type_fits(ask, u.ty), eager_ty(u.ty) ==> result_count(ask) == 1 && u.payload is Some, u.ty is Run ==> result_count(ask) == 1,
{
    if c.phase is Replay { assert(u == c.replay[0].cmd->Some_0); }
}

/// `n` new handles, and perhaps a value that is known at once for the first.
#[verifier::spinoff_prover]
proof fn lemma_names_grow(a: Attempt, b: Attempt, n: nat, at_once: bool, v: Value)
    requires names_ok(a), up(a), up(b), b.taken == a.taken,
        b.names == with_handles(a.names, a.core.next_handle, a.core.next_cid, n),
        b.core.handles == with_handles(a.core.handles, a.core.next_handle, a.core.next_cid, n),
        b.core.next_handle == a.core.next_handle + n, b.core.next_cid == a.core.next_cid + n,
        at_once ==> n >= 1,
        b.core.ready == if at_once { pushed(a.core.ready, NoteId::Completion(a.core.next_cid), v) } else { a.core.ready },
        b.local == if at_once { a.local.push(Note { id: NoteId::Completion(a.core.next_cid), value: v }) } else { a.local },
    ensures names_ok(b),
{
    let (c, d) = (a.core, b.core);
    lemma_with_handles(c.handles, c.next_handle, c.next_cid, n);
    lemma_with_handles(a.names, c.next_handle, c.next_cid, n);
    assert(to_its_handle(b)) by {
        assert forall|i: int| 0 <= i < b.taken.len() implies b.names.dom().contains((#[trigger] b.taken[i]).handle) && b.names[b.taken[i].handle] == b.taken[i].note.id by {
            assert(a.names.dom().contains(a.taken[i].handle));
        }
    }
    assert forall|h: nat| #[trigger] d.handles.dom().contains(h) implies b.names.dom().contains(h) && b.names[h] == d.handles[h] by {
        if !(c.next_handle <= h < c.next_handle + n) { assert(c.handles.dom().contains(h)); }
    }
    assert forall|h: nat| #[trigger] b.names.dom().contains(h) implies h < d.next_handle && (b.names[h] matches NoteId::Completion(i) ==> i < d.next_cid) by {
        if !(c.next_handle <= h < c.next_handle + n) { assert(a.names.dom().contains(h)); }
    }
    assert forall|h: nat, k: nat| #[trigger] b.names.dom().contains(h) && #[trigger] b.names.dom().contains(k) && b.names[h] is Completion && b.names[h] == b.names[k]
        implies h == k by {
        let (x, y) = (c.next_handle <= h < c.next_handle + n, c.next_handle <= k < c.next_handle + n);
        if !x { assert(a.names.dom().contains(h)); }
        if !y { assert(a.names.dom().contains(k)); }
    }
    assert forall|i: int| 0 <= i < b.taken.len() && (#[trigger] b.taken[i]).handle != 1 implies !d.handles.dom().contains(b.taken[i].handle) by {
        assert(a.names.dom().contains(a.taken[i].handle));
        assert(!c.handles.dom().contains(a.taken[i].handle));
    }
    assert forall|i: int| 0 <= i < b.local.len() implies ((#[trigger] b.local[i]).id matches NoteId::Completion(m) && m < d.next_cid) by {
        if i < a.local.len() { assert(b.local[i] == a.local[i]); }
    }
    assert(c.handles.dom().contains(1) && a.names.dom().contains(1));
}

proof fn lemma_ask_ledger(o: Opts, a: Attempt, ask: Ask, lax: bool, u: Cmd)
    requires inv(o, a), can(o, a, Event::Ask { ask, lax, used: Some(u) }),
    ensures queue_ok(advance(o, a, Event::Ask { ask, lax, used: Some(u) })), ledger_ok(advance(o, a, Event::Ask { ask, lax, used: Some(u) })),
{
    let c = a.core;
    let b = advance(o, a, Event::Ask { ask, lax, used: Some(u) });
    let mine = NoteId::Completion(c.next_cid);
    let n = Note { id: mine, value: u.payload->Some_0 };
    if eager_ty(u.ty) {
        lemma_values_absent(a.local, mine);
    }
    assert forall|id: NoteId| #[trigger] in_order(b, id) by {
        assert(in_order(a, id));
        if eager_ty(u.ty) { lemma_values_push(a.local, n, id); }
    }
    assert forall|id: NoteId| #[trigger] kept(b, id) by {
        assert(kept(a, id));
        if eager_ty(u.ty) {
            lemma_values_push(a.local, n, id);
            if id == mine {
                let before = values(a.arrived.take(a.seen as int), id);
                let took = values(notes(a.taken), id);
                assert(before.len() == 0 ==> !c.ready.dom().contains(id) && took.len() == 0) by {
                    assert(before.take(0) =~= seq![]);
                    assert(values(a.local, id).len() == 0);
                    if c.ready.dom().contains(id) { assert(c.ready[id].len() > 0); }
                }
                assert(values(b.local, id) =~= seq![n.value]);
                assert(seq![n.value].take(1) =~= seq![n.value]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ask_story(o: Opts, a: Attempt, ask: Ask, lax: bool, u: Cmd)
    requires story_ok(o, a), up(a), queue_ok(a), can(o, a, Event::Ask { ask, lax, used: Some(u) }),
    ensures story_ok(o, advance(o, a, Event::Ask { ask, lax, used: Some(u) })),
{
    hide(all_told); hide(follow); hide(verdict); hide(writes); hide(story_ok);
    let c = a.core;
    let b = advance(o, a, Event::Ask { ask, lax, used: Some(u) });
    if b.steady {
        let x = Obs { op: Op::Ask(ask, lax), out: Out::Answer(u, c.next_handle), turns: 0 };
        assert(b.issued.take(a.issued.len() as int) =~= a.issued);
        assert(visible(b.core) =~= visible(issued(o, visible(c), ask, u)));
        assert(answers(o, c, ask, lax, u));
        lemma_stands(o, c, a.issued.len(), a.seen, ask, lax, u);
        lemma_story_push(o, a, b, x);
    } else { reveal(story_ok); }
}

/// A step that touches neither the journal nor the deliveries.
pub open spec fn quiet(a: Attempt, b: Attempt) -> bool {
    &&& b.given == a.given && b.arrived == a.arrived && b.issued == a.issued && b.local == a.local && b.taken == a.taken && b.seen == a.seen
    &&& b.core.ready == a.core.ready && b.core.queue == a.core.queue && b.core.replay == a.core.replay && b.core.phase == a.core.phase
}

pub proof fn lemma_quiet(o: Opts, a: Attempt, b: Attempt, out: Seq<OutMsg>)
    requires inv(o, a), runs_code(a.core), quiet(a, b), b.sent == a.sent + out, commands(out).len() == 0, a.core.phase is Replay ==> out.len() == 0,
        b.failed is None && b.broke is None,
    ensures queue_ok(b), journal_ok(b), sent_ok(o, b), ledger_ok(b),
{
    lemma_commands_add(a.sent, out);
    assert(commands(b.sent) =~= commands(a.sent));
    if out.len() == 0 { assert(b.sent =~= a.sent); }
    assert forall|id: NoteId| #[trigger] in_order(b, id) by { assert(in_order(a, id)); }
    assert forall|id: NoteId| #[trigger] kept(b, id) by { assert(kept(a, id)); }
}

pub proof fn lemma_listen(o: Opts, a: Attempt, name: Option<Bytes>)
    requires inv(o, a), can(o, a, Event::Listen(name)),
    ensures inv(o, advance(o, a, Event::Listen(name))),
{
    let b = advance(o, a, Event::Listen(name));
    lemma_quiet(o, a, b, seq![]);
    assert(names_ok(b));
    lemma_listen_story(o, a, name);
}

#[verifier::spinoff_prover]
proof fn lemma_listen_story(o: Opts, a: Attempt, name: Option<Bytes>)
    requires story_ok(o, a), up(a), queue_ok(a), can(o, a, Event::Listen(name)),
    ensures story_ok(o, advance(o, a, Event::Listen(name))),
{
    hide(all_told); hide(follow); hide(story_ok);
    let b = advance(o, a, Event::Listen(name));
    if b.steady {
        assert(b.issued.take(a.issued.len() as int) =~= a.issued);
        assert(visible(b.core) =~= visible(listen(visible(a.core), name)));
        lemma_story_push(o, a, b, b.obs.last());
    } else { reveal(story_ok); }
}

pub proof fn lemma_peek(o: Opts, a: Attempt, h: nat)
    requires inv(o, a), can(o, a, Event::Peek(h)),
    ensures inv(o, advance(o, a, Event::Peek(h))),
{
    let b = advance(o, a, Event::Peek(h));
    lemma_quiet(o, a, b, seq![]);
    lemma_peek_story(o, a, h);
}

#[verifier::spinoff_prover]
proof fn lemma_peek_story(o: Opts, a: Attempt, h: nat)
    requires story_ok(o, a), up(a), queue_ok(a), can(o, a, Event::Peek(h)),
    ensures story_ok(o, advance(o, a, Event::Peek(h))),
{
    hide(all_told); hide(follow); hide(story_ok); hide(settles);
    let b = advance(o, a, Event::Peek(h));
    if b.steady && a.wait is None {
        assert(b.issued.take(a.issued.len() as int) =~= a.issued);
        lemma_story_push(o, a, b, b.obs.last());
    } else { reveal(story_ok); }
}

/// An open await that a handle would settle: the handle is not completed.
pub proof fn lemma_told_no(o: Opts, a: Attempt, h: nat)
    requires open_ok(o, a), up(a), a.steady, a.wait is Some, settles(a.wait->Some_0.0, h),
    ensures offer(o, a.core, h) is None,
{
    let f = a.wait->Some_0.0;
    if eval(a.core, f) is Pending { assert(state_of(a.core, h) is Pending); }
}

/// A single handle settles the await of itself.
pub proof fn lemma_settles_one(h: nat)
    ensures settles(Fut::One(h), h),
{
}

/// What settles a child settles a race.
pub proof fn lemma_settles_race(f: Fut, i: int, h: nat)
    requires f is First || f is Unknown, 0 <= i < children(f).len(), settles(children(f)[i], h),
    ensures settles(f, h),
{
    let fs = children(f);
    assert forall|c: Core| #[trigger] eval(c, f) is Pending implies state_of(c, h) is Pending by {
        lemma_evals(c, fs);
        assert(evals(c, fs)[i] is Pending);
        assert(eval(c, fs[i]) is Pending);
    }
}

/// One of two handles that are both awaited settles nothing: the await goes on waiting for the other.
pub proof fn lemma_settles_not_all(h: nat, k: nat)
    requires h != k,
    ensures !settles(Fut::All(seq![Fut::One(h), Fut::One(k)]), h),
{
    let f = Fut::All(seq![Fut::One(h), Fut::One(k)]);
    let c = Core { handles: Map::empty().insert(h, NoteId::Completion(1)), ready: Map::empty().insert(NoteId::Completion(1), seq![Value::Void]), ..fresh() };
    let fs = children(f);
    lemma_evals(c, fs);
    assert(eval(c, fs[1]) is Pending);
    assert(evals(c, fs)[1] is Pending);
    assert(eval(c, f) is Pending);
    assert(state_of(c, h) is Done);
}

/// The stream, the runs and the ephemeral reads: nothing the program was told by an await.
pub proof fn lemma_aside(o: Opts, a: Attempt, e: Event)
    requires inv(o, a), can(o, a, e),
        e is CloseInput || e is Propose || e is Raise || e is Read || e is TakeRead || e is Stop,
    ensures inv(o, advance(o, a, e)),
{
    let b = advance(o, a, e);
    let out = outputs(o, a, e);
    if out.len() > 0 { lemma_commands_one(out[0]); assert(out =~= seq![out[0]]); }
    if b.core.phase is Over {
        if e is Stop && b.obs != a.obs { assert(b.obs.drop_last() =~= a.obs); }
        lemma_finish(o, a, b, out);
    } else {
        lemma_aside_up(o, a, e);
    }
}

proof fn lemma_aside_up(o: Opts, a: Attempt, e: Event)
    requires inv(o, a), can(o, a, e), e is CloseInput || e is Propose || e is Read || e is TakeRead,
        !(advance(o, a, e).core.phase is Over),
    ensures inv(o, advance(o, a, e)),
{
    let b = advance(o, a, e);
    let out = outputs(o, a, e);
    if out.len() > 0 { lemma_commands_one(out[0]); assert(out =~= seq![out[0]]); }
    lemma_quiet(o, a, b, out);
    assert(visible(b.core) =~= visible(a.core));
}

// ---------------------------------------------------------------
// Taking a delivery
// ---------------------------------------------------------------

/// What `b` took: the oldest delivery for the handle `h`.
pub open spec fn takes(a: Attempt, b: Attempt, h: nat) -> bool {
    &&& b.taken == a.taken.push(delivery(a.core, h))
    &&& b.given == a.given && b.arrived == a.arrived && b.issued == a.issued && b.local == a.local && b.seen == a.seen && b.names == a.names
    &&& b.core.ready == take(a.core, h).ready && b.core.handles == take(a.core, h).handles
    &&& b.core.next_handle == a.core.next_handle && b.core.next_cid == a.core.next_cid && b.core.queue == a.core.queue && b.core.phase == a.core.phase
}

pub proof fn lemma_takes(o: Opts, a: Attempt, b: Attempt, h: nat)
    requires inv(o, a), runs_code(a.core), !(state_of(a.core, h) is Pending), takes(a, b, h),
    ensures names_ok(b), ledger_ok(b),
{
    lemma_takes_ledger(o, a, b, h);
    let c = a.core;
    let id = c.handles[h];
    assert(c.ready.dom().contains(id));
    assert(a.names.dom().contains(h) && a.names[h] == id);
}

/// Nothing was taken before for a completion whose handle is still there.
proof fn lemma_untaken(o: Opts, a: Attempt, h: nat)
    requires inv(o, a), runs_code(a.core), a.core.handles.dom().contains(h), !is_signal(a.core.handles[h]),
    ensures values(notes(a.taken), a.core.handles[h]).len() == 0,
{
    let id = a.core.handles[h];
    lemma_notes_at(a.taken);
    assert forall|i: int| 0 <= i < notes(a.taken).len() implies (#[trigger] notes(a.taken)[i]).id != id by {
        let t = a.taken[i];
        if t.note.id == id {
            assert(a.names.dom().contains(t.handle) && a.names[t.handle] == id);
            assert(a.names.dom().contains(h) && a.names[h] == id);
            assert(t.handle == h);
            assert(h != 1);
        }
    }
    lemma_values_absent(notes(a.taken), id);
}

proof fn lemma_takes_ledger(o: Opts, a: Attempt, b: Attempt, h: nat)
    requires inv(o, a), runs_code(a.core), !(state_of(a.core, h) is Pending), takes(a, b, h),
    ensures ledger_ok(b),
{
    let c = a.core;
    let mine = c.handles[h];
    let t = delivery(c, h);
    let v = c.ready[mine][0];
    assert(c.ready.dom().contains(mine) && c.ready[mine].len() > 0);
    if !is_signal(mine) { lemma_untaken(o, a, h); }
    assert(a.arrived.take(a.seen as int).is_prefix_of(a.arrived));
    assert forall|id: NoteId| in_order(b, id) && kept(b, id) by {
        assert(in_order(a, id) && kept(a, id));
        lemma_notes_push(a.taken, t, id);
        lemma_values_prefix(a.arrived.take(a.seen as int), a.arrived, id);
        if id == mine {
            let old = values(notes(a.taken), id);
            let left = c.ready[mine];
            let before = values(a.arrived.take(a.seen as int), id);
            let all = values(a.arrived, id);
            if is_signal(id) {
                let rest = if left.len() == 1 { seq![] } else { left.drop_first() };
                assert(old + left =~= old.push(v) + rest);
                assert(old.push(v) =~= all.take(old.len() as int + 1)) by {
                    assert forall|i: int| 0 <= i < old.len() + 1 implies #[trigger] old.push(v)[i] == all[i] by {
                        assert((old + left)[i] == before[i] && before[i] == all[i]);
                    }
                }
            } else {
                assert(old.push(v) =~= seq![v]);
                assert(left =~= seq![v]);
                let known = values(a.local, id);
                if known.len() == 0 {
                    if before.len() == 0 { assert(before.take(0) =~= seq![]); }
                    assert(before.take(1)[0] == before[0] && before[0] == all[0]);
                    assert(seq![v] =~= all.take(1));
                }
                if all.len() == 0 {
                    assert(before.len() == 0);
                    if known.len() == 0 { assert(known.take(0) =~= seq![]); }
                    assert(known.take(1)[0] == known[0]);
                    assert(seq![v] =~= known.take(1));
                }
            }
        }
    }
    assert forall|id: NoteId| #[trigger] in_order(b, id) by {}
    assert forall|id: NoteId| #[trigger] kept(b, id) by {}
}

pub proof fn lemma_take(o: Opts, a: Attempt, h: nat)
    requires inv(o, a), open_ok(o, a), can(o, a, Event::Take(h)),
    ensures inv(o, advance(o, a, Event::Take(h))),
{
    let e = Event::Take(h);
    let c = a.core;
    let b = advance(o, a, e);
    let out = outputs(o, a, e);
    if offer(o, c, h) is Some && take_fails(o, c, h) {
        lemma_commands_one(out[0]);
        assert(out =~= seq![out[0]]);
        lemma_finish(o, a, b, out);
    } else {
        assert(b.sent =~= a.sent);
        if offer(o, c, h) is Some { lemma_takes(o, a, b, h); } else { lemma_quiet(o, a, b, seq![]); }
        lemma_take_story(o, a, h);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_take_story(o: Opts, a: Attempt, h: nat)
    requires story_ok(o, a), open_ok(o, a), up(a), queue_ok(a), can(o, a, Event::Take(h)), offer(o, a.core, h) is Some ==> !take_fails(o, a.core, h),
    ensures story_ok(o, advance(o, a, Event::Take(h))),
{
    hide(all_told); hide(follow); hide(story_ok); hide(settles);
    let c = a.core;
    let b = advance(o, a, Event::Take(h));
    if b.steady && a.wait is Some {
        lemma_told_no(o, a, h);
        reveal(story_ok);
    } else if b.steady {
        assert(b.issued.take(a.issued.len() as int) =~= a.issued);
        assert(visible(took(o, c, h)) =~= visible(took(o, visible(c), h)));
        lemma_story_push(o, a, b, b.obs.last());
    } else { reveal(story_ok); }
}

// ---------------------------------------------------------------
// An await
// ---------------------------------------------------------------

/// The attempt after `n` turns at `f`.
pub open spec fn walked(o: Opts, a: Attempt, f: Fut, n: nat) -> Attempt
    decreases n,
{
    if n == 0 { Attempt { wait: Some((f, turns_of(a))), steady: a.steady && (a.wait matches Some((g, _)) ==> g == f), ..a } }
    else { turned(o, walked(o, a, f, (n - 1) as nat), f) }
}

pub proof fn lemma_walked(o: Opts, a: Attempt, f: Fut, n: nat)
    requires inv(o, a), runs_code(a.core), keeps(o, a.core, f, n),
    ensures ({
        let b = walked(o, a, f, n);
        &&& inv(o, b) && runs_code(b.core)
        &&& b.core == goes(o, a.core, f, n)
        &&& b.issued == a.issued + killed(o, a.core, f, n)
        &&& b.sent == a.sent + goes_out(o, a.core, f, n)
        &&& b.wait == Some((f, turns_of(a) + n))
        &&& b.steady == (a.steady && (a.wait matches Some((g, _)) ==> g == f))
        &&& b == (Attempt { core: b.core, issued: b.issued, sent: b.sent, wait: b.wait, seen: b.seen, steady: b.steady, ..a })
    }),
    decreases n,
{
    if n == 0 {
        let b = walked(o, a, f, 0);
        assert(a.issued + killed(o, a.core, f, 0) =~= a.issued);
        assert(a.sent + goes_out(o, a.core, f, 0) =~= a.sent);
        assert forall|id: NoteId| #[trigger] in_order(b, id) by { assert(in_order(a, id)); }
        assert forall|id: NoteId| #[trigger] kept(b, id) by { assert(kept(a, id)); }
        assert(story_ok(o, b));
    } else {
        let m = (n - 1) as nat;
        lemma_walked(o, a, f, m);
        let w = walked(o, a, f, m);
        assert(moves(turn(o, goes(o, a.core, f, m), f)));
        lemma_turned(o, w, f);
        let b = walked(o, a, f, n);
        assert(b.issued =~= a.issued + killed(o, a.core, f, n));
        assert(b.sent =~= a.sent + goes_out(o, a.core, f, n));
    }
}

/// The call leaves the attempt as its turns do, but for how the await returns.
#[verifier::spinoff_prover]
proof fn lemma_poll_end(o: Opts, a: Attempt, f: Fut, turns: nat, end: End)
    requires inv(o, a), can(o, a, Event::Poll { f, turns, end }),
    ensures ({
        let b = advance(o, a, Event::Poll { f, turns, end });
        let w = walked(o, a, f, turns);
        &&& inv(o, w) && runs_code(w.core) && w.core == goes(o, a.core, f, turns)
        &&& b == (Attempt { core: ended(w.core, end), obs: match end {
                    End::Ready => w.obs.push(Obs { op: Op::Await(f), out: Out::Ready, turns: turns_of(w) }),
                    End::Cancelled => w.obs.push(Obs { op: Op::Await(f), out: Out::Cancelled, turns: turns_of(w) }),
                    _ => w.obs,
                }, sent: w.sent + ended_out(o, end), failed: b.failed, broke: b.broke,
                taken: if end is Cancelled { w.taken.push(delivery(w.core, cancel_handle())) } else { w.taken }, wait: b.wait, ..w })
    }),
{
    hide(inv); hide(can); hide(turn); hide(diverges);
    let b = advance(o, a, Event::Poll { f, turns, end });
    let w = walked(o, a, f, turns);
    assert(runs_code(a.core) && keeps(o, a.core, f, turns)) by { reveal(can); }
    lemma_walked(o, a, f, turns);
    lemma_walk_seen(o, a, f, turns);
    assert(b.sent =~= w.sent + ended_out(o, end));
}

/// The await ends the attempt.
#[verifier::spinoff_prover]
proof fn lemma_poll_over(o: Opts, a: Attempt, f: Fut, turns: nat, end: End)
    requires inv(o, a), can(o, a, Event::Poll { f, turns, end }), end is Suspend || end is Fail,
    ensures inv(o, advance(o, a, Event::Poll { f, turns, end })),
{
    let e = Event::Poll { f, turns, end };
    let b = advance(o, a, e);
    let w = walked(o, a, f, turns);
    let out = ended_out(o, end);
    lemma_poll_end(o, a, f, turns, end);
    lemma_commands_one(out[0]);
    assert(out =~= seq![out[0]]);
    assert(outputs(o, a, e).last() == out[0]);
    if diverges(o, a, e) { assert(w.core.phase is Replay); }
    lemma_finish(o, w, b, out);
}

/// It is told a cancellation.
#[verifier::spinoff_prover]
proof fn lemma_poll_cancelled(o: Opts, a: Attempt, f: Fut, turns: nat)
    requires inv(o, a), can(o, a, Event::Poll { f, turns, end: End::Cancelled }),
    ensures inv(o, advance(o, a, Event::Poll { f, turns, end: End::Cancelled })),
{
    hide(all_told); hide(follow);
    let e = Event::Poll { f, turns, end: End::Cancelled };
    let b = advance(o, a, e);
    let w = walked(o, a, f, turns);
    lemma_poll_end(o, a, f, turns, End::Cancelled);
    lemma_goes_quiet(o, a.core, f, turns);
    assert(outputs(o, a, e) =~= goes_out(o, a.core, f, turns));
    assert(b.sent =~= w.sent);
    lemma_takes(o, w, b, cancel_handle());
    lemma_quiet_out(o, w, b);
    lemma_poll_told(o, w, b, f, End::Cancelled);
}

/// It has settled, or it sends the program away: everything but the story.
#[verifier::spinoff_prover]
proof fn lemma_poll_back(o: Opts, a: Attempt, f: Fut, turns: nat, end: End)
    requires inv(o, a), can(o, a, Event::Poll { f, turns, end }), !(end is Suspend) && !(end is Fail) && !(end is Cancelled),
    ensures ({
        let b = advance(o, a, Event::Poll { f, turns, end });
        queue_ok(b) && journal_ok(b) && sent_ok(o, b) && names_ok(b) && ledger_ok(b)
    }),
{
    hide(story_ok);
    let e = Event::Poll { f, turns, end };
    let b = advance(o, a, e);
    let w = walked(o, a, f, turns);
    let out = ended_out(o, end);
    lemma_poll_end(o, a, f, turns, end);
    if out.len() > 0 { lemma_commands_one(out[0]); assert(out =~= seq![out[0]]); assert(outputs(o, a, e).last() == out[0]); }
    else { lemma_goes_quiet(o, a.core, f, turns); assert(outputs(o, a, e) =~= goes_out(o, a.core, f, turns)); }
    lemma_quiet(o, w, b, out);
}

/// The story. It stays open, but for an ephemeral answer that comes before an await which had settled was looked at (`left_open`).
#[verifier::spinoff_prover]
proof fn lemma_poll_story(o: Opts, a: Attempt, f: Fut, turns: nat, end: End)
    requires inv(o, a), can(o, a, Event::Poll { f, turns, end }), !(end is Suspend) && !(end is Fail) && !(end is Cancelled),
    ensures story_ok(o, advance(o, a, Event::Poll { f, turns, end })),
{
    hide(all_told); hide(follow); hide(names_ok); hide(ledger_ok); hide(journal_ok); hide(sent_ok); hide(outputs); hide(diverges);
    let b = advance(o, a, Event::Poll { f, turns, end });
    let w = walked(o, a, f, turns);
    lemma_poll_end(o, a, f, turns, end);
    lemma_walked(o, a, f, turns);
    if end is Ready { lemma_poll_told(o, w, b, f, end); } else {
        assert(visible(b.core) =~= visible(w.core));
        if b.steady && b.wait is None {
            assert(turns == 0 && turns_of(a) == 0);
            let p = follow(o, a.arrived, a.obs);
            assert(point_goes(o, p, a.arrived, f, 0) == p);
            assert(point_goes(o, p, a.arrived, pending(b).0, 0) == p);
        }
    }
}

/// How the await returns, after its turns.
pub proof fn lemma_poll(o: Opts, a: Attempt, f: Fut, turns: nat, end: End)
    requires inv(o, a), can(o, a, Event::Poll { f, turns, end }),
    ensures inv(o, advance(o, a, Event::Poll { f, turns, end })),
{
    if end is Suspend || end is Fail { lemma_poll_over(o, a, f, turns, end); }
    else if end is Cancelled { lemma_poll_cancelled(o, a, f, turns); }
    else { lemma_poll_back(o, a, f, turns, end); lemma_poll_story(o, a, f, turns, end); }
}

/// Turns send commands only.
proof fn lemma_goes_quiet(o: Opts, c: Core, f: Fut, n: nat)
    ensures forall|i: int| 0 <= i < goes_out(o, c, f, n).len() ==> #[trigger] goes_out(o, c, f, n)[i] is Cmd,
    decreases n,
{
    if n > 0 { lemma_goes_quiet(o, c, f, (n - 1) as nat); }
}

proof fn lemma_walk_seen(o: Opts, a: Attempt, f: Fut, n: nat)
    requires keeps(o, a.core, f, n),
    ensures walked(o, a, f, n).core == goes(o, a.core, f, n),
        walked(o, a, f, n).seen + goes(o, a.core, f, n).queue.len() == a.seen + a.core.queue.len(),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_walk_seen(o, a, f, m);
        assert(moves(turn(o, goes(o, a.core, f, m), f)));
    }
}

/// The journal of a step that sends nothing.
proof fn lemma_quiet_out(o: Opts, a: Attempt, b: Attempt)
    requires inv(o, a), runs_code(a.core), b.given == a.given, b.arrived == a.arrived, b.issued == a.issued, b.seen == a.seen, b.sent == a.sent,
        b.core.queue == a.core.queue, b.core.replay == a.core.replay, b.core.phase == a.core.phase, b.failed is None, b.broke is None,
    ensures queue_ok(b), journal_ok(b), sent_ok(o, b),
{
}

#[verifier::spinoff_prover]
proof fn lemma_poll_told(o: Opts, w: Attempt, b: Attempt, f: Fut, end: End)
    requires story_ok(o, w), up(w), queue_ok(w), w.wait is Some, w.steady ==> w.wait->Some_0.0 == f,
        (end is Ready && turn(o, w.core, f) is Ready && b.core == w.core)
            || (end is Cancelled && turn(o, w.core, f) is Cancelled && b.core == take(w.core, cancel_handle())),
        b.arrived == w.arrived, b.issued == w.issued, b.seen == w.seen, b.steady == w.steady, b.wait is None,
        b.obs == w.obs.push(Obs { op: Op::Await(f), out: if end is Ready { Out::Ready } else { Out::Cancelled }, turns: turns_of(w) }),
    ensures story_ok(o, b),
{
    hide(all_told); hide(follow);
    if w.steady {
        let arr = w.arrived;
        let p = follow(o, arr, w.obs);
        let n = turns_of(w);
        let q = point_goes(o, p, arr, f, n);
        assert(q == here(w));
        lemma_turn(o, w.core, q, arr, f);
        let x = b.obs.last();
        assert(b.obs.drop_last() =~= w.obs);
        assert(w.issued.is_prefix_of(b.issued)) by { assert(b.issued.take(w.issued.len() as int) =~= w.issued); }
        assert(arr.is_prefix_of(arr)) by { assert(arr.take(arr.len() as int) =~= arr); }
        lemma_told_more(o, arr, arr, w.issued, w.issued, w.obs);
        assert(told(o, p, arr, b.issued, x));
        lemma_obs_push(o, w, b, x);
        assert(visible(b.core) =~= point_step(o, p, arr, x).c);
        let r = follow(o, b.arrived, b.obs);
        let (g, m) = pending(b);
        assert(point_goes(o, r, b.arrived, g, 0) == r);
    }
}

// ---------------------------------------------------------------
// Every action
// ---------------------------------------------------------------

pub proof fn lemma_new(o: Opts, no: nat)
    ensures inv(o, new_attempt(no)), open_ok(o, new_attempt(no)),
{
    let a = new_attempt(no);
    assert(a.arrived.skip(0) =~= a.arrived);
    assert(a.issued.skip(0) =~= seq![]);
    assert(a.arrived.take(0) =~= seq![]);
    assert forall|id: NoteId| #[trigger] in_order(a, id) by {}
    assert forall|id: NoteId| #[trigger] kept(a, id) by { assert(Seq::<Value>::empty().take(0) =~= seq![]); assert(Seq::<Value>::empty() + seq![] =~= seq![]); }
    assert(follow(o, a.arrived, a.obs) == origin());
}

/// An await stays open only while it has not settled, and what is asked about it is answered no.
#[verifier::spinoff_prover]
proof fn lemma_open(o: Opts, a: Attempt, e: Event)
    requires open_ok(o, a), can(o, a, e),
    ensures open_ok(o, advance(o, a, e)),
{
    hide(settles); hide(describes); hide(hint_ok); hide(goes_out); hide(killed); hide(verdict);
    let c = a.core;
    let b = advance(o, a, e);
    if b.steady {
        if aside(a, e) { lemma_told_no(o, a, match e { Event::Peek(h) => h, Event::Take(h) => h, _ => 0 }); }
        if up(b) && b.wait is Some {
            let f = b.wait->Some_0.0;
            if let Event::Poll { turns, end, .. } = e {
                let m = goes(o, c, f, turns);
                assert(end is Read ==> turns == 0);
                assert(unsettled(o, m, f));
                lemma_eval_same(m, b.core, f);
            } else {
                lemma_eval_same(c, b.core, f);
            }
        }
    }
}

pub proof fn lemma_step(o: Opts, a: Attempt, e: Event)
    requires inv(o, a), open_ok(o, a), can(o, a, e),
    ensures inv(o, advance(o, a, e)), open_ok(o, advance(o, a, e)),
{
    lemma_open(o, a, e);
    match e {
        Event::Receive(m) => lemma_receive(o, a, m),
        Event::Ask { ask, lax, used } => lemma_ask(o, a, ask, lax, used),
        Event::Listen(name) => lemma_listen(o, a, name),
        Event::Poll { f, turns, end } => lemma_poll(o, a, f, turns, end),
        Event::Take(h) => lemma_take(o, a, h),
        Event::Peek(h) => lemma_peek(o, a, h),
        _ => lemma_aside(o, a, e),
    }
}

} // verus!
