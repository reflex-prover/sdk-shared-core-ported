//! Every action keeps the property, with the invariants it needs.
use vstd::prelude::*;
use super::types::*;
use super::core::*;
use super::attempt::*;
use super::point::*;
use super::props::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub open spec fn up(a: Attempt) -> bool { !(a.core.phase is Over) }

pub open spec fn queue_ok(a: Attempt) -> bool {
    &&& a.seen <= a.arrived.len()
    &&& up(a) ==> a.core.queue == a.arrived.skip(a.seen as int)
}

pub open spec fn journal_ok(a: Attempt) -> bool {
    let c = a.core;
    &&& c.phase is Start ==> a.given.len() == 0 && a.arrived.len() == 0
    &&& c.phase is Start || c.phase is Loading ==> a.issued.len() == 0 && a.obs.len() == 0 && a.wait is None && c.replay == a.given && visible(c) == visible(fresh())
    &&& c.phase matches Phase::Loading(n) ==> n > 0
    &&& c.phase is Replay ==> (a.issued.len() < a.given.len() || (a.issued.len() == 0 && a.given.len() == 0)) && c.replay == a.given.skip(a.issued.len() as int)
    &&& c.phase is Live ==> a.given.len() <= a.issued.len() && c.replay.len() == 0
    &&& forall|i: int| 0 <= i < a.issued.len() && i < a.given.len() ==> (#[trigger] a.given[i]).cmd == Some(a.issued[i])
}

pub open spec fn sent_ok(o: Opts, a: Attempt) -> bool {
    &&& commands(a.sent) == a.issued.skip(if a.given.len() <= a.issued.len() { a.given.len() as int } else { a.issued.len() as int })
    &&& up(a) && !(a.core.phase is Live) ==> a.sent.len() == 0
    &&& up(a) ==> a.failed is None && a.broke is None
    &&& a.broke is Some ==> a.failed == Some(mismatch()) && a.sent == error(o, mismatch())
}

pub open spec fn names_ok(a: Attempt) -> bool {
    let c = a.core;
    &&& to_its_handle(a)
    &&& up(a) ==> {
        &&& c.next_handle >= 17 && c.next_cid >= 1
        &&& c.handles.dom().contains(1) && a.names.dom().contains(1) && a.names[1] == cancel_id()
        &&& forall|h: nat| #[trigger] c.handles.dom().contains(h) ==> a.names.dom().contains(h) && a.names[h] == c.handles[h]
        &&& forall|h: nat| #[trigger] a.names.dom().contains(h) ==> h < c.next_handle && (a.names[h] matches NoteId::Completion(i) ==> i < c.next_cid)
        &&& forall|h: nat, k: nat| #[trigger] a.names.dom().contains(h) && #[trigger] a.names.dom().contains(k) && a.names[h] is Completion && a.names[h] == a.names[k] ==> h == k
        &&& forall|i: int| 0 <= i < a.taken.len() && (#[trigger] a.taken[i]).handle != 1 ==> !c.handles.dom().contains(a.taken[i].handle)
        &&& forall|id: NoteId| #[trigger] c.ready.dom().contains(id) ==> c.ready[id].len() > 0 && (is_signal(id) || c.ready[id].len() == 1)
        &&& forall|i: int| 0 <= i < a.local.len() ==> ((#[trigger] a.local[i]).id matches NoteId::Completion(n) && n < c.next_cid)
    }
}

pub open spec fn ledger_ok(a: Attempt) -> bool {
    &&& forall|id: NoteId| #[trigger] in_order(a, id)
    &&& up(a) ==> forall|id: NoteId| #[trigger] kept(a, id)
}

/// The turns the program has taken at its await, and the await.
pub open spec fn pending(a: Attempt) -> (Fut, nat) { match a.wait { Some(w) => w, None => (Fut::First(seq![]), 0) } }

/// Where the attempt stands is where its story leads.
pub open spec fn story_ok(o: Opts, a: Attempt) -> bool {
    a.steady ==> {
        &&& all_told(o, a.arrived, a.issued, a.obs)
        &&& up(a) ==> {
            let p = follow(o, a.arrived, a.obs);
            let (f, n) = pending(a);
            let q = point_goes(o, p, a.arrived, f, n);
            &&& stands(a.core, q, a.arrived) && q.seen == a.seen && q.cmds == a.issued.len()
            &&& turns_ok(o, p, a.arrived, a.issued, f, n)
        }
    }
}

pub open spec fn inv(o: Opts, a: Attempt) -> bool {
    &&& queue_ok(a) && journal_ok(a) && sent_ok(o, a) && names_ok(a) && ledger_ok(a) && story_ok(o, a)
}

/// An await that is open has not settled, and the program was told so.
pub open spec fn open_ok(o: Opts, a: Attempt) -> bool {
    a.steady ==> told_no(a.meanwhile) && (up(a) ==> (a.wait matches Some((f, _)) ==> unsettled(o, a.core, f)))
}

pub proof fn lemma_good(o: Opts, a: Attempt)
    requires inv(o, a), open_ok(o, a),
    ensures good(o, a),
{
}

// ---------------------------------------------------------------
// Sequences of notifications
// ---------------------------------------------------------------

pub proof fn lemma_values_push(ns: Seq<Note>, n: Note, id: NoteId)
    ensures values(ns.push(n), id) == if n.id == id { values(ns, id).push(n.value) } else { values(ns, id) },
{
    assert(ns.push(n).drop_last() =~= ns);
}

pub proof fn lemma_values_prefix(a: Seq<Note>, b: Seq<Note>, id: NoteId)
    requires a.is_prefix_of(b),
    ensures values(a, id).is_prefix_of(values(b, id)),
    decreases b.len(),
{
    if a.len() == b.len() { assert(a =~= b); } else {
        assert(a.is_prefix_of(b.drop_last()));
        lemma_values_prefix(a, b.drop_last(), id);
    }
}

pub proof fn lemma_values_absent(ns: Seq<Note>, id: NoteId)
    requires forall|i: int| 0 <= i < ns.len() ==> (#[trigger] ns[i]).id != id,
    ensures values(ns, id).len() == 0,
    decreases ns.len(),
{
    if ns.len() > 0 {
        assert forall|i: int| 0 <= i < ns.drop_last().len() implies (#[trigger] ns.drop_last()[i]).id != id by { assert(ns.drop_last()[i] == ns[i]); }
        lemma_values_absent(ns.drop_last(), id);
    }
}

pub proof fn lemma_notes_push(ts: Seq<Taken>, t: Taken, id: NoteId)
    ensures values(notes(ts.push(t)), id) == if t.note.id == id { values(notes(ts), id).push(t.note.value) } else { values(notes(ts), id) },
{
    assert(ts.push(t).drop_last() =~= ts);
    lemma_values_push(notes(ts), t.note, id);
}

pub proof fn lemma_notes_at(ts: Seq<Taken>)
    ensures notes(ts).len() == ts.len(), forall|i: int| 0 <= i < ts.len() ==> #[trigger] notes(ts)[i] == ts[i].note,
    decreases ts.len(),
{
    if ts.len() > 0 { lemma_notes_at(ts.drop_last()); }
}

pub proof fn lemma_values_some(ns: Seq<Note>, id: NoteId) -> (i: int)
    requires values(ns, id).len() > 0,
    ensures 0 <= i < ns.len(), ns[i].id == id,
    decreases ns.len(),
{
    if ns.last().id == id { ns.len() - 1 } else { lemma_values_some(ns.drop_last(), id) }
}

pub proof fn lemma_commands_add(a: Seq<OutMsg>, b: Seq<OutMsg>)
    ensures commands(a + b) == commands(a) + commands(b),
    decreases b.len(),
{
    if b.len() == 0 { assert(a + b =~= a); assert(commands(a) + commands(b) =~= commands(a)); } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_commands_add(a, b.drop_last());
        assert(commands(a + b) =~= commands(a) + commands(b));
    }
}

/// One message.
pub proof fn lemma_commands_one(m: OutMsg)
    ensures commands(seq![m]) == match m { OutMsg::Cmd(u) => seq![u], _ => seq![] },
{
    reveal_with_fuel(commands, 2);
    assert(seq![m].drop_last() =~= seq![]);
    assert(Seq::<Cmd>::empty().push(m->Cmd_0) =~= seq![m->Cmd_0]);
}

pub proof fn lemma_with_handles(m: Map<nat, NoteId>, h: nat, cid: nat, n: nat)
    ensures
        forall|k: nat| #[trigger] with_handles(m, h, cid, n).dom().contains(k) <==> m.dom().contains(k) || h <= k < h + n,
        forall|k: nat| h <= k < h + n ==> #[trigger] with_handles(m, h, cid, n)[k] == NoteId::Completion((cid + (k - h)) as nat),
        forall|k: nat| !(h <= k < h + n) ==> #[trigger] with_handles(m, h, cid, n)[k] == m[k],
    decreases n,
{
    if n > 0 { lemma_with_handles(m, h, cid, (n - 1) as nat); }
}

} // verus!
