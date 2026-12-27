//! The property of an attempt, over its history (docs/ghost-log/restate/property-map.md).
use vstd::prelude::*;
use super::types::*;
use super::core::*;
use super::attempt::*;
use super::point::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// The results in `ns` that carry `id`, in order.
pub open spec fn values(ns: Seq<Note>, id: NoteId) -> Seq<Value>
    decreases ns.len(),
{
    if ns.len() == 0 { seq![] } else {
        let r = values(ns.drop_last(), id);
        if ns.last().id == id { r.push(ns.last().value) } else { r }
    }
}

pub open spec fn notes(ts: Seq<Taken>) -> Seq<Note>
    decreases ts.len(),
{
    if ts.len() == 0 { seq![] } else { notes(ts.drop_last()).push(ts.last().note) }
}

/// The commands among what was sent.
pub open spec fn commands(out: Seq<OutMsg>) -> Seq<Cmd>
    decreases out.len(),
{
    if out.len() == 0 { seq![] } else {
        let r = commands(out.drop_last());
        match out.last() { OutMsg::Cmd(u) => r.push(u), _ => r }
    }
}

// ---------------------------------------------------------------
// R1: exactly once, to its handle, in journal order
// ---------------------------------------------------------------

/// What the program took for `id` is, in order and each once, what the runtime sent for it. A completion id has one
/// result: the first that arrived, or the value the attempt knew when the state was read.
pub open spec fn in_order(a: Attempt, id: NoteId) -> bool {
    let took = values(notes(a.taken), id);
    if is_signal(id) { took.is_prefix_of(values(a.arrived, id)) } else {
        &&& took.len() <= 1
        &&& values(a.local, id).len() == 0 ==> took.is_prefix_of(values(a.arrived, id))
        &&& values(a.arrived, id).len() == 0 ==> took.is_prefix_of(values(a.local, id))
    }
}

/// Each delivery went to a handle made for its id, and no handle but the cancel handle was served twice.
pub open spec fn to_its_handle(a: Attempt) -> bool {
    &&& forall|i: int| 0 <= i < a.taken.len() ==> a.names.dom().contains((#[trigger] a.taken[i]).handle) && a.names[a.taken[i].handle] == a.taken[i].note.id
    &&& forall|i: int, j: int| 0 <= i < j < a.taken.len() && (#[trigger] a.taken[i]).handle == (#[trigger] a.taken[j]).handle ==> a.taken[i].handle == cancel_handle()
}

/// While the attempt runs, nothing before the await point is lost: what no one has taken can still be taken.
pub open spec fn kept(a: Attempt, id: NoteId) -> bool {
    let before = values(a.arrived.take(a.seen as int), id);
    let took = values(notes(a.taken), id);
    let left = if a.core.ready.dom().contains(id) { a.core.ready[id] } else { seq![] };
    if is_signal(id) { took + left == before } else {
        &&& values(a.local, id).len() == 0 ==> (if took.len() == 0 { left } else { took }) == before.take(if before.len() == 0 { 0 } else { 1 })
        &&& before.len() == 0 ==> (if took.len() == 0 { left } else { took }) == values(a.local, id).take(if values(a.local, id).len() == 0 { 0 } else { 1 })
    }
}

pub open spec fn r1(a: Attempt) -> bool {
    &&& forall|id: NoteId| #[trigger] in_order(a, id)
    &&& to_its_handle(a)
    &&& !(a.core.phase is Over) ==> forall|id: NoteId| #[trigger] kept(a, id)
}

// ---------------------------------------------------------------
// R2: the story of an attempt
// ---------------------------------------------------------------

/// The answers say that nothing is completed.
pub open spec fn told_no(xs: Seq<Obs>) -> bool { forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).out == Out::Is(false) || xs[i].out == Out::Took(None) }

/// What the program was told (`obs`) follows from the order of the notifications and from what it did (`theorem_same_order` compares two
/// attempts), and what it asked about an open await was answered no. A program that asks something else while its await is open has seen how
/// much had arrived.
pub open spec fn r2(o: Opts, a: Attempt) -> bool { a.steady ==> all_told(o, a.arrived, a.issued, a.obs) && told_no(a.meanwhile) }

/// The program did the same in its first `n` acts.
pub open spec fn same_acts(x: Seq<Obs>, y: Seq<Obs>, n: int) -> bool {
    n <= x.len() && n <= y.len() && forall|i: int| 0 <= i < n ==> same_op(#[trigger] x[i].op, y[i].op)
}

pub open spec fn same_answers(x: Seq<Obs>, y: Seq<Obs>, n: int) -> bool { forall|i: int| 0 <= i < n ==> (#[trigger] x[i]).out == y[i].out }

/// Two attempts at one journal are told the same, as long as the program does the same.
pub open spec fn same_story(x: Attempt, y: Attempt) -> bool {
    x.steady && y.steady ==> forall|n: int| #[trigger] same_acts(x.obs, y.obs, n) ==> same_answers(x.obs, y.obs, n)
}

// ---------------------------------------------------------------
// R3: a replay that diverges
// ---------------------------------------------------------------

/// The commands that answered the program are the journal's, then its own, and only its own are sent.
pub open spec fn journal_first(a: Attempt) -> bool {
    &&& forall|i: int| 0 <= i < a.issued.len() && i < a.given.len() ==> (#[trigger] a.given[i]).cmd == Some(a.issued[i])
    &&& commands(a.sent) == a.issued.skip(if a.given.len() <= a.issued.len() { a.given.len() as int } else { a.issued.len() as int })
}

/// A program that leaves the journal ends the attempt with 570, and that is all the attempt ever sends.
pub open spec fn r3(o: Opts, a: Attempt) -> bool {
    &&& journal_first(a)
    &&& a.broke is Some ==> a.core.phase is Over && a.failed == Some(mismatch()) && a.sent == error(o, mismatch())
}

pub open spec fn good(o: Opts, a: Attempt) -> bool { r1(a) && r2(o, a) && r3(o, a) }

} // verus!
