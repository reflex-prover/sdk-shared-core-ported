//! The property over a whole invocation: every attempt, live or replaying, at any endpoint
//! (docs/ghost-log/restate/property-map.md).
use vstd::prelude::*;
use super::types::*;
use super::core::*;
use super::attempt::*;
use super::point::*;
use super::props::*;
use super::inv::*;
use super::pair::*;
use super::blame::*;
use super::runtime::*;
use super::hear::*;
use super::system::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// The commands the journal held when stream `no` began.
pub open spec fn known(r: Runtime, no: nat) -> nat { jcmds(r.journal.take(r.streams[no - 1].base as int)).len() }

/// The commands it held when stream `no` stopped being current.
pub open spec fn recorded(r: Runtime, no: nat) -> nat { jcmds(r.journal.take(stop(r, no - 1) as int)).len() }

/// R1: what the program took for `id` is what the journal has for it, in the journal's order, each once.
pub open spec fn delivered(r: Runtime, a: Attempt, id: NoteId) -> bool {
    let took = values(notes(a.taken), id);
    let all = values(jnotes(r.journal), id);
    if is_signal(id) { took.is_prefix_of(all) } else { took.len() <= 1 && (values(a.local, id).len() == 0 ==> took.is_prefix_of(all)) }
}

/// R2: `y` came after `x` on the same journal. As far as the journal has the commands `x` used, `y` is told what `x` was
/// told, as long as its program does the same.
pub open spec fn replayed(o: Opts, r: Runtime, x: Attempt, y: Attempt) -> bool {
    x.steady && y.steady ==> forall|n: int| 0 <= n && #[trigger] same_acts(x.obs, y.obs, n) && used_by(o, x, n) <= recorded(r, x.no)
        ==> same_answers(x.obs, y.obs, n)
}

/// The converse of R3: a replay that fails with 570 by divergence has left the code path of the earlier attempt `x`. That is so if both kept to
/// their awaits, the journal got no command between the end of `x` and the start of `y`, and `x` had used all that it had.
pub open spec fn blamed(r: Runtime, x: Attempt, y: Attempt) -> bool {
    x.steady && y.steady && y.broke is Some && known(r, y.no) == recorded(r, x.no) && known(r, y.no) <= x.issued.len() ==> !repeats(y, x)
}

/// R3: a replay that diverges leaves nothing in the journal.
pub open spec fn silent(r: Runtime, a: Attempt) -> bool {
    a.broke is Some ==> a.failed == Some(mismatch()) && commands(a.sent).len() == 0 && (1 <= a.no <= r.streams.len() ==> r.streams[a.no - 1].wrote.len() == 0)
}

pub open spec fn in_line(o: Opts, s: Sys, i: int, k: int, j: int, l: int) -> bool {
    let (x, y) = (att(s, i, k), att(s, j, l));
    on_stream(s.rt, i, x) && on_stream(s.rt, j, y) && x.no < y.no ==> replayed(o, s.rt, x, y) && blamed(s.rt, x, y)
}

pub open spec fn invocation_ok(o: Opts, s: Sys) -> bool {
    &&& forall|i: int, k: int| #[trigger] has(s, i, k) ==> good(o, att(s, i, k))
    &&& forall|i: int, k: int, id: NoteId| #![trigger has(s, i, k), delivered(s.rt, att(s, i, k), id)] has(s, i, k) ==> delivered(s.rt, att(s, i, k), id)
    &&& forall|i: int, k: int| #[trigger] has(s, i, k) && on_stream(s.rt, i, att(s, i, k)) ==> silent(s.rt, att(s, i, k))
    &&& forall|i: int, k: int, j: int, l: int| #[trigger] has(s, i, k) && #[trigger] has(s, j, l) ==> in_line(o, s, i, k, j, l)
}

// ---------------------------------------------------------------
// The journal is one order
// ---------------------------------------------------------------

proof fn lemma_prefix_trans<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    requires a.is_prefix_of(b), b.is_prefix_of(c),
    ensures a.is_prefix_of(c),
{
    assert(c.take(a.len() as int) =~= b.take(a.len() as int));
}

pub proof fn lemma_arrived(o: Opts, s: Sys, i: int, k: int)
    requires sys_inv(o, s), has(s, i, k),
    ensures att(s, i, k).arrived.is_prefix_of(jnotes(s.rt.journal)),
        on_stream(s.rt, i, att(s, i, k)) ==> att(s, i, k).arrived.is_prefix_of(jnotes(s.rt.journal.take(stop(s.rt, att(s, i, k).no - 1) as int))),
{
    let r = s.rt;
    let a = att(s, i, k);
    let j = r.journal;
    assert(j.take(j.len() as int) =~= j);
    if on_stream(r, i, a) {
        let n = a.no - 1;
        let t = r.streams[n];
        assert(stream_ok(r, n));
        let u = reach(t, a.received);
        if a.received > 0 {
            lemma_marks(r, n, a.received - 1);
        }
        assert(u <= stop(r, n));
        lemma_journal_grows(j, u as int, stop(r, n) as int);
        lemma_journal_grows(j, stop(r, n) as int, j.len() as int);
        lemma_prefix_trans(a.arrived, jnotes(j.take(u as int)), jnotes(j.take(stop(r, n) as int)));
        lemma_prefix_trans(a.arrived, jnotes(j.take(stop(r, n) as int)), jnotes(j));
    } else {
        assert(jnotes(j).take(0) =~= a.arrived);
    }
}

/// The marks of a stream do not pass `upto`.
proof fn lemma_marks(r: Runtime, k: int, m: int)
    requires rt_ok(r), 0 <= k < r.streams.len(), 0 <= m < r.streams[k].marks.len(),
    ensures r.streams[k].marks[m] <= r.streams[k].upto,
    decreases r.streams[k].marks.len() - m,
{
    let t = r.streams[k];
    assert(stream_ok(r, k));
    if m + 1 < t.marks.len() {
        lemma_marks(r, k, m + 1);
        assert(message_ok(r.journal, t, (k + 1) as nat, m + 1));
    }
}

proof fn lemma_commands_take(out: Seq<OutMsg>, n: int)
    requires 0 <= n <= out.len(),
    ensures commands(out.take(n)).is_prefix_of(commands(out)),
{
    lemma_commands_add(out.take(n), out.skip(n));
    assert(out.take(n) + out.skip(n) =~= out);
    assert(commands(out).take(commands(out.take(n)).len() as int) =~= commands(out.take(n)));
}

/// The commands of an attempt that reached the journal are the journal's.
#[verifier::spinoff_prover]
pub proof fn lemma_commands_kept(o: Opts, s: Sys, i: int, k: int, n: int)
    requires sys_inv(o, s), has(s, i, k), on_stream(s.rt, i, att(s, i, k)),
        0 <= n <= att(s, i, k).issued.len(), n <= recorded(s.rt, att(s, i, k).no),
    ensures n <= jcmds(s.rt.journal).len(), att(s, i, k).issued.take(n) == jcmds(s.rt.journal).take(n),
{
    let r = s.rt;
    let a = att(s, i, k);
    let j = r.journal;
    let t = r.streams[a.no - 1];
    assert(attempt_ok(o, a) && linked(r, i, a));
    assert(stream_ok(r, a.no - 1));
    let end = stop(r, a.no - 1) as int;
    let (cb, ce, cj) = (jcmds(j.take(t.base as int)), jcmds(j.take(end)), jcmds(j));
    assert(j.take(j.len() as int) =~= j);
    lemma_journal_grows(j, t.base as int, end);
    lemma_journal_grows(j, end, j.len() as int);
    lemma_commands_take(a.sent, t.got as int);
    assert forall|m: int| 0 <= m < n implies #[trigger] a.issued[m] == cj[m] by {
        assert(began(a));
        assert(cj[m] == cj.take(ce.len() as int)[m]);
        assert(cj.take(ce.len() as int) == ce);
        if m < cb.len() {
            assert(a.given[m].cmd == Some(a.issued[m]));
            assert(ce.take(cb.len() as int)[m] == ce[m]);
        } else {
            let g = cb.len() as int;
            assert(ce[m] == t.wrote[m - g]);
            assert(commands(a.sent).take(t.wrote.len() as int)[m - g] == t.wrote[m - g]);
            assert(commands(a.sent)[m - g] == a.issued[m]);
        }
    }
    assert(a.issued.take(n) =~= cj.take(n));
}

/// A later attempt has everything an earlier one heard, once its program runs.
proof fn lemma_later(o: Opts, s: Sys, i: int, k: int, j: int, l: int)
    requires sys_inv(o, s), has(s, i, k), has(s, j, l), on_stream(s.rt, i, att(s, i, k)), on_stream(s.rt, j, att(s, j, l)),
        att(s, i, k).no < att(s, j, l).no, began(att(s, j, l)),
    ensures att(s, i, k).arrived.is_prefix_of(att(s, j, l).arrived),
{
    let r = s.rt;
    let (x, y) = (att(s, i, k), att(s, j, l));
    lemma_arrived(o, s, i, k);
    lemma_stops(r, x.no - 1, y.no - 1);
    let (e, b) = (stop(r, x.no - 1) as int, r.streams[y.no - 1].base as int);
    assert(stream_ok(r, y.no - 1));
    lemma_journal_grows(r.journal, e, b);
    lemma_prefix_trans(x.arrived, jnotes(r.journal.take(e)), jnotes(r.journal.take(b)));
    assert(linked(r, j, y));
    lemma_prefix_trans(x.arrived, jnotes(r.journal.take(b)), y.arrived);
}

/// A stream begins after the earlier ones have stopped.
proof fn lemma_stops(r: Runtime, m: int, n: int)
    requires rt_ok(r), 0 <= m < n < r.streams.len(),
    ensures stop(r, m) <= r.streams[n].base,
    decreases n - m,
{
    if m + 1 < n { lemma_stops(r, m, n - 1); assert(stream_ok(r, n - 1)); }
}

// ---------------------------------------------------------------
// The theorem
// ---------------------------------------------------------------

proof fn lemma_replayed(o: Opts, s: Sys, i: int, k: int, j: int, l: int)
    requires sys_inv(o, s), has(s, i, k), has(s, j, l), on_stream(s.rt, i, att(s, i, k)), on_stream(s.rt, j, att(s, j, l)),
        att(s, i, k).no < att(s, j, l).no,
    ensures replayed(o, s.rt, att(s, i, k), att(s, j, l)),
{
    let r = s.rt;
    let (x, y) = (att(s, i, k), att(s, j, l));
    assert(attempt_ok(o, x) && attempt_ok(o, y));
    lemma_arrived(o, s, i, k);
    lemma_arrived(o, s, j, l);
    lemma_retold(o, x, y, jnotes(r.journal));
    lemma_stops(r, x.no - 1, y.no - 1);
    assert(stream_ok(r, y.no - 1));
    lemma_journal_grows(r.journal, stop(r, x.no - 1) as int, stop(r, y.no - 1) as int);
    assert(recorded(r, x.no) <= recorded(r, y.no));
    if x.steady && y.steady {
        assert forall|n: int| 0 <= n && #[trigger] same_acts(x.obs, y.obs, n) && used_by(o, x, n) <= recorded(r, x.no)
            implies same_answers(x.obs, y.obs, n) by {
            let c = used_by(o, x, n) as int;
            lemma_used(o, x, n);
            assert forall|m: int| 0 <= m <= c && m <= y.issued.len() implies x.issued.take(m) == #[trigger] y.issued.take(m) by {
                lemma_commands_kept(o, s, i, k, m);
                lemma_commands_kept(o, s, j, l, m);
            }
            lemma_used_same(o, x, y, jnotes(r.journal), n);
            assert(on_record(o, x, y, n));
        }
    }
}

/// The journal had no more commands when `y` began than when `x` stopped, and `x` used them all: what `y` was given is what `x` issued.
proof fn lemma_same_commands(o: Opts, s: Sys, i: int, k: int, j: int, l: int)
    requires sys_inv(o, s), has(s, i, k), has(s, j, l), on_stream(s.rt, i, att(s, i, k)), on_stream(s.rt, j, att(s, j, l)),
        att(s, i, k).no < att(s, j, l).no, began(att(s, j, l)),
        known(s.rt, att(s, j, l).no) <= recorded(s.rt, att(s, i, k).no), known(s.rt, att(s, j, l).no) <= att(s, i, k).issued.len(),
    ensures replays(att(s, j, l), att(s, i, k)),
{
    let r = s.rt;
    let (x, y) = (att(s, i, k), att(s, j, l));
    assert(attempt_ok(o, y) && linked(r, j, y));
    lemma_later(o, s, i, k, j, l);
    let n = known(r, y.no) as int;
    let b = r.streams[y.no - 1].base as int;
    lemma_commands_kept(o, s, i, k, n);
    assert(stream_ok(r, y.no - 1));
    assert(r.journal.take(r.journal.len() as int) =~= r.journal);
    lemma_journal_grows(r.journal, b, r.journal.len() as int);
    assert forall|m: int| 0 <= m < y.given.len() implies #[trigger] y.given[m] == (Held { ty: x.issued[m].ty, cmd: Some(x.issued[m]) }) by {
        assert(x.issued.take(n)[m] == jcmds(r.journal).take(n)[m]);
        assert(jcmds(r.journal.take(b))[m] == jcmds(r.journal).take(n)[m]);
    }
}

/// What `lemma_blamed` needs to know of each of the two attempts.
proof fn lemma_side(o: Opts, s: Sys, i: int, k: int)
    requires sys_inv(o, s), has(s, i, k),
    ensures inv(o, att(s, i, k)), blame_ok(o, att(s, i, k)),
        att(s, i, k).broke is Some ==> began(att(s, i, k)) && att(s, i, k).issued.len() <= att(s, i, k).given.len(),
{
    let a = att(s, i, k);
    assert(attempt_ok(o, a));
    if a.broke is Some { lemma_broke_early(o, a); }
}

proof fn lemma_blamed(o: Opts, s: Sys, i: int, k: int, j: int, l: int)
    requires sys_inv(o, s), has(s, i, k), has(s, j, l), on_stream(s.rt, i, att(s, i, k)), on_stream(s.rt, j, att(s, j, l)),
        att(s, i, k).no < att(s, j, l).no,
    ensures blamed(s.rt, att(s, i, k), att(s, j, l)),
{
    hide(sys_inv); hide(inv); hide(blame_ok); hide(known); hide(recorded); hide(replays); hide(repeats); hide(began); hide(has); hide(on_stream);
    let r = s.rt;
    let (x, y) = (att(s, i, k), att(s, j, l));
    if x.steady && y.steady && y.broke is Some && known(r, y.no) == recorded(r, x.no) && known(r, y.no) <= x.issued.len() {
        lemma_side(o, s, i, k);
        lemma_side(o, s, j, l);
        lemma_same_commands(o, s, i, k, j, l);
        theorem_no_false_mismatch(o, x, y);
    }
}

proof fn lemma_broke_early(o: Opts, y: Attempt)
    requires inv(o, y), y.broke is Some,
    ensures y.issued.len() <= y.given.len(),
{
    // nothing was sent, so nothing was issued past the journal
    let e = OutMsg::Error { code: mismatch(), behavior: behavior(o, mismatch()), delay: None };
    assert(y.sent =~= seq![e]);
    lemma_commands_one(e);
    if y.given.len() < y.issued.len() { assert(y.issued.skip(y.given.len() as int).len() > 0); }
}

pub proof fn lemma_invocation(o: Opts, s: Sys)
    requires sys_inv(o, s),
    ensures invocation_ok(o, s),
{
    let r = s.rt;
    assert forall|i: int, k: int| #[trigger] has(s, i, k) implies good(o, att(s, i, k)) by { lemma_good(o, att(s, i, k)); }
    assert forall|i: int, k: int, id: NoteId| #![trigger has(s, i, k), delivered(s.rt, att(s, i, k), id)] has(s, i, k) implies delivered(r, att(s, i, k), id) by {
        let a = att(s, i, k);
        assert(attempt_ok(o, a));
        assert(in_order(a, id));
        lemma_arrived(o, s, i, k);
        lemma_values_prefix(a.arrived, jnotes(r.journal), id);
        let took = values(notes(a.taken), id);
        if took.is_prefix_of(values(a.arrived, id)) { lemma_prefix_trans(took, values(a.arrived, id), values(jnotes(r.journal), id)); }
    }
    assert forall|i: int, k: int| #[trigger] has(s, i, k) && on_stream(r, i, att(s, i, k)) implies silent(r, att(s, i, k)) by {
        let a = att(s, i, k);
        assert(attempt_ok(o, a) && linked(r, i, a));
        if a.broke is Some {
            let e = OutMsg::Error { code: mismatch(), behavior: behavior(o, mismatch()), delay: None };
            assert(a.sent =~= seq![e]);
            lemma_commands_one(e);
            lemma_commands_take(a.sent, r.streams[a.no - 1].got as int);
        }
    }
    assert forall|i: int, k: int, j: int, l: int| #[trigger] has(s, i, k) && #[trigger] has(s, j, l) implies in_line(o, s, i, k, j, l) by {
        let (x, y) = (att(s, i, k), att(s, j, l));
        if on_stream(r, i, x) && on_stream(r, j, y) && x.no < y.no {
            lemma_replayed(o, s, i, k, j, l);
            lemma_blamed(o, s, i, k, j, l);
        }
    }
}

} // verus!
