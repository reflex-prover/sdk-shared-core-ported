//! What an attempt keeps about its stream: the results it proposed, and how far into the journal it has heard.
use vstd::prelude::*;
use super::types::*;
use super::core::*;
use super::attempt::*;
use super::point::*;
use super::props::*;
use super::inv::*;
use super::step::*;
use super::runtime::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

// ---------------------------------------------------------------
// Proposals
// ---------------------------------------------------------------

pub open spec fn proposes(m: OutMsg, i: nat) -> bool { m matches OutMsg::Propose { id, .. } && id == i }

/// Each run is proposed once, and what waits for its ack is what was proposed.
pub open spec fn proposals_ok(a: Attempt) -> bool {
    let c = a.core;
    &&& forall|p: int, q: int, i: nat| 0 <= p < a.sent.len() && 0 <= q < a.sent.len() && #[trigger] proposes(a.sent[p], i) && #[trigger] proposes(a.sent[q], i) ==> p == q
    &&& up(a) ==> {
        &&& forall|p: int, i: nat| 0 <= p < a.sent.len() && #[trigger] proposes(a.sent[p], i) ==> i < c.next_cid
        &&& forall|h: nat, p: int| #![trigger c.runs.dom().contains(h), a.sent[p]] c.runs.dom().contains(h) && c.handles.dom().contains(h) && 0 <= p < a.sent.len()
            && c.handles[h] is Completion ==> !proposes(a.sent[p], c.handles[h]->Completion_0)
        &&& forall|i: nat| #[trigger] c.proposed.dom().contains(i) ==> exists|p: int| 0 <= p < a.sent.len() && #[trigger] a.sent[p] == (OutMsg::Propose { id: i, value: c.proposed[i], ack: true })
        &&& forall|h: nat| #[trigger] c.runs.dom().contains(h) ==> h < c.next_handle
    }
}

/// A step that proposes nothing and starts no run.
proof fn lemma_no_proposal(a: Attempt, b: Attempt, out: Seq<OutMsg>)
    requires proposals_ok(a), b.sent == a.sent + out, forall|p: int, i: nat| 0 <= p < out.len() ==> !#[trigger] proposes(out[p], i),
        up(b) ==> up(a) && b.core.next_cid >= a.core.next_cid && b.core.next_handle >= a.core.next_handle
            && (forall|i: nat| #[trigger] b.core.proposed.dom().contains(i) ==> a.core.proposed.dom().contains(i) && b.core.proposed[i] == a.core.proposed[i])
            && (forall|h: nat| #[trigger] b.core.runs.dom().contains(h) ==> a.core.runs.dom().contains(h))
            && (forall|h: nat| h < a.core.next_handle && #[trigger] b.core.handles.dom().contains(h) ==> a.core.handles.dom().contains(h) && b.core.handles[h] == a.core.handles[h]),
    ensures proposals_ok(b),
{
    assert forall|p: int, i: nat| 0 <= p < b.sent.len() && #[trigger] proposes(b.sent[p], i) implies p < a.sent.len() && proposes(a.sent[p], i) by {
        if p >= a.sent.len() { assert(b.sent[p] == out[p - a.sent.len()]); assert(!proposes(out[p - a.sent.len()], i)); }
    }
    assert forall|p: int| 0 <= p < a.sent.len() implies #[trigger] b.sent[p] == a.sent[p] by {}
    if up(b) {
        assert forall|i: nat| #[trigger] b.core.proposed.dom().contains(i) implies
            exists|p: int| 0 <= p < b.sent.len() && #[trigger] b.sent[p] == (OutMsg::Propose { id: i, value: b.core.proposed[i], ack: true }) by {
            let p = choose|p: int| 0 <= p < a.sent.len() && #[trigger] a.sent[p] == (OutMsg::Propose { id: i, value: a.core.proposed[i], ack: true });
            assert(b.sent[p] == a.sent[p]);
        }
        assert forall|h: nat, p: int| #![trigger b.core.runs.dom().contains(h), b.sent[p]] b.core.runs.dom().contains(h) && b.core.handles.dom().contains(h) && 0 <= p < b.sent.len()
            && b.core.handles[h] is Completion implies !proposes(b.sent[p], b.core.handles[h]->Completion_0) by {
            assert(a.core.runs.dom().contains(h));
            if p < a.sent.len() { assert(b.sent[p] == a.sent[p]); }
        }
    }
}

proof fn lemma_goes_fields(o: Opts, c: Core, f: Fut, n: nat)
    requires keeps(o, c, f, n), c.handles.dom().contains(1),
    ensures ({
        let d = goes(o, c, f, n);
        &&& d.next_cid == c.next_cid && d.next_handle == c.next_handle && d.proposed == c.proposed && d.runs == c.runs && d.handles == c.handles
        &&& forall|p: int, i: nat| 0 <= p < goes_out(o, c, f, n).len() ==> !#[trigger] proposes(goes_out(o, c, f, n)[p], i)
        &&& d.phase == c.phase || (runs_code(c) && runs_code(d))
    }),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_goes_fields(o, c, f, m);
        let d = goes(o, c, f, m);
        assert(moves(turn(o, d, f)));
        if let Turn::Kill(t) = turn(o, d, f) {
            assert(verdict(o, d, cancel_ask(t), false) is None);
            assert(kill_cmd(d, t).ty is SendSignal);
        }
        let (x, y) = (goes_out(o, c, f, m), go_out(o, d, f));
        assert(goes_out(o, c, f, n) == x + y);
        assert forall|p: int, i: nat| 0 <= p < goes_out(o, c, f, n).len() implies !#[trigger] proposes(goes_out(o, c, f, n)[p], i) by {
            if p < x.len() { assert(goes_out(o, c, f, n)[p] == x[p]); assert(!proposes(x[p], i)); }
        }
        let g = go(o, d, f);
        assert(g.next_cid == d.next_cid && g.next_handle == d.next_handle && g.proposed == d.proposed);
        assert(g.handles == d.handles);
        assert(g.runs == d.runs);
        assert(g.phase == d.phase || (runs_code(d) && runs_code(g)));
    }
}

pub proof fn lemma_proposals_step(o: Opts, a: Attempt, e: Event)
    requires inv(o, a), proposals_ok(a), can(o, a, e),
    ensures proposals_ok(advance(o, a, e)),
{
    let b = advance(o, a, e);
    let out = outputs(o, a, e);
    match e {
        Event::Poll { f, turns, end } => {
            assert(keeps(o, a.core, f, turns));
            lemma_goes_fields(o, a.core, f, turns);
            lemma_no_proposal(a, b, out);
        },
        Event::Ask { ask, lax, used: Some(u) } => { lemma_ask_proposals(o, a, ask, lax, u); },
        Event::Propose { handle, value } => { lemma_propose(o, a, handle, value); },
        _ => { lemma_no_proposal(a, b, out); },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ask_proposals(o: Opts, a: Attempt, ask: Ask, lax: bool, u: Cmd)
    requires inv(o, a), proposals_ok(a), can(o, a, Event::Ask { ask, lax, used: Some(u) }),
    ensures proposals_ok(advance(o, a, Event::Ask { ask, lax, used: Some(u) })),
{
    let e = Event::Ask { ask, lax, used: Some(u) };
    let b = advance(o, a, e);
    let (c, d) = (a.core, b.core);
    let n = result_count(ask);
    lemma_with_handles(c.handles, c.next_handle, c.next_cid, n);
    lemma_used(o, c, ask, lax, u);
    // Without the run that may have been added, it is a step that proposes nothing.
    let mid = Attempt { core: Core { runs: c.runs, ..d }, ..b };
    lemma_no_proposal(a, mid, outputs(o, a, e));
    let h0 = c.next_handle;
    assert forall|h: nat, p: int| #![trigger d.runs.dom().contains(h), b.sent[p]] d.runs.dom().contains(h) && d.handles.dom().contains(h) && 0 <= p < b.sent.len()
        && d.handles[h] is Completion implies !proposes(b.sent[p], d.handles[h]->Completion_0) by {
        if h == h0 && !c.runs.dom().contains(h) {
            assert(d.handles[h0] == NoteId::Completion(c.next_cid));
            if p < a.sent.len() { assert(b.sent[p] == a.sent[p]); }
        } else {
            assert(mid.core.runs.dom().contains(h));
            assert(mid.sent[p] == b.sent[p]);
        }
    }
    assert forall|i: nat| #[trigger] d.proposed.dom().contains(i) implies
        exists|p: int| 0 <= p < b.sent.len() && #[trigger] b.sent[p] == (OutMsg::Propose { id: i, value: d.proposed[i], ack: true }) by {
        assert(mid.core.proposed.dom().contains(i));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_propose(o: Opts, a: Attempt, h: nat, v: Value)
    requires inv(o, a), proposals_ok(a), can(o, a, Event::Propose { handle: h, value: v }),
    ensures proposals_ok(advance(o, a, Event::Propose { handle: h, value: v })),
{
    let b = advance(o, a, Event::Propose { handle: h, value: v });
    let (c, d) = (a.core, b.core);
    let id = c.handles[h]->Completion_0;
    let n = a.sent.len() as int;
    let new = OutMsg::Propose { id, value: v, ack: o.ver >= 7 };
    assert(b.sent =~= a.sent.push(new));
    assert(a.names.dom().contains(h) && a.names[h] == c.handles[h]);
    assert forall|p: int| 0 <= p < n implies !proposes(#[trigger] a.sent[p], id) by { assert(c.runs.dom().contains(h)); }
    assert forall|p: int, q: int, i: nat| 0 <= p < b.sent.len() && 0 <= q < b.sent.len() && #[trigger] proposes(b.sent[p], i) && #[trigger] proposes(b.sent[q], i) implies p == q by {
        if p < n { assert(b.sent[p] == a.sent[p]); }
        if q < n { assert(b.sent[q] == a.sent[q]); }
    }
    assert forall|p: int, i: nat| 0 <= p < b.sent.len() && #[trigger] proposes(b.sent[p], i) implies i < d.next_cid by {
        if p < n { assert(proposes(a.sent[p], i)); }
    }
    assert forall|k: nat, p: int| #![trigger d.runs.dom().contains(k), b.sent[p]] d.runs.dom().contains(k) && d.handles.dom().contains(k) && 0 <= p < b.sent.len()
        && d.handles[k] is Completion implies !proposes(b.sent[p], d.handles[k]->Completion_0) by {
        assert(c.runs.dom().contains(k) && k != h);
        assert(a.names.dom().contains(k) && a.names[k] == c.handles[k]);
        if p < n { assert(b.sent[p] == a.sent[p]); }
    }
    assert forall|i: nat| #[trigger] d.proposed.dom().contains(i) implies
        exists|p: int| 0 <= p < b.sent.len() && #[trigger] b.sent[p] == (OutMsg::Propose { id: i, value: d.proposed[i], ack: true }) by {
        if i == id && o.ver >= 7 { assert(b.sent[n] == new); } else {
            assert(c.proposed.dom().contains(i));
            let p = choose|p: int| 0 <= p < a.sent.len() && #[trigger] a.sent[p] == (OutMsg::Propose { id: i, value: c.proposed[i], ack: true });
            assert(b.sent[p] == a.sent[p]);
        }
    }
}

// ---------------------------------------------------------------
// Hearing the journal
// ---------------------------------------------------------------

/// The program has run: the attempt has been past `Loading`.
pub open spec fn began(t: Attempt) -> bool { runs_code(t.core) || t.obs.len() > 0 || t.issued.len() > 0 || t.broke is Some }

/// How far into the journal the first `m` messages of a stream reach.
pub open spec fn reach(s: Stream, m: nat) -> nat { if m == 0 { 0 } else { s.marks[m - 1] } }

pub open spec fn least(a: nat, b: nat) -> nat { if a <= b { a } else { b } }

/// `t` has heard the first messages of its stream `s`, and understood them.
pub open spec fn heard(j: Seq<Entry>, s: Stream, t: Attempt) -> bool {
    let u = reach(s, t.received);
    let c = t.core;
    &&& t.received <= s.down.len()
    &&& t.arrived.is_prefix_of(jnotes(j.take(u as int)))
    &&& began(t) ==> t.given == held(jcmds(j.take(s.base as int))) && jnotes(j.take(s.base as int)).is_prefix_of(t.arrived) && s.base <= u
    &&& up(t) ==> {
        &&& t.arrived == jnotes(j.take(u as int))
        &&& t.given == held(jcmds(j.take(least(u, s.base) as int)))
        &&& match c.phase {
            Phase::Start => t.received == 0,
            Phase::Loading(n) => t.received > 0 && u < s.base && n == s.base - u,
            _ => t.received > 0 && s.base <= u,
        }
    }
}

/// An attempt that has heard nothing.
pub open spec fn unheard(t: Attempt) -> bool {
    &&& t.received == 0 && t.arrived.len() == 0 && t.given.len() == 0 && !began(t)
    &&& up(t) ==> t.core.phase is Start
}

/// What an act of the program leaves alone.
pub proof fn lemma_apart(o: Opts, a: Attempt, e: Event)
    requires inv(o, a), can(o, a, e), !(e is Receive),
    ensures ({
        let b = advance(o, a, e);
        &&& b.given == a.given && b.arrived == a.arrived && b.received == a.received && b.no == a.no
        &&& up(b) ==> up(a) && (b.core.phase == a.core.phase || (runs_code(a.core) && runs_code(b.core)))
        &&& began(b) ==> began(a)
        &&& b.sent == a.sent + outputs(o, a, e)
    }),
{
    if let Event::Poll { f, turns, end } = e {
        assert(keeps(o, a.core, f, turns));
        lemma_goes_fields(o, a.core, f, turns);
    }
}

pub proof fn lemma_held_push(us: Seq<Cmd>, u: Cmd)
    ensures held(us.push(u)) == held(us).push(Held { ty: u.ty, cmd: Some(u) }),
{
    assert(held(us.push(u)) =~= held(us).push(Held { ty: u.ty, cmd: Some(u) }));
}

/// An ack stands for the result that waits for it.
pub open spec fn ack_fits(c: Core, e: Entry, no: nat) -> bool {
    match e {
        Entry::Note { note, by } => match note.id {
            NoteId::Completion(i) => by == Some(no) && c.proposed.dom().contains(i) ==> c.proposed[i] == note.value,
            _ => true,
        },
        _ => true,
    }
}

/// The next message of the stream extends what was heard by the next entry of the journal.
#[verifier::spinoff_prover]
pub proof fn lemma_hear(o: Opts, j: Seq<Entry>, s: Stream, no: nat, t: Attempt)
    requires
        inv(o, t), heard(j, s, t), t.received < s.down.len(), s.marks.len() == s.down.len(), 1 <= s.base <= j.len(),
        message_ok(j, s, no, t.received as int), t.received > 0 ==> message_ok(j, s, no, t.received - 1) && s.marks[t.received - 1] <= j.len(),
        // an ack stands for what was proposed
        up(t) ==> forall|e: int| s.base <= e < j.len() ==> ack_fits(t.core, #[trigger] j[e], no),
    ensures heard(j, s, advance(o, t, Event::Receive(s.down[t.received as int]))),
{
    let m = t.received as int;
    let msg = s.down[m];
    let b = advance(o, t, Event::Receive(msg));
    let u = reach(s, t.received);
    let v = s.marks[m];
    let c = t.core;
    assert(reach(s, b.received) == v);
    if m == 0 {
        assert(j.take(0) =~= seq![]);
        assert(held(jcmds(j.take(0))) =~= seq![]);
        assert(b.arrived =~= jnotes(j.take(0)));
        if up(t) { assert(b.given =~= held(jcmds(j.take(0)))); }
    } else {
        let eph = msg is Ephemeral && passed(j, u as int, v as int, s.base) && s.base <= v <= j.len();
        if eph {
            lemma_passed(j, u as int, v as int, s.base);
            assert(b.arrived == t.arrived && b.given == t.given);
        } else {
            lemma_passed(j, u as int, v - 1, s.base);
            lemma_journal_at(j, v - 1);
            lemma_journal_grows(j, u as int, v as int);
            if v - 1 > u { assert(j[u as int] is Cmd); }
            let e = j[v - 1];
            if u < s.base {
                assert(v == u + 1);
                if let Entry::Cmd(x) = e { lemma_held_push(jcmds(j.take(u as int)), x); }
            } else {
                assert(j[v - 1] is Note);
            }
            lemma_hear_entry(o, j, s, no, t);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_hear_entry(o: Opts, j: Seq<Entry>, s: Stream, no: nat, t: Attempt)
    requires
        inv(o, t), heard(j, s, t), 0 < t.received < s.down.len(), 1 <= s.base <= j.len(),
        ({
            let m = t.received as int;
            let (u, v) = (reach(s, t.received), s.marks[m]);
            let e = j[v - 1];
            &&& 0 < v <= j.len() && u < v && (u < s.base ==> v == u + 1) && (u >= s.base ==> e is Note)
            &&& told_as(e, v - 1 < s.base, no) == Some(s.down[m])
            &&& jnotes(j.take(v as int)) == (match e { Entry::Note { note, .. } => jnotes(j.take(u as int)).push(note), _ => jnotes(j.take(u as int)) })
            &&& u < s.base ==> held(jcmds(j.take(v as int))) == (match e { Entry::Cmd(x) => held(jcmds(j.take(u as int))).push(Held { ty: x.ty, cmd: Some(x) }), _ => held(jcmds(j.take(u as int))) })
            &&& up(t) && u >= s.base ==> ack_fits(t.core, e, no)
        }),
    ensures heard(j, s, advance(o, t, Event::Receive(s.down[t.received as int]))),
{
    hide(jcmds); hide(jnotes); hide(story_ok); hide(ledger_ok); hide(names_ok); hide(sent_ok);
    let m = t.received as int;
    let msg = s.down[m];
    let b = advance(o, t, Event::Receive(msg));
    let (u, v) = (reach(s, t.received), s.marks[m]);
    let c = t.core;
    let ju = jnotes(j.take(u as int));
    let jv = jnotes(j.take(v as int));
    assert(reach(s, b.received) == v);
    assert(ju.is_prefix_of(jv)) by { assert(jv.take(ju.len() as int) =~= ju); }
    assert(t.arrived.is_prefix_of(jv)) by { assert(jv.take(t.arrived.len() as int) =~= ju.take(t.arrived.len() as int)); }
    assert(jv.is_prefix_of(jv)) by { assert(jv.take(jv.len() as int) =~= jv); }
    if up(t) {
        if refused(c, msg) is None {
            assert(b.arrived == jv);
            if began(b) { assert(jnotes(j.take(s.base as int)).is_prefix_of(jv)) by {
                if u < s.base { assert(v == s.base); } else {
                    let jb = jnotes(j.take(s.base as int));
                    assert(jv.take(jb.len() as int) =~= jb);
                }
            } }
        }
    }
}

} // verus!
