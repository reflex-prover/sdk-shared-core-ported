//! The runtime, as docs/service-invocation-protocol.md describes it: it keeps the journal, starts attempts, replays the
//! journal to each and goes on with what is appended. It is a node of its own; the SDK is proved against any runtime
//! (`step`) and, where two attempts are compared, against this one.
use vstd::prelude::*;
use super::types::*;
use super::core::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub enum Entry {
    Cmd(Cmd),
    /// `by`: the stream whose proposal it records. That stream gets the ack: "the position previously occupied by the
    /// ack is now filled by the `RunCompletionNotificationMessage`".
    Note { note: Note, by: Option<nat> },
}

/// One request: what the runtime told an attempt and what it took from it.
pub struct Stream {
    /// The endpoint it was sent to.
    pub dst: int,
    /// The journal's length when it began (`known_entries`).
    pub base: nat,
    /// The entries passed on, or passed over because the attempt wrote them.
    pub upto: nat,
    pub down: Seq<InMsg>,
    /// `upto` after each message.
    pub marks: Seq<nat>,
    /// The messages taken.
    pub got: nat,
    /// The commands among them.
    pub wrote: Seq<Cmd>,
}

pub struct Runtime {
    pub journal: Seq<Entry>,
    /// Stream `k + 1` is `streams[k]`; the last one is current.
    pub streams: Seq<Stream>,
}

pub enum RtAct {
    /// An attempt starts at the endpoint `dst`.
    Begin { dst: int, partial: bool, values: Seq<(Bytes, Bytes)>, tries: Tries },
    /// The next entry is passed to the current attempt.
    Feed,
    /// A completion or a signal arrives.
    Append(Note),
    /// An ephemeral read is answered.
    Answer(Option<(nat, Option<Value>)>),
    /// The next message of the current attempt.
    Take { src: int, no: nat, idx: nat, msg: OutMsg },
}

/// The entry as a message: replayed, or passed on to the attempt that is running.
pub open spec fn told_as(e: Entry, known: bool, no: nat) -> Option<InMsg> {
    match e {
        Entry::Cmd(u) => if known { Some(InMsg::Cmd(Held { ty: u.ty, cmd: Some(u) })) } else { None },
        Entry::Note { note, by } => Some(match note.id {
            NoteId::Completion(i) if !known && by == Some(no) => InMsg::RunAck(Some(i)),
            _ => InMsg::Note(Some(note)),
        }),
    }
}

pub open spec fn rt_can(r: Runtime, x: RtAct) -> bool {
    match x {
        RtAct::Begin { .. } => r.journal.len() > 0,
        RtAct::Feed => r.streams.len() > 0 && r.streams.last().upto < r.journal.len(),
        RtAct::Append(_) => true,
        RtAct::Answer(_) => r.streams.len() > 0 && r.streams.last().upto >= r.streams.last().base,
        RtAct::Take { src, no, idx, msg } => r.streams.len() > 0 && no == r.streams.len() && src == r.streams.last().dst && idx == r.streams.last().got,
    }
}

pub open spec fn say(s: Stream, m: Option<InMsg>, upto: nat) -> Stream {
    match m { Some(m) => Stream { upto, down: s.down.push(m), marks: s.marks.push(upto), ..s }, None => Stream { upto, ..s } }
}

pub open spec fn rt_said(r: Runtime, x: RtAct) -> Option<InMsg> {
    let s = r.streams.last();
    match x {
        RtAct::Begin { partial, values, tries, .. } => Some(InMsg::Start { known: r.journal.len(), partial, values: Some(values), tries }),
        RtAct::Feed => told_as(r.journal[s.upto as int], s.upto < s.base, r.streams.len()),
        RtAct::Answer(a) => Some(InMsg::Ephemeral(a)),
        _ => None,
    }
}

pub open spec fn entry_of(m: OutMsg, no: nat) -> Option<Entry> {
    match m {
        OutMsg::Cmd(u) => Some(Entry::Cmd(u)),
        OutMsg::Propose { id, value, ack } => Some(Entry::Note { note: Note { id: NoteId::Completion(id), value }, by: if ack { Some(no) } else { None } }),
        _ => None,
    }
}

pub open spec fn rt_then(r: Runtime, x: RtAct) -> Runtime {
    let s = r.streams.last();
    let n = r.streams.len();
    match x {
        RtAct::Begin { dst, .. } => Runtime {
            streams: r.streams.push(Stream { dst, base: r.journal.len(), upto: 0, down: seq![rt_said(r, x)->Some_0], marks: seq![0nat], got: 0, wrote: seq![] }), ..r },
        RtAct::Feed => Runtime { streams: r.streams.update(n - 1, say(s, rt_said(r, x), s.upto + 1)), ..r },
        RtAct::Append(note) => Runtime { journal: r.journal.push(Entry::Note { note, by: None }), ..r },
        RtAct::Answer(_) => Runtime { streams: r.streams.update(n - 1, say(s, rt_said(r, x), s.upto)), ..r },
        RtAct::Take { no, msg, .. } => Runtime {
            journal: match entry_of(msg, no) { Some(e) => r.journal.push(e), None => r.journal },
            streams: r.streams.update(n - 1, Stream { got: s.got + 1, wrote: match msg { OutMsg::Cmd(u) => s.wrote.push(u), _ => s.wrote }, ..s }) },
    }
}

/// The stream and the position of what is said.
pub open spec fn rt_where(r: Runtime, x: RtAct) -> (int, nat, nat) {
    match x { RtAct::Begin { dst, .. } => (dst, r.streams.len() + 1, 0), _ => (r.streams.last().dst, r.streams.len(), r.streams.last().down.len()) }
}

// ---------------------------------------------------------------
// The journal
// ---------------------------------------------------------------

/// The commands of the journal.
pub open spec fn jcmds(j: Seq<Entry>) -> Seq<Cmd>
    decreases j.len(),
{
    if j.len() == 0 { seq![] } else { match j.last() { Entry::Cmd(u) => jcmds(j.drop_last()).push(u), _ => jcmds(j.drop_last()) } }
}

/// Its notifications.
pub open spec fn jnotes(j: Seq<Entry>) -> Seq<Note>
    decreases j.len(),
{
    if j.len() == 0 { seq![] } else { match j.last() { Entry::Note { note, .. } => jnotes(j.drop_last()).push(note), _ => jnotes(j.drop_last()) } }
}

pub open spec fn held(us: Seq<Cmd>) -> Seq<Held> { Seq::new(us.len(), |i: int| Held { ty: us[i].ty, cmd: Some(us[i]) }) }

pub proof fn lemma_journal_at(j: Seq<Entry>, n: int)
    requires 0 <= n < j.len(),
    ensures
        jcmds(j.take(n + 1)) == (match j[n] { Entry::Cmd(u) => jcmds(j.take(n)).push(u), _ => jcmds(j.take(n)) }),
        jnotes(j.take(n + 1)) == (match j[n] { Entry::Note { note, .. } => jnotes(j.take(n)).push(note), _ => jnotes(j.take(n)) }),
{
    assert(j.take(n + 1).drop_last() =~= j.take(n));
}

pub proof fn lemma_journal_grows(j: Seq<Entry>, m: int, n: int)
    requires 0 <= m <= n <= j.len(),
    ensures jcmds(j.take(m)).is_prefix_of(jcmds(j.take(n))), jnotes(j.take(m)).is_prefix_of(jnotes(j.take(n))),
    decreases n - m,
{
    if m < n {
        lemma_journal_grows(j, m, n - 1);
        lemma_journal_at(j, n - 1);
    } else {
        assert(jcmds(j.take(m)).take(jcmds(j.take(m)).len() as int) =~= jcmds(j.take(m)));
        assert(jnotes(j.take(m)).take(jnotes(j.take(m)).len() as int) =~= jnotes(j.take(m)));
    }
}

/// Entries passed over: the attempt's own commands.
pub open spec fn passed(j: Seq<Entry>, m: int, n: int, base: nat) -> bool {
    m <= n && forall|e: int| m <= e < n ==> e >= base && (#[trigger] j[e]) is Cmd
}

pub proof fn lemma_passed(j: Seq<Entry>, m: int, n: int, base: nat)
    requires 0 <= m, passed(j, m, n, base), n <= j.len(),
    ensures jnotes(j.take(n)) == jnotes(j.take(m)),
    decreases n - m,
{
    if m < n { lemma_passed(j, m, n - 1, base); lemma_journal_at(j, n - 1); assert(j[n - 1] is Cmd); }
}

// ---------------------------------------------------------------
// What the runtime keeps
// ---------------------------------------------------------------

/// Message `m` of stream `no` is the start, an answer to an ephemeral read, or the next entry of the journal.
pub open spec fn message_ok(j: Seq<Entry>, s: Stream, no: nat, m: int) -> bool {
    if m == 0 {
        s.marks[0] == 0 && (s.down[0] matches InMsg::Start { known, values, .. } && known == s.base && values is Some)
    } else {
        let (a, b) = (s.marks[m - 1], s.marks[m]);
        ||| s.down[m] is Ephemeral && passed(j, a as int, b as int, s.base) && s.base <= b <= j.len()
        ||| a < b <= j.len() && passed(j, a as int, b - 1, s.base) && told_as(j[b - 1], b - 1 < s.base, no) == Some(s.down[m])
    }
}

/// The journal's length when stream `k + 1` stopped being current.
pub open spec fn stop(r: Runtime, k: int) -> nat { if k == r.streams.len() - 1 { r.journal.len() } else { r.streams[k + 1].base } }

pub open spec fn stream_ok(r: Runtime, k: int) -> bool {
    let s = r.streams[k];
    &&& 1 <= s.base <= stop(r, k) <= r.journal.len()
    &&& s.upto <= stop(r, k)
    &&& s.down.len() == s.marks.len() && s.down.len() >= 1
    &&& s.marks.last() <= s.upto && passed(r.journal, s.marks.last() as int, s.upto as int, s.base)
    &&& forall|m: int| 0 <= m < s.down.len() ==> #[trigger] message_ok(r.journal, s, (k + 1) as nat, m)
    &&& jcmds(r.journal.take(stop(r, k) as int)) == jcmds(r.journal.take(s.base as int)) + s.wrote
}

pub open spec fn rt_ok(r: Runtime) -> bool { forall|k: int| 0 <= k < r.streams.len() ==> #[trigger] stream_ok(r, k) }

pub proof fn lemma_message_kept(j: Seq<Entry>, i: Seq<Entry>, s: Stream, no: nat, m: int)
    requires j.is_prefix_of(i), message_ok(j, s, no, m), m > 0,
    ensures message_ok(i, s, no, m),
{
    let (a, b) = (s.marks[m - 1], s.marks[m]);
    let eph = s.down[m] is Ephemeral && passed(j, a as int, b as int, s.base) && s.base <= b <= j.len();
    let top = if eph { b as int } else { b - 1 };
    assert forall|e: int| a <= e < top implies e >= s.base && (#[trigger] i[e]) is Cmd by { assert(i[e] == j[e]); }
    if !eph { assert(i[b - 1] == j[b - 1]); }
}

/// A stream that is not touched stays as it was when the journal grows.
proof fn lemma_stream_kept(r: Runtime, q: Runtime, k: int)
    requires stream_ok(r, k), 0 <= k < r.streams.len(), k < q.streams.len(), q.streams[k] == r.streams[k], r.journal.is_prefix_of(q.journal),
        stop(q, k) == stop(r, k),
    ensures stream_ok(q, k),
{
    let s = r.streams[k];
    assert forall|m: int| 0 <= m < s.down.len() implies #[trigger] message_ok(q.journal, s, (k + 1) as nat, m) by {
        assert(message_ok(r.journal, s, (k + 1) as nat, m));
        if m > 0 { lemma_message_kept(r.journal, q.journal, s, (k + 1) as nat, m); }
    }
    assert(q.journal.take(stop(r, k) as int) =~= r.journal.take(stop(r, k) as int));
    assert(q.journal.take(s.base as int) =~= r.journal.take(s.base as int));
    assert forall|e: int| s.marks.last() <= e < s.upto implies e >= s.base && (#[trigger] q.journal[e]) is Cmd by { assert(q.journal[e] == r.journal[e]); }
}

pub proof fn lemma_rt_step(r: Runtime, x: RtAct)
    requires rt_ok(r), rt_can(r, x),
    ensures rt_ok(rt_then(r, x)), r.journal.is_prefix_of(rt_then(r, x).journal),
{
    let q = rt_then(r, x);
    let n = r.streams.len() as int;
    assert(r.journal.is_prefix_of(q.journal)) by { assert(q.journal.take(r.journal.len() as int) =~= r.journal); }
    if n > 0 { assert(stream_ok(r, n - 1)); }
    assert forall|k: int| 0 <= k < q.streams.len() implies #[trigger] stream_ok(q, k) by {
        if k < n - 1 || (k == n - 1 && x is Begin) {
            assert(stream_ok(r, k));
            if k < n - 1 { assert(stream_ok(r, k + 1)); }
            lemma_stream_kept(r, q, k);
        } else if k == n - 1 {
            lemma_current(r, x);
        } else {
            lemma_begun(r, x);
        }
    }
}

proof fn lemma_begun(r: Runtime, x: RtAct)
    requires rt_can(r, x), x is Begin,
    ensures stream_ok(rt_then(r, x), r.streams.len() as int),
{
    let q = rt_then(r, x);
    let k = r.streams.len() as int;
    let s = q.streams[k];
    assert(jcmds(q.journal.take(s.base as int)) + s.wrote =~= jcmds(q.journal.take(s.base as int)));
    assert forall|m: int| 0 <= m < s.down.len() implies #[trigger] message_ok(q.journal, s, (k + 1) as nat, m) by {}
}

#[verifier::spinoff_prover]
proof fn lemma_current(r: Runtime, x: RtAct)
    requires rt_can(r, x), !(x is Begin), r.streams.len() > 0, stream_ok(r, r.streams.len() - 1),
    ensures stream_ok(rt_then(r, x), r.streams.len() - 1),
{
    let q = rt_then(r, x);
    let k = r.streams.len() - 1;
    let no = (k + 1) as nat;
    let (s, t) = (r.streams[k], q.streams[k]);
    let (j, i) = (r.journal, q.journal);
    assert(j.is_prefix_of(i)) by { assert(i.take(j.len() as int) =~= j); }
    assert(i.take(i.len() as int) =~= i);
    assert(j.take(j.len() as int) =~= j);
    assert(i.take(s.base as int) =~= j.take(s.base as int));
    if i.len() > j.len() { lemma_journal_at(i, j.len() as int); assert(i.take(j.len() as int) =~= j); }
    assert(jcmds(i.take(stop(q, k) as int)) =~= jcmds(i.take(s.base as int)) + t.wrote);
    assert forall|e: int| s.marks.last() <= e < s.upto implies e >= s.base && (#[trigger] i[e]) is Cmd by { assert(i[e] == j[e]); }
    assert forall|m: int| 0 <= m < t.down.len() implies #[trigger] message_ok(i, t, no, m) by {
        if m < s.down.len() {
            assert(message_ok(j, s, no, m));
            if m > 0 { lemma_message_kept(j, i, s, no, m); }
            assert(t.down[m] == s.down[m] && t.marks[m] == s.marks[m]);
            if m > 0 { assert(t.marks[m - 1] == s.marks[m - 1]); }
        } else {
            let (a, b) = (t.marks[m - 1], t.marks[m]);
            assert(a == s.marks.last());
            if x is Feed {
                assert(b == s.upto + 1);
                assert(passed(i, a as int, b - 1, t.base));
                assert(i[b - 1] == j[s.upto as int]);
                assert(told_as(i[b - 1], b - 1 < t.base, no) == Some(t.down[m]));
            } else {
                assert(x is Answer);
                assert(b == s.upto);
            }
        }
    }
}

} // verus!
