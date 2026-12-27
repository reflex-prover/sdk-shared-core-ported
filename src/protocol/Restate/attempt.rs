//! One attempt with its history, and its actions. The history is what crossed the attempt's boundary: what the runtime
//! sent, what was sent to it, what the program asked and what it was told. The property (`props`) speaks of the history.
use vstd::prelude::*;
use super::types::*;
use super::core::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// What the program does at the boundary of an attempt.
pub enum Op {
    /// A call, and whether it waives the check of its payload.
    Ask(Ask, bool),
    /// A handle for a signal by name, or for an awakeable.
    Listen(Option<Bytes>),
    Await(Fut),
    Take(nat),
    /// Whether a handle is completed.
    Peek(nat),
    Stop,
}

/// What it is told.
pub enum Out {
    /// The command that answers, and the first of the new handles.
    Answer(Cmd, nat),
    Handle(nat),
    Ready,
    Cancelled,
    Took(Option<Value>),
    Is(bool),
    Stopped,
}

pub struct Obs {
    pub op: Op,
    pub out: Out,
    /// The turns an await took.
    pub turns: nat,
}

/// A delivery handed to the program.
pub struct Taken {
    pub handle: nat,
    pub note: Note,
}

pub struct Attempt {
    /// The request that carries it: the streams of an invocation are numbered from 1.
    pub no: nat,
    pub core: Core,
    /// The await that is open: the program was sent away from it before it settled. And the turns it has taken.
    pub wait: Option<(Fut, nat)>,
    // ---- history ----
    /// The commands of the journal the runtime sent.
    pub given: Seq<Held>,
    /// The notifications it sent, in order.
    pub arrived: Seq<Note>,
    /// How many of them the await point has passed.
    pub seen: nat,
    /// The commands that answered the program's calls, in order.
    pub issued: Seq<Cmd>,
    /// The state reads answered from what the attempt knew.
    pub local: Seq<Note>,
    /// Every handle made, and what it stands for.
    pub names: Map<nat, NoteId>,
    pub taken: Seq<Taken>,
    /// What the program did and was told, but for what it asked about an open await.
    pub obs: Seq<Obs>,
    /// What it asked about an open await, and was told (`aside`).
    pub meanwhile: Seq<Obs>,
    pub sent: Seq<OutMsg>,
    /// The messages received.
    pub received: nat,
    /// The error the attempt ended with.
    pub failed: Option<nat>,
    /// What the program did that the journal does not hold.
    pub broke: Option<Op>,
    /// The program has returned to every await that it was sent away from, and asked nothing else in between but whether that await has settled
    /// (`keeps_await`): "The SDK should call do_progress again after any of notify_input/notify_input_closed/propose_run_completion are called"
    /// (upstream `AwaitResponse`). The progress loop of upstream's `docs/sdk-integration.md` does this.
    pub steady: bool,
}

pub open spec fn new_attempt(no: nat) -> Attempt {
    Attempt {
        no, core: fresh(), wait: None, given: seq![], arrived: seq![], seen: 0, issued: seq![], local: seq![],
        names: fresh().handles, taken: seq![], obs: seq![], meanwhile: seq![], sent: seq![], received: 0, failed: None, broke: None, steady: true,
    }
}

pub enum Event {
    Receive(InMsg),
    CloseInput,
    /// `used` answers the call; `None`: the replay fails.
    Ask { ask: Ask, lax: bool, used: Option<Cmd> },
    Listen(Option<Bytes>),
    /// One call at the await point `f`: `turns` turns, then `end`.
    Poll { f: Fut, turns: nat, end: End },
    Take(nat),
    Peek(nat),
    Stop,
    /// The closure of the run `handle` finished with `value`.
    Propose { handle: nat, value: Value },
    /// The caller, or a check of its arguments, ends the attempt with an error.
    Raise { code: nat, behavior: Behavior, delay: Option<nat> },
    /// An ephemeral read of `key`.
    Read(Bytes),
    /// Its answer is taken.
    TakeRead(nat),
}

/// The await point `f` waits only while the handle `h` is not completed, whatever has arrived: `h` itself, or a child of a race.
pub open spec fn settles(f: Fut, h: nat) -> bool { forall|c: Core| #[trigger] eval(c, f) is Pending ==> state_of(c, h) is Pending }

/// Whether the program keeps to its await while it is open. In between it may ask about a handle that would settle the await. It is told no
/// (`told_no`), which is what the open await has told it already.
pub open spec fn keeps_await(a: Attempt, e: Event) -> bool {
    match (a.wait, e) {
        (None, _) | (_, Event::Receive(_)) | (_, Event::CloseInput) | (_, Event::Propose { .. }) | (_, Event::Raise { .. })
        | (_, Event::Read(_)) | (_, Event::TakeRead(_)) => true,
        (Some((g, _)), Event::Poll { f, .. }) => f == g,
        (Some((g, _)), Event::Peek(h) | Event::Take(h)) => settles(g, h),
        _ => false,
    }
}

/// The program asks about the await that is open.
pub open spec fn aside(a: Attempt, e: Event) -> bool { a.wait is Some && (e is Peek || e is Take) && keeps_await(a, e) }

/// The await point `f` waits, or the program is owed a cancellation, which is told before anything else.
pub open spec fn unsettled(o: Opts, c: Core, f: Fut) -> bool { eval(c, f) is Pending || cancelling(o, c) }

/// The await that is open after a call at `f`. An answered ephemeral read comes before everything else, so that the call may end before the await
/// was looked at. If the await was not open and has settled, the program was told nothing of it: it is as if it had not called.
pub open spec fn left_open(o: Opts, a: Attempt, f: Fut, turns: nat, end: End) -> Option<(Fut, nat)> {
    if end is Ready || end is Cancelled || (end is Read && a.wait is None && !unsettled(o, a.core, f)) { None } else { Some((f, turns_of(a) + turns)) }
}

pub open spec fn answered(c: Core) -> bool { exists|i: nat| #[trigger] c.reads.dom().contains(i) && c.reads[i] is Some }

pub open spec fn turns_of(a: Attempt) -> nat { match a.wait { Some((_, n)) => n, None => 0 } }

pub open spec fn can(o: Opts, a: Attempt, e: Event) -> bool {
    let c = a.core;
    match e {
        Event::Receive(_) | Event::CloseInput => true,
        Event::Ask { ask, lax, used } => runs_code(c) && issuable(ask) && match used { Some(u) => answers(o, c, ask, lax, u), None => verdict(o, c, ask, lax) is Some },
        Event::Listen(_) | Event::Take(_) | Event::Peek(_) | Event::Stop => runs_code(c),
        Event::Poll { f, turns, end } => {
            &&& runs_code(c)
            &&& if c.phase is Live && answered(c) {
                    turns == 0 && match end { End::Read(i) => c.reads.dom().contains(i) && c.reads[i] is Some, _ => false }
                } else { keeps(o, c, f, turns) && ends(o, goes(o, c, f, turns), f, end) }
        },
        Event::Propose { handle, value } => c.phase is Live && c.runs.dom().contains(handle) && c.runs[handle] && c.handles.dom().contains(handle)
            && c.handles[handle] is Completion && (value is Bytes || value is Failure),
        Event::Raise { .. } => !(c.phase is Over),
        Event::Read(_) => runs_code(c),
        Event::TakeRead(_) => c.phase is Live,
    }
}

pub open spec fn op_of(e: Event) -> Op {
    match e { Event::Ask { ask, lax, .. } => Op::Ask(ask, lax), Event::Poll { f, .. } => Op::Await(f), _ => Op::Stop }
}

/// With commands left, a mismatch (including a child cancellation), an unsettled await
/// (including a missing child id), or an early end.
pub open spec fn diverges(o: Opts, a: Attempt, e: Event) -> bool {
    let i = a.issued.len();
    &&& runs_code(a.core) && i < a.given.len()
    &&& match e {
        Event::Ask { ask, lax, .. } => !type_fits(ask, a.given[i as int].ty) || (a.given[i as int].cmd matches Some(held)
            && !agrees(wanted(a.core, ask, held), held, lax || o.lax)),
        Event::Poll { f, turns, .. } => turn(o, goes(o, a.core, f, turns), f) == Turn::Fail(mismatch()),
        Event::Stop => true,
        _ => false,
    }
}

/// What the event sends.
pub open spec fn outputs(o: Opts, a: Attempt, e: Event) -> Seq<OutMsg> {
    let c = a.core;
    match e {
        Event::Receive(m) => receive_out(o, c, m),
        Event::CloseInput => close_out(o, c),
        Event::Ask { ask, lax, used } => match used { Some(u) => issued_out(c, u), None => error(o, verdict(o, c, ask, lax)->Some_0) },
        Event::Poll { f, turns, end } => goes_out(o, c, f, turns) + ended_out(o, end),
        Event::Take(h) => if offer(o, c, h) is Some && take_fails(o, c, h) { error(o, violation()) } else { seq![] },
        // "the SDK cannot replay the journal because its contents diverge from what user code expects"
        Event::Stop => if c.phase is Live { seq![OutMsg::End] } else if c.replay.len() > 0 { error(o, mismatch()) } else { error(o, violation()) },
        Event::Propose { handle, value } => seq![OutMsg::Propose { id: c.handles[handle]->Completion_0, value, ack: o.ver >= 7 }],
        Event::Raise { code, behavior: b, delay } => seq![OutMsg::Error { code, behavior: if code == mismatch() && o.ver >= 7 { o.on_mismatch } else { b }, delay }],
        Event::Read(key) => if c.phase is Replay { error(o, mismatch()) } else if known_value(c.eager, key) is Some { seq![] }
            else if c.input_closed { error(o, internal()) } else { seq![OutMsg::EphemeralGet { id: c.next_read, key }] },
        _ => seq![],
    }
}

pub open spec fn error_of(o: Opts, a: Attempt, e: Event) -> Option<nat> {
    let out = outputs(o, a, e);
    if out.len() > 0 { match out.last() { OutMsg::Error { code, .. } => Some(code), _ => None } } else { None }
}

pub open spec fn core_after(o: Opts, c: Core, e: Event) -> Core {
    match e {
        Event::Receive(m) => receive(c, m),
        Event::CloseInput => close(c),
        Event::Ask { ask, lax, used } => match used { Some(u) => issued(o, c, ask, u), None => over(c) },
        Event::Listen(name) => listen(c, name),
        Event::Poll { f, turns, end } => ended(goes(o, c, f, turns), end),
        Event::Take(h) => if offer(o, c, h) is Some { took(o, c, h) } else { c },
        Event::Peek(_) => c,
        Event::Stop => over(c),
        Event::Propose { handle, value } => Core {
            runs: c.runs.remove(handle),
            proposed: if o.ver >= 7 { c.proposed.insert(c.handles[handle]->Completion_0, value) } else { c.proposed }, ..c },
        Event::Raise { .. } => over(c),
        Event::Read(key) => if c.phase is Replay || (known_value(c.eager, key) is None && c.input_closed) { over(c) }
            else { Core { reads: c.reads.insert(c.next_read, known_value(c.eager, key)), next_read: c.next_read + 1, ..c } },
        Event::TakeRead(i) => if c.reads.dom().contains(i) && c.reads[i] is Some { Core { reads: c.reads.remove(i), ..c } } else { c },
    }
}

/// The turns of an await are an op of the program only once it returns to it.
pub open spec fn observed(o: Opts, a: Attempt, e: Event) -> Option<Obs> {
    let c = a.core;
    match e {
        Event::Ask { ask, lax, used: Some(u) } => Some(Obs { op: Op::Ask(ask, lax), out: Out::Answer(u, c.next_handle), turns: 0 }),
        Event::Listen(name) => Some(Obs { op: Op::Listen(name), out: Out::Handle(c.next_handle), turns: 0 }),
        Event::Poll { f, turns, end: End::Ready } => Some(Obs { op: Op::Await(f), out: Out::Ready, turns: turns_of(a) + turns }),
        Event::Poll { f, turns, end: End::Cancelled } => Some(Obs { op: Op::Await(f), out: Out::Cancelled, turns: turns_of(a) + turns }),
        Event::Take(h) => if offer(o, c, h) is Some && take_fails(o, c, h) { None }
            else { Some(Obs { op: Op::Take(h), out: Out::Took(offer(o, c, h)), turns: 0 }) },
        Event::Peek(h) => Some(Obs { op: Op::Peek(h), out: Out::Is(offer(o, c, h) is Some), turns: 0 }),
        Event::Stop => if c.phase is Live { Some(Obs { op: Op::Stop, out: Out::Stopped, turns: 0 }) } else { None },
        _ => None,
    }
}

/// The commands that `n` turns issue.
pub open spec fn killed(o: Opts, c: Core, f: Fut, n: nat) -> Seq<Cmd>
    decreases n,
{
    if n == 0 { seq![] } else {
        let k = killed(o, c, f, (n - 1) as nat);
        match turn(o, goes(o, c, f, (n - 1) as nat), f) { Turn::Kill(t) => k.push(kill_cmd(goes(o, c, f, (n - 1) as nat), t)), _ => k }
    }
}

pub open spec fn delivery(c: Core, h: nat) -> Taken {
    Taken { handle: h, note: Note { id: c.handles[h], value: c.ready[c.handles[h]][0] } }
}

pub open spec fn advance(o: Opts, a: Attempt, e: Event) -> Attempt {
    let c = a.core;
    let d = core_after(o, c, e);
    let b = Attempt {
        core: d,
        obs: match observed(o, a, e) { Some(x) if !aside(a, e) => a.obs.push(x), _ => a.obs },
        meanwhile: match observed(o, a, e) { Some(x) if aside(a, e) => a.meanwhile.push(x), _ => a.meanwhile },
        sent: a.sent + outputs(o, a, e),
        failed: if a.failed is Some { a.failed } else { error_of(o, a, e) },
        broke: if diverges(o, a, e) { Some(op_of(e)) } else { a.broke },
        steady: a.steady && keeps_await(a, e),
        ..a
    };
    match e {
        Event::Receive(m) => Attempt {
            received: a.received + 1,
            arrived: match note_of(c, m) { Some(n) => a.arrived.push(n), None => a.arrived },
            given: match m { InMsg::Cmd(h) if c.phase is Loading => a.given.push(h), _ => a.given }, ..b },
        Event::Ask { ask, used: Some(u), .. } => Attempt {
            issued: a.issued.push(u),
            names: with_handles(a.names, c.next_handle, c.next_cid, result_count(ask)),
            local: if eager_ty(u.ty) { a.local.push(Note { id: NoteId::Completion(c.next_cid), value: u.payload->Some_0 }) } else { a.local }, ..b },
        Event::Listen(name) => Attempt { names: a.names.insert(c.next_handle, d.handles[c.next_handle]), ..b },
        Event::Poll { f, turns, end } => {
            let m = goes(o, c, f, turns);
            Attempt {
                seen: (a.seen + c.queue.len() - m.queue.len()) as nat,
                issued: a.issued + killed(o, c, f, turns),
                taken: if end is Cancelled { a.taken.push(delivery(m, cancel_handle())) } else { a.taken },
                wait: left_open(o, a, f, turns, end), ..b }
        },
        Event::Take(h) => if offer(o, c, h) is Some && !take_fails(o, c, h) { Attempt { taken: a.taken.push(delivery(c, h)), ..b } } else { b },
        _ => b,
    }
}

} // verus!
