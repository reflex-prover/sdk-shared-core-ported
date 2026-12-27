//! The model has runs in which something happens: an attempt that waits for a timer, takes its result and ends; an attempt that
//! replays the same journal and is told the same; and one whose program has changed, which ends with 570 and writes nothing.
//! The first two run the progress loop of upstream's `docs/sdk-integration.md`. The first is sent away once, asks whether the timer is
//! completed, and awaits it again; the second has the result at once. Both keep to their awaits, so R2 compares them. All three speak version 6:
//! from 7 on an attempt that is sent away would also tell the runtime what it waits for.
use vstd::prelude::*;
use super::types::*;
use super::core::*;
use super::attempt::*;
use super::props::*;
use super::step::lemma_settles_one;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub open spec fn plain(ty: CmdTy) -> Cmd { Cmd { ty, name: seq![], args: seq![], ids: seq![], payload: None, time: 0 } }

/// The timer, as the journal holds it.
pub open spec fn timer() -> Cmd { Cmd { ids: seq![1nat], ..plain(CmdTy::Sleep) } }

pub open spec fn kept_as(u: Cmd) -> InMsg { InMsg::Cmd(Held { ty: u.ty, cmd: Some(u) }) }

pub open spec fn fired() -> InMsg { InMsg::Note(Some(Note { id: NoteId::Completion(1), value: Value::Void })) }

pub open spec fn after(o: Opts, a: Attempt, es: Seq<Event>) -> Attempt
    decreases es.len(),
{
    if es.len() == 0 { a } else { advance(o, after(o, a, es.drop_last()), es.last()) }
}

/// Each event can happen after those before it.
pub open spec fn all_can(o: Opts, a: Attempt, es: Seq<Event>) -> bool
    decreases es.len(),
{
    es.len() == 0 || all_can(o, a, es.drop_last()) && can(o, after(o, a, es.drop_last()), es.last())
}

proof fn lemma_more(o: Opts, a: Attempt, es: Seq<Event>, e: Event)
    requires all_can(o, a, es), can(o, after(o, a, es), e),
    ensures all_can(o, a, es.push(e)), after(o, a, es.push(e)) == advance(o, after(o, a, es), e),
{
    assert(es.push(e).drop_last() =~= es);
}

pub open spec fn begins(known: nat) -> Seq<Event> {
    seq![Event::Receive(InMsg::Start { known, partial: true, values: Some(seq![]), tries: untried() }), Event::Receive(kept_as(plain(CmdTy::Input)))]
}

pub open spec fn sleeps() -> Event { Event::Ask { ask: Ask::Issue { cmd: plain(CmdTy::Sleep), count: 1 }, lax: false, used: Some(timer()) } }

pub open spec fn reads_input() -> Event { Event::Ask { ask: Ask::Input, lax: false, used: Some(plain(CmdTy::Input)) } }

pub open spec fn waits(turns: nat) -> Event { Event::Poll { f: Fut::One(17), turns, end: End::Ready } }

/// The await is called, and there is nothing to be had yet.
pub open spec fn sent_away() -> Event { Event::Poll { f: Fut::One(17), turns: 0, end: End::Wait { input: true, run: false, hint: None } } }

/// `is_completed`.
pub open spec fn asks() -> Event { Event::Peek(17) }

/// The loop from the round in which the await returns: ask, await, ask, take.
pub open spec fn rest(es: Seq<Event>) -> Seq<Event> { es.push(asks()).push(waits(1)).push(asks()).push(Event::Take(17)).push(Event::Stop) }

pub open spec fn live() -> Seq<Event> { rest(begins(1).push(reads_input()).push(sleeps()).push(asks()).push(sent_away()).push(Event::Receive(fired()))) }

pub open spec fn loaded() -> Seq<Event> { begins(3).push(Event::Receive(kept_as(timer()))).push(Event::Receive(fired())).push(reads_input()) }

pub open spec fn replay() -> Seq<Event> { rest(loaded().push(sleeps())) }

pub open spec fn act(op: Op, out: Out, turns: nat) -> Obs { Obs { op, out, turns } }

/// What the program does and is told, by both attempts.
pub open spec fn story() -> Seq<Obs> {
    seq![
        act(Op::Ask(Ask::Input, false), Out::Answer(plain(CmdTy::Input), 17), 0),
        act(Op::Ask(Ask::Issue { cmd: plain(CmdTy::Sleep), count: 1 }, false), Out::Answer(timer(), 17), 0),
        act(Op::Peek(17), Out::Is(false), 0),
        act(Op::Await(Fut::One(17)), Out::Ready, 1),
        act(Op::Peek(17), Out::Is(true), 0),
        act(Op::Take(17), Out::Took(Some(Value::Void)), 0),
        act(Op::Stop, Out::Stopped, 0),
    ]
}

/// The first `n` acts of the story, and what was asked while the await was open. `open`: it is.
pub open spec fn tells(a: Attempt, n: int, open: bool, asked: nat) -> bool {
    &&& a.steady && a.obs == story().take(n) && a.wait == if open { Some((Fut::One(17), 0nat)) } else { None }
    &&& a.meanwhile == Seq::new(asked, |i: int| act(Op::Peek(17), Out::Is(false), 0))
}

/// The program asks for no timer any more, but clears its state.
pub open spec fn changed() -> Seq<Event> { loaded().push(Event::Ask { ask: Ask::Issue { cmd: plain(CmdTy::ClearAllState), count: 0 }, lax: false, used: None }) }

proof fn lemma_begins(o: Opts, no: nat, known: nat) -> (a: Attempt)
    requires known >= 1,
    ensures
        all_can(o, new_attempt(no), begins(known)), a == after(o, new_attempt(no), begins(known)), a.core.eager.values == Map::<Bytes, Option<Bytes>>::empty(),
        a.core == (Core { phase: if known == 1 { Phase::Replay } else { Phase::Loading((known - 1) as nat) }, replay: seq![Held { ty: CmdTy::Input, cmd: Some(plain(CmdTy::Input)) }],
            eager: a.core.eager, ..fresh() }),
        a == (Attempt { core: a.core, given: a.core.replay, received: 2, ..new_attempt(no) }),
{
    reveal_with_fuel(all_can, 3);
    reveal_with_fuel(after, 3);
    let es = begins(known);
    assert(es.drop_last().drop_last() =~= seq![]);
    assert(es.drop_last().last() == es[0]);
    let a = after(o, new_attempt(no), es);
    assert(new_attempt(no).sent + Seq::<OutMsg>::empty() =~= new_attempt(no).sent);
    assert(fresh().replay.push(Held { ty: CmdTy::Input, cmd: Some(plain(CmdTy::Input)) }) =~= seq![Held { ty: CmdTy::Input, cmd: Some(plain(CmdTy::Input)) }]);
    a
}

pub open spec fn done() -> Note { Note { id: NoteId::Completion(1), value: Value::Void } }

/// The program has read its input and done nothing else. The journal has nothing more, or it has the timer and its result.
pub open spec fn at_work(o: Opts, a: Attempt, live: bool) -> bool {
    let c = a.core;
    &&& o == default_opts(6) && a.taken.len() == 0 && a.broke is None && tells(a, 1, false, 0)
    &&& c.handles == fresh().handles && c.next_handle == 17 && c.next_cid == 1 && c.children.len() == 0 && c.ready == fresh().ready && c.reads == fresh().reads
    &&& c.runs == fresh().runs && !c.input_closed
    &&& live ==> c.phase is Live && c.queue == Seq::<Note>::empty() && a.given.len() <= a.issued.len()
    &&& !live ==> a.issued.len() == 1 && a.given.len() == 2 && a.given[1] == (Held { ty: CmdTy::Sleep, cmd: Some(timer()) }) && c.phase is Replay && c.replay == seq![Held { ty: CmdTy::Sleep, cmd: Some(timer()) }] && c.queue == seq![done()]
}

/// The timer has been set.
pub open spec fn asleep(o: Opts, a: Attempt, queue: Seq<Note>) -> bool {
    let c = a.core;
    &&& o == default_opts(6) && a.taken.len() == 0 && a.broke is None
    &&& c.handles == fresh().handles.insert(17, NoteId::Completion(1)) && c.children.len() == 0 && c.ready == fresh().ready && c.reads == fresh().reads
    &&& c.runs == fresh().runs && !c.input_closed
    &&& c.phase is Live && c.queue == queue && a.given.len() <= a.issued.len()
}

/// The await has looked at its result.
pub open spec fn awake(o: Opts, a: Attempt) -> bool { exists|c: Attempt| asleep(o, c, seq![done()]) && a.core == #[trigger] look(c.core) && a.taken.len() == 0 && a.broke is None && a.given.len() <= a.issued.len() }

proof fn lemma_next(n: int)
    requires 0 <= n < 7,
    ensures story().take(n).push(story()[n]) == story().take(n + 1),
{
    assert(story().take(n).push(story()[n]) =~= story().take(n + 1));
}

proof fn lemma_sleeps(o: Opts, a: Attempt, live: bool)
    requires at_work(o, a, live),
    ensures
        can(o, a, sleeps()), asleep(o, advance(o, a, sleeps()), if live { seq![] } else { seq![done()] }), tells(advance(o, a, sleeps()), 2, false, 0),
        advance(o, a, sleeps()).sent == if live { a.sent.push(OutMsg::Cmd(timer())) } else { a.sent },
{
    let ask = Ask::Issue { cmd: plain(CmdTy::Sleep), count: 1 };
    reveal_with_fuel(with_handles, 2);
    assert(numbered(1, 1) =~= seq![1nat]);
    assert(wanted(a.core, ask, timer()) == timer());
    assert(advance(o, a, sleeps()).sent =~= if live { a.sent.push(OutMsg::Cmd(timer())) } else { a.sent });
    lemma_next(1);
}

/// The program asks, and is told no.
proof fn lemma_asks(o: Opts, a: Attempt, queue: Seq<Note>, open: bool)
    requires asleep(o, a, queue), tells(a, if open { 3 } else { 2 }, open, 0),
    ensures can(o, a, asks()), asleep(o, advance(o, a, asks()), queue), tells(advance(o, a, asks()), 3, open, if open { 1 } else { 0 }), advance(o, a, asks()).sent == a.sent,
{
    lemma_settles_one(17);
    lemma_next(2);
    let b = advance(o, a, asks());
    assert(offer(o, a.core, 17) is None);
    assert(b.sent =~= a.sent);
    if open { assert(b.meanwhile =~= Seq::new(1, |i: int| act(Op::Peek(17), Out::Is(false), 0))); }
}

proof fn lemma_sent_away(o: Opts, a: Attempt)
    requires asleep(o, a, seq![]), tells(a, 3, false, 0),
    ensures can(o, a, sent_away()), asleep(o, advance(o, a, sent_away()), seq![]), tells(advance(o, a, sent_away()), 3, true, 0), advance(o, a, sent_away()).sent == a.sent,
{
    let c = a.core;
    let f = Fut::One(17);
    assert(!answered(c));
    assert(turn(o, c, f) is Stuck);
    assert(!startable(o, c, f) && !running(o, c, f));
    let b = advance(o, a, sent_away());
    assert(b.sent =~= a.sent);
    assert(b.issued =~= a.issued);
}

proof fn lemma_fires(o: Opts, a: Attempt)
    requires asleep(o, a, seq![]), tells(a, 3, true, 0),
    ensures ({
        let e = Event::Receive(fired());
        can(o, a, e) && asleep(o, advance(o, a, e), seq![done()]) && advance(o, a, e).sent == a.sent && tells(advance(o, a, e), 3, true, 0)
    }),
{
    let b = advance(o, a, Event::Receive(fired()));
    assert(b.core.queue =~= seq![done()]);
    assert(b.sent =~= a.sent);
}

proof fn lemma_waits(o: Opts, a: Attempt, open: bool, asked: nat)
    requires asleep(o, a, seq![done()]), tells(a, 3, open, asked),
    ensures
        can(o, a, waits(1)), awake(o, advance(o, a, waits(1))), advance(o, a, waits(1)).sent == a.sent, tells(advance(o, a, waits(1)), 4, false, asked),
{
    let c = a.core;
    let f = Fut::One(17);
    let m = look(c);
    assert(!answered(c));
    assert(turn(o, c, f) is Look);
    reveal_with_fuel(goes, 2);
    reveal_with_fuel(goes_out, 2);
    assert(goes(o, c, f, 1) == m);
    assert(turn(o, m, f) is Ready);
    assert(keeps(o, c, f, 1)) by { assert forall|k: nat| k < 1 implies moves(#[trigger] turn(o, goes(o, c, f, k), f)) by { assert(k == 0); } }
    assert(advance(o, a, waits(1)).sent =~= a.sent);
    lemma_next(3);
}

/// The program asks again, is told yes, and takes the result.
proof fn lemma_takes_it(o: Opts, a: Attempt, asked: nat)
    requires awake(o, a), tells(a, 4, false, asked),
    ensures ({
        let b = advance(o, a, asks());
        let d = advance(o, b, Event::Take(17));
        &&& can(o, a, asks()) && can(o, b, Event::Take(17)) && d.taken == seq![Taken { handle: 17, note: done() }] && d.sent == a.sent && tells(d, 6, false, asked)
        &&& d.core.phase is Live && d.broke is None && d.given.len() <= d.issued.len()
    }),
{
    let b = advance(o, a, asks());
    assert(offer(o, a.core, 17) == Some(Value::Void));
    assert(!take_fails(o, a.core, 17));
    let d = advance(o, b, Event::Take(17));
    assert(d.taken =~= seq![Taken { handle: 17, note: done() }]);
    assert(b.sent =~= a.sent);
    assert(d.sent =~= a.sent);
    lemma_next(4);
    lemma_next(5);
}

/// From the point where the program has read its input: it sleeps, waits, and takes the result.
proof fn lemma_story(o: Opts, a0: Attempt, es: Seq<Event>, live: bool) -> (d: Attempt)
    requires all_can(o, a0, es), at_work(o, after(o, a0, es), live),
    ensures ({
        let zs = rest(if live { es.push(sleeps()).push(asks()).push(sent_away()).push(Event::Receive(fired())) } else { es.push(sleeps()) });
        &&& all_can(o, a0, zs) && d == after(o, a0, zs) && d.broke is None && d.taken == seq![Taken { handle: 17, note: done() }]
        &&& d.sent == (if live { after(o, a0, es).sent.push(OutMsg::Cmd(timer())) } else { after(o, a0, es).sent }).push(OutMsg::End)
        &&& tells(d, 7, false, if live { 1 } else { 0 })
    }),
{
    hide(advance);
    hide(can);
    hide(after);
    hide(all_can);
    hide(tells);
    hide(asleep);
    let a = after(o, a0, es);
    lemma_sleeps(o, a, live);
    lemma_more(o, a0, es, sleeps());
    let es1 = es.push(sleeps());
    let es2 = if live {
        lemma_asks(o, after(o, a0, es1), seq![], false);
        lemma_more(o, a0, es1, asks());
        let u = es1.push(asks());
        lemma_sent_away(o, after(o, a0, u));
        lemma_more(o, a0, u, sent_away());
        let v = u.push(sent_away());
        lemma_fires(o, after(o, a0, v));
        lemma_more(o, a0, v, Event::Receive(fired()));
        v.push(Event::Receive(fired()))
    } else { es1 };
    let asked: nat = if live { 1 } else { 0 };
    lemma_asks(o, after(o, a0, es2), seq![done()], live);
    lemma_more(o, a0, es2, asks());
    let es3 = es2.push(asks());
    lemma_waits(o, after(o, a0, es3), live, asked);
    lemma_more(o, a0, es3, waits(1));
    let es4 = es3.push(waits(1));
    lemma_takes_it(o, after(o, a0, es4), asked);
    lemma_more(o, a0, es4, asks());
    let es5 = es4.push(asks());
    lemma_more(o, a0, es5, Event::Take(17));
    let es6 = es5.push(Event::Take(17));
    lemma_stops(o, after(o, a0, es6), asked);
    lemma_more(o, a0, es6, Event::Stop);
    after(o, a0, es6.push(Event::Stop))
}

proof fn lemma_stops(o: Opts, a: Attempt, asked: nat)
    requires a.core.phase is Live, a.broke is None, a.given.len() <= a.issued.len(), tells(a, 6, false, asked),
    ensures can(o, a, Event::Stop), advance(o, a, Event::Stop).sent == a.sent.push(OutMsg::End), advance(o, a, Event::Stop).taken == a.taken, advance(o, a, Event::Stop).broke is None,
        tells(advance(o, a, Event::Stop), 7, false, asked),
{
    assert(advance(o, a, Event::Stop).sent =~= a.sent.push(OutMsg::End));
    lemma_next(6);
}

/// The program that has changed.
proof fn lemma_changed(o: Opts, a: Attempt)
    requires at_work(o, a, false), a.sent.len() == 0,
    ensures ({
        let e = changed().last();
        can(o, a, e) && advance(o, a, e).broke is Some && advance(o, a, e).sent == error(o, 570)
    }),
{
    let e = changed().last();
    assert(verdict(o, a.core, Ask::Issue { cmd: plain(CmdTy::ClearAllState), count: 0 }, false) == Some(570nat));
    assert(advance(o, a, e).sent =~= error(o, 570));
}

/// The attempt that wrote the journal, its replay, and a program that has changed.
pub proof fn example() -> (r: (Attempt, Attempt, Attempt))
    ensures ({
        let o = default_opts(6);
        let took = seq![Taken { handle: 17, note: Note { id: NoteId::Completion(1), value: Value::Void } }];
        &&& all_can(o, new_attempt(1), live()) && r.0 == after(o, new_attempt(1), live())
        &&& r.0.taken == took && r.0.sent == seq![OutMsg::Cmd(timer()), OutMsg::End]
        &&& all_can(o, new_attempt(2), replay()) && r.1 == after(o, new_attempt(2), replay())
        &&& r.1.taken == took && r.1.sent == seq![OutMsg::End]
        // R2 speaks of both, although the first had to wait and asked while it did
        &&& r.0.steady && r.1.steady && r.0.meanwhile == seq![Obs { op: Op::Peek(17), out: Out::Is(false), turns: 0 }] && r.0.obs == r.1.obs && r.0.obs == story()
        &&& all_can(o, new_attempt(3), changed()) && r.2 == after(o, new_attempt(3), changed())
        &&& r.2.broke is Some && r.2.sent == error(o, 570) && commands(r.2.sent).len() == 0
    }),
{
    hide(advance);
    hide(can);
    hide(after);
    hide(all_can);
    let o = default_opts(6);
    lemma_first(o);
    let x = lemma_story(o, new_attempt(1), begins(1).push(reads_input()), true);
    assert(x.sent =~= seq![OutMsg::Cmd(timer()), OutMsg::End]);
    assert(x.meanwhile =~= seq![Obs { op: Op::Peek(17), out: Out::Is(false), turns: 0 }]);
    assert(story().take(7) =~= story());
    // the journal: the input, the timer, its result
    let _ = lemma_loaded(o, 2);
    let y = lemma_story(o, new_attempt(2), loaded(), false);
    assert(y.sent =~= seq![OutMsg::End]);
    let w = lemma_loaded(o, 3);
    lemma_changed(o, w);
    lemma_more(o, new_attempt(3), loaded(), changed().last());
    let z = after(o, new_attempt(3), changed());
    reveal_with_fuel(commands, 2);
    (x, y, z)
}

proof fn lemma_first(o: Opts)
    requires o == default_opts(6),
    ensures all_can(o, new_attempt(1), begins(1).push(reads_input())), at_work(o, after(o, new_attempt(1), begins(1).push(reads_input())), true),
        after(o, new_attempt(1), begins(1).push(reads_input())).sent.len() == 0,
{
    hide(advance);
    hide(can);
    hide(after);
    hide(all_can);
    let a = lemma_begins(o, 1, 1);
    lemma_reads(o, a);
    lemma_more(o, new_attempt(1), begins(1), reads_input());
}

/// The input is all that the journal has.
#[verifier::spinoff_prover]
proof fn lemma_reads(o: Opts, a: Attempt)
    requires o == default_opts(6), filling(a, 1, 0, seq![held_input()], seq![]),
    ensures can(o, a, reads_input()), at_work(o, advance(o, a, reads_input()), true), advance(o, a, reads_input()).sent.len() == 0,
{
    let b = advance(o, a, reads_input());
    assert(b.core.replay =~= Seq::<Held>::empty());
    reveal_with_fuel(with_handles, 2);
    lemma_begun(b);
}

/// The first act of the story.
proof fn lemma_begun(a: Attempt)
    requires a.steady, a.wait is None, a.meanwhile.len() == 0, a.obs.len() == 1, a.obs[0] == story()[0],
    ensures tells(a, 1, false, 0),
{
    assert(a.obs =~= story().take(1));
    assert(a.meanwhile =~= Seq::new(0, |i: int| act(Op::Peek(17), Out::Is(false), 0)));
}

/// The journal arrives: `n` entries are still to come.
pub open spec fn filling(a: Attempt, no: nat, n: nat, replay: Seq<Held>, queue: Seq<Note>) -> bool {
    &&& a.core == (Core { phase: if n == 0 { Phase::Replay } else { Phase::Loading(n) }, replay, queue, eager: a.core.eager, ..fresh() })
    &&& a.given == replay && a.issued.len() == 0 && a.taken.len() == 0 && a.broke is None && a.sent.len() == 0
    &&& a.steady && a.wait is None && a.meanwhile.len() == 0 && a.obs.len() == 0
}

pub open spec fn held_input() -> Held { Held { ty: CmdTy::Input, cmd: Some(plain(CmdTy::Input)) } }

pub open spec fn held_timer() -> Held { Held { ty: CmdTy::Sleep, cmd: Some(timer()) } }

proof fn lemma_timer_comes(o: Opts, a: Attempt, no: nat)
    requires filling(a, no, 2, seq![held_input()], seq![]),
    ensures can(o, a, Event::Receive(kept_as(timer()))), filling(advance(o, a, Event::Receive(kept_as(timer()))), no, 1, seq![held_input(), held_timer()], seq![]),
{
    let b = advance(o, a, Event::Receive(kept_as(timer())));
    assert(b.given =~= seq![held_input(), held_timer()]);
    assert(b.core.replay =~= seq![held_input(), held_timer()]);
}

proof fn lemma_result_comes(o: Opts, a: Attempt, no: nat)
    requires filling(a, no, 1, seq![held_input(), held_timer()], seq![]),
    ensures can(o, a, Event::Receive(fired())), filling(advance(o, a, Event::Receive(fired())), no, 0, seq![held_input(), held_timer()], seq![done()]),
{
    assert(advance(o, a, Event::Receive(fired())).core.queue =~= seq![done()]);
}

proof fn lemma_input_read(o: Opts, a: Attempt, no: nat)
    requires o == default_opts(6), filling(a, no, 0, seq![held_input(), held_timer()], seq![done()]),
    ensures can(o, a, reads_input()), at_work(o, advance(o, a, reads_input()), false), advance(o, a, reads_input()).sent.len() == 0,
{
    let b = advance(o, a, reads_input());
    assert(a.core.replay[0] == held_input());
    assert(b.core.replay =~= seq![held_timer()]);
    reveal_with_fuel(with_handles, 2);
    lemma_begun(b);
}

proof fn lemma_loaded(o: Opts, no: nat) -> (a: Attempt)
    requires o == default_opts(6),
    ensures all_can(o, new_attempt(no), loaded()), a == after(o, new_attempt(no), loaded()), at_work(o, a, false), a.sent.len() == 0,
{
    hide(advance);
    hide(can);
    hide(after);
    hide(all_can);
    let n = new_attempt(no);
    let a = lemma_begins(o, no, 3);
    let e1 = begins(3);
    lemma_timer_comes(o, a, no);
    lemma_more(o, n, e1, Event::Receive(kept_as(timer())));
    let e2 = e1.push(Event::Receive(kept_as(timer())));
    lemma_result_comes(o, after(o, n, e2), no);
    lemma_more(o, n, e2, Event::Receive(fired()));
    let e3 = e2.push(Event::Receive(fired()));
    lemma_input_read(o, after(o, n, e3), no);
    lemma_more(o, n, e3, reads_input());
    after(o, n, loaded())
}

} // verus!
