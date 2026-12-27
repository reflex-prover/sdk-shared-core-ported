//! One endpoint: the state machine of the attempt that runs, and the ghost journal of all that ran. The host calls these
//! functions in any order, with any arguments, and gives an attempt up at any time.
use std::collections::VecDeque;
use vstd::prelude::*;
use super::async_results_state::*;
use super::base::*;
use super::calls::*;
use super::context::AwaitingOnPolicy;
use super::errors::*;
use super::input::{late, plainly};
use super::messages::*;
use super::progress::*;
use super::runs::*;
use super::vm::*;
use super::vm_log::*;
use crate::protocol::ghost_log_core::{lemma_log_grows_refl, lemma_log_grows_trans, log_grows};
use crate::protocol::ghost_log_io::{recvd_gains, recvd_same, sent_gains, sent_same};
use crate::protocol::Restate::types::{Arg, Behavior, Bytes, CmdTy, Fut, InMsg, NoteId, OutMsg, Opts, Value};
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;
use crate::protocol::Restate::system::*;
use crate::protocol::Restate::proto::RestateP;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub struct Endpoint {
    pub vm: CoreVM,
    pub journal: Journal,
}

/// A command the program asks for.
pub enum Syscall {
    SetState { key: Octets, value: Octets, name: Option<Octets>, unstable: bool },
    ClearState { key: Octets, name: Option<Octets> },
    ClearAllState { name: Option<Octets> },
    GetState { key: Octets, name: Option<Octets>, unstable: bool },
    GetStateKeys { name: Option<Octets> },
    Sleep { name: Octets, wake_up_time: u128 },
    Call { target: CallTarget, input: Octets, name: Option<Octets>, unstable: bool },
    Send { target: CallTarget, input: Octets, delay: Option<u128>, name: Option<Octets>, unstable: bool },
    CompleteAwakeable { id: Octets, value: NonEmptyValue, unstable: bool },
    CompleteSignal { target: Octets, name: Octets, value: NonEmptyValue },
    GetPromise { key: Octets },
    PeekPromise { key: Octets },
    CompletePromise { key: Octets, value: NonEmptyValue, unstable: bool },
    CancelInvocation { target: Octets },
    AttachInvocation { target: Target },
    GetInvocationOutput { target: Target },
    WriteOutput { value: NonEmptyValue, unstable: bool },
    Run { name: Octets },
}

pub enum Answer {
    Done,
    Handle(u32),
    /// The invocation id, and the result.
    Handles(u32, u32),
    /// Whether the run has a result already.
    Run(RunHandle),
}

pub open spec fn handles_of(a: Answer) -> Seq<nat> {
    match a {
        Answer::Done => seq![],
        Answer::Handle(h) => seq![h as nat],
        Answer::Handles(g, h) => seq![g as nat, h as nat],
        Answer::Run(r) => seq![r.handle as nat],
    }
}

/// The call, and whether it waives the check of its payload.
pub open spec fn ask_of(c: Syscall) -> (Ask, bool) {
    match c {
        Syscall::SetState { key, value, name, unstable } => (issue(CmdTy::SetState, named(name.m()), seq![Arg::Text(key.m())], Some(Value::Bytes(value.m())), 0), unstable),
        Syscall::ClearState { key, name } => (issue(CmdTy::ClearState, named(name.m()), seq![Arg::Text(key.m())], None, 0), false),
        Syscall::ClearAllState { name } => (issue(CmdTy::ClearAllState, named(name.m()), seq![], None, 0), false),
        Syscall::GetState { key, name, unstable } => (Ask::Get { key: key.m(), name: named(name.m()) }, unstable),
        Syscall::GetStateKeys { name } => (Ask::GetKeys { name: named(name.m()) }, false),
        Syscall::Sleep { name, wake_up_time } => (issue(CmdTy::Sleep, name.m(), seq![], None, wake_up_time as nat), false),
        Syscall::Call { target, input, name, unstable } => (issue(CmdTy::Call, named(name.m()), target_of(target), Some(Value::Bytes(input.m())), 0), unstable),
        Syscall::Send { target, input, delay, name, unstable } =>
            (issue(CmdTy::OneWayCall, named(name.m()), target_of(target), Some(Value::Bytes(input.m())), match delay { Some(d) => d as nat, None => 0 }), unstable),
        Syscall::CompleteAwakeable { id, value, unstable } => (issue(CmdTy::CompleteAwakeable, seq![], seq![Arg::Text(id.m())], Some(value.m()), 0), unstable),
        Syscall::CompleteSignal { target, name, value } =>
            (issue(CmdTy::SendSignal, seq![], seq![Arg::Text(target.m()), Arg::Text(name.m())], Some(value.m()), 0), false),
        Syscall::GetPromise { key } => (issue(CmdTy::GetPromise, seq![], seq![Arg::Text(key.m())], None, 0), false),
        Syscall::PeekPromise { key } => (issue(CmdTy::PeekPromise, seq![], seq![Arg::Text(key.m())], None, 0), false),
        Syscall::CompletePromise { key, value, unstable } => (issue(CmdTy::CompletePromise, seq![], seq![Arg::Text(key.m())], Some(value.m()), 0), unstable),
        Syscall::CancelInvocation { target } => (cancel_ask(target.m()), false),
        Syscall::AttachInvocation { target } => (issue(CmdTy::AttachInvocation, seq![], target.m(), None, 0), false),
        Syscall::GetInvocationOutput { target } => (issue(CmdTy::GetInvocationOutput, seq![], target.m(), None, 0), false),
        Syscall::WriteOutput { value, unstable } => (issue(CmdTy::Output, seq![], seq![], Some(value.m()), 0), unstable),
        Syscall::Run { name } => (issue(CmdTy::Run, name.m(), seq![], None, 0), false),
    }
}

/// What the transport's decoder makes of the octets that arrive.
pub enum Frame {
    Message(Message),
    Malformed(Error),
}

// ---------------------------------------------------------------
// What a call did, by the event it stands for
// ---------------------------------------------------------------

/// Room for the numbers of a call is looked for first, also when the attempt is over. If the counters are near their end, the call is refused
/// with 500. Else there is only the reason of its own.
pub open spec fn roomy(x: CoreVM, why: Option<nat>) -> Option<nat> { if x.room() { why } else { Some(500) } }

/// The call is refused if there is a reason (`bar`) or if the program does not run, and only then. Else the journal answers it, or the attempt fails.
pub open spec fn asked_it(x: CoreVM, ask: Ask, lax: bool, ok: bool, e: Option<Event>) -> bool {
    let c = x.core();
    let why = roomy(x, bar(x.opts(), c, ask));
    if why is Some || !runs_code(c) { !ok && refuses(c, e, why) }
    else { e matches Some(Event::Ask { ask: a, lax: l, used }) && a == ask && l == lax && ok == used is Some }
}

pub open spec fn awaited_it(c: Core, f: Fut, r: Result<AwaitResponse, Error>, e: Option<Event>) -> bool {
    if runs_code(c) { e matches Some(Event::Poll { f: g, end, .. }) && g == f && says_end(r, end) } else { r is Err && refuses(c, e, None) }
}

pub open spec fn took_it(o: Opts, c: Core, h: nat, r: Result<Option<NotificationResult>, Error>, e: Option<Event>) -> bool {
    &&& if runs_code(c) { e == Some(Event::Take(h)) && r is Err == (offer(o, c, h) is Some && take_fails(o, c, h)) } else { r is Err && refuses(c, e, None) }
    &&& r matches Ok(v) ==> v.m() == offer(o, c, h)
}

pub open spec fn listened(x: CoreVM, name: Option<Bytes>, ok: bool, e: Option<Event>) -> bool {
    if !x.room() || !runs_code(x.core()) { !ok && refuses(x.core(), e, roomy(x, None)) } else { ok && e == Some(Event::Listen(name)) }
}

pub open spec fn read_it(x: CoreVM, key: Bytes, r: Result<u32, Error>, e: Option<Event>) -> bool {
    &&& read_done(x.core(), key, roomy(x, read_bar(x.opts())), r is Ok, e)
    &&& r matches Ok(i) ==> i == x.core().next_read
}

pub open spec fn read_taken(c: Core, i: nat, r: Result<Option<NotificationResult>, Error>, e: Option<Event>) -> bool {
    match r {
        Ok(v) => c.phase is Live && e == Some(Event::TakeRead(i)) && v.m() == (if c.reads.dom().contains(i) { c.reads[i] } else { None }),
        Err(_) => !(c.phase is Live) && refuses(c, e, take_bar(c)),
    }
}

/// The acts of an endpoint, one after the other.
pub open spec fn after_acts(o: Opts, s: Sdk, xs: Seq<Act>) -> Sdk
    decreases xs.len(),
{
    if xs.len() == 0 { s } else { then(o, after_acts(o, s, xs.drop_last()), xs.last()) }
}

/// The specification allows each of them.
pub open spec fn all_may(o: Opts, s: Sdk, xs: Seq<Act>) -> bool
    decreases xs.len(),
{
    xs.len() > 0 ==> all_may(o, s, xs.drop_last()) && may(o, after_acts(o, s, xs.drop_last()), xs.last())
}

/// What they take in.
pub open spec fn all_gained(me: int, xs: Seq<Act>) -> Seq<Packet>
    decreases xs.len(),
{
    if xs.len() == 0 { seq![] } else { all_gained(me, xs.drop_last()) + gained(me, xs.last()) }
}

pub open spec fn raise(e: Error) -> Event { Event::Raise { code: e.m().0, behavior: e.m().1, delay: e.m().2 } }

pub open spec fn read_as(f: Frame, x: Act) -> bool {
    match f {
        Frame::Message(m) => x is Hear && x->msg == m.m(),
        Frame::Malformed(e) => x == Act::Do(raise(e)),
    }
}

/// The acts `xs` are what the frames say, as far as they were read.
pub open spec fn frames_read(frames: Seq<Frame>, xs: Seq<Act>) -> bool {
    xs.len() <= frames.len() && forall|i: int| 0 <= i < xs.len() ==> read_as(frames[i], #[trigger] xs[i])
}

/// The error that the frame `f` leaves in an attempt that was over without one.
pub open spec fn late_frame(o: Opts, f: Frame) -> Option<(nat, Behavior, Option<nat>)> {
    match f { Frame::Message(m) => plainly(late(m.m())), Frame::Malformed(e) => Some(rated(o, e)) }
}

/// The error that the frames leave: that of the first which leaves one.
pub open spec fn late_error(o: Opts, frames: Seq<Frame>) -> Option<(nat, Behavior, Option<nat>)>
    decreases frames.len(),
{
    if frames.len() == 0 { None } else if late_frame(o, frames[0]) is Some { late_frame(o, frames[0]) } else { late_error(o, frames.drop_first()) }
}

impl Endpoint {
    pub open spec fn core(&self) -> Core { self.vm.core() }

    pub open spec fn inv(&self) -> bool {
        &&& self.journal.inv() && self.vm.wf()
        &&& self.vm.core() == self.journal.sdk().cur.core && self.vm.opts() == self.journal.opts()
        &&& self.vm.out() == self.journal.waiting()
        // the error that the attempt sent, if it sent one, is the one it keeps
        &&& self.journal.sdk().cur.failed matches Some(code) ==> (self.vm.ending() matches Some(e) && e.0 == code)
    }

    /// The error that ended the attempt is kept, and it is the one that was sent.
    pub open spec fn kept(&self, old: Endpoint) -> bool { ends_once(old.vm, self.vm) }

    /// The histories only grow.
    pub open spec fn later(&self, old: Endpoint) -> bool {
        &&& self.inv() && self.journal.log@.consts() == old.journal.log@.consts()
        &&& log_grows::<RestateP>(old.journal.log@@, self.journal.log@@)
        &&& old.journal.received@@.is_prefix_of(self.journal.received@@) && old.journal.sent@@.is_prefix_of(self.journal.sent@@)
    }

    /// The call was the event `e`, or left everything as it was.
    pub open spec fn did(&self, old: Endpoint, e: Option<Event>) -> bool {
        &&& self.later(old) && self.kept(old)
        &&& match e { None => self.journal == old.journal && self.core() == old.core(), Some(e) => !(e is Receive) && self.journal.did(old.journal, Act::Do(e)) }
    }

    /// The acts `xs`, and nothing else, happened. Nothing has left, and nothing that waits is lost.
    pub open spec fn acted(&self, old: Endpoint, xs: Seq<Act>) -> bool {
        &&& self.kept(old)
        &&& self.journal.sdk() == after_acts(old.journal.opts(), old.journal.sdk(), xs) && all_may(old.journal.opts(), old.journal.sdk(), xs)
        &&& self.journal.flushed@ == old.journal.flushed@
        &&& recvd_gains(old.journal.received@@, self.journal.received@@, all_gained(old.journal.me(), xs)) && sent_same(old.journal.sent@@, self.journal.sent@@)
    }

    #[verifier::spinoff_prover]
    fn note(&mut self, Ghost(x): Ghost<Endpoint>, Ghost(e): Ghost<Option<Event>>)
        requires x.inv(), old(self).journal == x.journal, told(x.vm.opts(), x.vm.core(), x.vm.out(), old(self).vm, e), !(e matches Some(Event::Receive(_))),
            ends_once(x.vm, old(self).vm),
        ensures self.vm == old(self).vm, self.did(x, e),
    {
        proof { lemma_later_self(x); }
        self.journal.act(Ghost(match e { Some(e) => Some(Act::Do(e)), None => None }));
        proof {
            if let Some(e) = e { lemma_recorded(x, *self, Act::Do(e)); }
        }
    }

    /// An endpoint that runs nothing yet.
    pub fn new(version: u32, options: VMOptions, ignore_payload_equality: bool, awaiting_on_policy: AwaitingOnPolicy, Ghost(me): Ghost<int>) -> (r: Endpoint)
        requires me >= 1,
        ensures
            r.inv(), r.journal.me() == me, r.journal.sdk() == endpoint(), r.journal.log@@.len() == 0, r.journal.received@@.len() == 0, r.journal.sent@@.len() == 0,
            r.journal.opts().ver == version, r.vm.options == options, r.journal.opts().lax == ignore_payload_equality, r.journal.opts().hints == awaiting_on_policy.m(),
    {
        let vm = CoreVM::new(version, options, ignore_payload_equality, awaiting_on_policy);
        let journal = Journal::new(Ghost(me), Ghost(vm.opts()));
        proof { assert(journal.waiting() =~= seq![]); }
        Endpoint { vm, journal }
    }

    /// The request of the stream `no` arrives. The endpoint may have crashed before, at any point: nothing of the attempt that ran
    /// is used, and what it wrote and the host did not take is lost. The log goes on from all that was recorded.
    pub fn start(&mut self, version: u32, options: VMOptions, ignore_payload_equality: bool, awaiting_on_policy: AwaitingOnPolicy, Ghost(no): Ghost<nat>)
        requires
            old(self).inv(), no > old(self).journal.sdk().cur.no,
            version == old(self).vm.context.negotiated_protocol_version, options == old(self).vm.options, ignore_payload_equality == old(self).journal.opts().lax,
            awaiting_on_policy.m() == old(self).journal.opts().hints,
        ensures self.inv(), self.later(*old(self)), self.journal.did(old(self).journal, Act::Start { no }), self.core() == fresh(),
    {
        let ghost x = *self;
        self.vm = CoreVM::new(version, options, ignore_payload_equality, awaiting_on_policy);
        self.journal.act(Ghost(Some(Act::Start { no })));
        proof {
            assert(self.journal.waiting() =~= seq![]);
            lemma_later(x, *self, Act::Start { no });
        }
    }

    /// [port, T6] The frames that the decoder makes of the octets, in order. Reading stops at the first that ends the attempt.
    #[verifier::spinoff_prover]
    pub fn notify_input(&mut self, frames: VecDeque<Frame>) -> (r: bool)
        requires old(self).inv(),
        ensures
            self.inv(),
            self.later(*old(self)), r == (frames@.len() > 0),
            exists|xs: Seq<Act>| #[trigger] frames_read(frames@, xs) && self.acted(*old(self), xs) && (xs.len() < frames@.len() ==> self.core().phase is Over),
            old(self).vm.phase() is Over && old(self).vm.ending() is None ==> self.vm.ending() == late_error(old(self).vm.opts(), frames@),
    {
        hide(Endpoint::later);
        hide(Endpoint::acted);
        let ghost past = self.vm.phase() is Over && self.vm.ending() is None;
        let ghost all = frames@;
        let ghost x = *self;
        let ghost mut xs: Seq<Act> = seq![];
        let mut frames = frames;
        let mut progress_made = false;
        let mut open = true;
        proof {
            lemma_later_self(x);
            assert(all.skip(0) =~= all);
            lemma_acted_none(x);
        }
        while open && frames.len() > 0
            invariant
                x.inv(), self.inv(), self.later(x), frames_read(all, xs), self.acted(x, xs), self.vm.opts() == x.vm.opts(), self.vm.room() == x.vm.room(),
                past ==> self.vm.phase() is Over && if open { self.vm.ending() is None && late_error(x.vm.opts(), all) == late_error(x.vm.opts(), frames@) }
                    else { self.vm.ending() == late_error(x.vm.opts(), all) },
                open ==> frames@ == all.skip(xs.len() as int) && progress_made == (xs.len() > 0) && (self.core().phase is Over ==> x.core().phase is Over),
                !open ==> self.core().phase is Over && progress_made && all.len() > 0,
            decreases frames@.len(),
        {
            let ghost y = *self;
            let ghost n = xs.len() as int;
            if let Some(frame) = frames.pop_front() {
                progress_made = true;
                proof {
                    assert(frame == all[n]);
                    assert(all.skip(n).drop_first() =~= all.skip(n + 1));
                    assert(late_error(x.vm.opts(), all.skip(n)) == (if late_frame(x.vm.opts(), frame) is Some { late_frame(x.vm.opts(), frame) } else { late_error(x.vm.opts(), frames@) }));
                }
                let (ok, Ghost(a)) = self.read_frame(frame);
                open = ok;
                proof {
                    lemma_later_trans(x, y, *self);
                    match a { Some(a) => { lemma_acted(x, y, *self, xs, a); xs = xs.push(a); }, None => lemma_acted_same(x, y, *self, xs) }
                }
            }
        }
        progress_made
    }

    /// One turn of `notify_input`: whether to go on, and the act.
    fn read_frame(&mut self, frame: Frame) -> (r: (bool, Ghost<Option<Act>>))
        requires old(self).inv(),
        ensures
            self.inv(), self.later(*old(self)), self.kept(*old(self)), !r.0 ==> self.core().phase is Over, r.0 && self.core().phase is Over ==> old(self).core().phase is Over,
            match r.1@ { Some(a) => read_as(frame, a) && self.journal.did(old(self).journal, a), None => !r.0 && self.journal == old(self).journal },
            self.vm.opts() == old(self).vm.opts(), self.vm.room() == old(self).vm.room(), r.0 == self.vm.ending() is None,
            old(self).vm.phase() is Over && old(self).vm.ending() is None ==> self.vm.phase() is Over && self.vm.ending() == late_frame(old(self).vm.opts(), frame),
    {
        let ghost y = *self;
        match frame {
            Frame::Message(msg) => {
                let ghost m = msg.m();
                let ghost a = next_hear(y.journal.sdk(), m);
                let ok = self.vm.new_message(msg).is_ok();
                self.journal.hear(Ghost(m));
                proof { lemma_recorded(y, *self, a); }
                (ok, Ghost(Some(a)))
            },
            Frame::Malformed(e) => {
                let ghost ev = if self.vm.phase() is Over { None } else { Some(raise(e)) };
                self.vm.hit_error(e);
                self.note(Ghost(y), Ghost(ev));
                (false, Ghost(match ev { Some(e) => Some(Act::Do(e)), None => None }))
            },
        }
    }

    pub fn notify_input_closed(&mut self)
        requires old(self).inv(),
        ensures self.inv(), self.did(*old(self), Some(Event::CloseInput)), old(self).vm.phase() is Over ==> self.vm.ending() == old(self).vm.ending(),
    {
        let ghost x = *self;
        self.vm.notify_input_closed();
        self.note(Ghost(x), Ghost(Some(Event::CloseInput)));
    }

    /// The host ends the attempt with an error of its own.
    pub fn notify_error(&mut self, error: Error)
        requires old(self).inv(),
        ensures self.inv(), exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && reported(old(self).vm.opts(), old(self).core(), error, e),
            old(self).vm.ending() is None ==> self.vm.ending() == Some(taken_as(old(self).vm.opts(), error)),
    {
        let ghost x = *self;
        self.vm.notify_error(error);
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && reported(x.vm.opts(), x.core(), error, e)));
    }

    /// The host takes what waits, and sends it.
    pub fn take_output(&mut self) -> (r: Queue<OutMessage>)
        requires old(self).inv(),
        ensures
            self.inv(),
            self.later(*old(self)), self.core() == old(self).core(), self.journal.log@ == old(self).journal.log@, r.m() == old(self).vm.out(), self.vm.ending() == old(self).vm.ending(), self.vm.room() == old(self).vm.room(),
            self.journal.waiting() == Seq::<OutMsg>::empty(),
            self.vm.context.output.is_closed == (self.core().phase is Over),
            sent_gains(old(self).journal.sent@@, self.journal.sent@@, leaving(old(self).journal)), recvd_same(old(self).journal.received@@, self.journal.received@@),
    {
        let ghost x = *self;
        let mut buffer = Queue::new();
        core::mem::swap(&mut buffer, &mut self.vm.context.output.buffer);
        self.journal.flush();
        proof {
            assert(x.journal.sent@@ =~= self.journal.sent@@.take(x.journal.sent@@.len() as int));
            lemma_later_self(x);
        }
        buffer
    }

    pub fn is_ready_to_execute(&self) -> (r: Result<bool, Error>)
        requires self.inv(),
        ensures
            !(self.core().phase is Over) ==> r == Ok::<bool, Error>(runs_code(self.core())),
            self.core().phase is Over ==> (r matches Err(e) && e.m() == (match self.vm.ending() { Some(e) => e, None => (598nat, Behavior::Retry, None::<nat>) })),
    {
        self.vm.is_ready_to_execute()
    }

    pub fn state(&self) -> (r: VmState)
        requires self.inv(),
        ensures r == state_as(self.core().phase),
    {
        self.vm.state()
    }

    /// [port, T10] The counters are `u32`, and upstream lets them overflow. Here the attempt ends before.
    fn check_room(&mut self) -> (r: Result<(), Error>)
        requires old(self).inv(),
        ensures
            r is Ok <==> old(self).vm.room(), r is Ok ==> *self == *old(self),
            r is Err ==> tells_end(old(self).vm, self.vm, r, Some(500)) && exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && refuses(old(self).core(), e, Some(500)),
    {
        if self.vm.has_room() { return Ok(()); }
        let ghost x = *self;
        let e = self.vm.hit_error(out_of_room());
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && refuses(x.core(), e, Some(500))));
        Err(e)
    }

    /// The journal's input command.
    pub fn sys_input(&mut self) -> (r: Result<CommandMessage, Error>)
        requires old(self).inv(),
        ensures tells_end(old(self).vm, self.vm, r, bar(old(self).vm.opts(), old(self).core(), Ask::Input)),
            self.inv(),
            exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && ask_done(old(self).vm.opts(), old(self).core(), Ask::Input, false, r is Ok, e),
            r matches Ok(m) ==> old(self).core().replay[0].cmd == Some(m.cmd()),
    {
        let ghost x = *self;
        let r = self.vm.sys_input();
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && ask_done(x.vm.opts(), x.core(), Ask::Input, false, r is Ok, e)));
        r
    }

    /// Every call that asks for a command.
    pub fn call(&mut self, call: Syscall) -> (r: Result<Answer, Error>)
        requires old(self).inv(),
        ensures tells_end(old(self).vm, self.vm, r, roomy(old(self).vm, bar(old(self).vm.opts(), old(self).core(), ask_of(call).0))),
            self.inv(),
            exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && asked_it(old(self).vm, ask_of(call).0, ask_of(call).1, r is Ok, e),
            r matches Ok(a) ==> handles_of(a) == Seq::new(result_count(ask_of(call).0), |i: int| old(self).core().next_handle + i as nat)
                && a is Run == call is Run && (a matches Answer::Run(h) ==> h.replayed == has_note(old(self).core(), NoteId::Completion(old(self).core().next_cid))),
    {
        self.check_room()?;
        let ghost x = *self;
        let ghost (ask, lax) = ask_of(call);
        let r = self.vm.dispatch(call);
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && asked_it(x.vm, ask, lax, r is Ok, e)));
        r
    }

    pub fn sys_awakeable(&mut self) -> (r: Result<(u32, u32), Error>)
        requires old(self).inv(),
        ensures tells_end(old(self).vm, self.vm, r, roomy(old(self).vm, None)),
            self.inv(),
            exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && listened(old(self).vm, None, r is Ok, e),
            r matches Ok(p) ==> p.0 == old(self).core().next_sid && p.1 == old(self).core().next_handle,
    {
        self.check_room()?;
        let ghost x = *self;
        let r = self.vm.sys_awakeable();
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && listened(x.vm, None, r is Ok, e)));
        r
    }

    pub fn create_signal_handle(&mut self, signal_name: Octets) -> (r: Result<u32, Error>)
        requires old(self).inv(),
        ensures tells_end(old(self).vm, self.vm, r, roomy(old(self).vm, None)),
            self.inv(),
            exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && listened(old(self).vm, Some(signal_name.m()), r is Ok, e),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        self.check_room()?;
        let ghost x = *self;
        let ghost name = signal_name.m();
        let r = self.vm.create_signal_handle(signal_name);
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && listened(x.vm, Some(name), r is Ok, e)));
        r
    }

    #[verifier::spinoff_prover]
    pub fn do_await(&mut self, unresolved_future: UnresolvedFuture) -> (r: Result<AwaitResponse, Error>)
        requires old(self).inv(),
        ensures tells_await(old(self).vm, self.vm, r), self.inv(), exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && awaited_it(old(self).core(), fut(unresolved_future), r, e),
    {
        hide(told);
        hide(says_end);
        let ghost x = *self;
        let ghost f = fut(unresolved_future);
        let r = self.vm.do_await(unresolved_future);
        proof {
            lemma_await_ends(x.vm, self.vm, f, r);
            if runs_code(x.core()) {
                let (turns, end) = choose|turns: nat, end: End| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, Some(Event::Poll { f, turns, end })) && says_end(r, end);
                assert(awaited_it(x.core(), f, r, Some(Event::Poll { f, turns, end })));
            }
        }
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && awaited_it(x.core(), f, r, e)));
        r
    }

    pub fn is_completed(&mut self, handle: u32) -> (r: bool)
        requires old(self).inv(),
        ensures
            self.inv(),
            r == (runs_code(old(self).core()) && offer(old(self).vm.opts(), old(self).core(), handle as nat) is Some),
            self.did(*old(self), if runs_code(old(self).core()) { Some(Event::Peek(handle as nat)) } else { None }), self.vm.ending() == old(self).vm.ending(),
    {
        let ghost x = *self;
        let r = self.vm.is_completed(handle);
        self.note(Ghost(x), Ghost(if runs_code(x.core()) { Some(Event::Peek(handle as nat)) } else { None }));
        r
    }

    pub fn take_notification(&mut self, handle: u32) -> (r: Result<Option<NotificationResult>, Error>)
        requires old(self).inv(),
        ensures tells_end(old(self).vm, self.vm, r, None), self.inv(), exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && took_it(old(self).vm.opts(), old(self).core(), handle as nat, r, e),
    {
        let ghost x = *self;
        let r = self.vm.take_notification(handle);
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && took_it(x.vm.opts(), x.core(), handle as nat, r, e)));
        r
    }

    pub fn propose_run_completion<R: RetryPolicy>(&mut self, notification_handle: u32, value: RunExitResult, retry_policy: &R) -> (r: Result<(), Error>)
        requires old(self).inv(),
        ensures tells_end(old(self).vm, self.vm, r, propose_bar(old(self).vm.opts(), old(self).core(), notification_handle as nat, value, retry_policy.pauses())),
            self.inv(), exists|e: Option<Event>| #[trigger] self.did(*old(self), e)
                && proposed_it(old(self).vm.opts(), old(self).core(), notification_handle as nat, value, *retry_policy, old(self).vm.ending() is None, r is Ok, e),
    {
        let ghost x = *self;
        let r = self.vm.propose_run_completion(notification_handle, value, retry_policy);
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && proposed_it(x.vm.opts(), x.core(), notification_handle as nat, value, *retry_policy, x.vm.ending() is None, r is Ok, e)));
        r
    }

    pub fn ephemeral_state_get(&mut self, key: Octets) -> (r: Result<u32, Error>)
        requires old(self).inv(),
        ensures tells_end(old(self).vm, self.vm, r, roomy(old(self).vm, read_bar(old(self).vm.opts()))), self.inv(), exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && read_it(old(self).vm, key.m(), r, e),
    {
        self.check_room()?;
        let ghost x = *self;
        let ghost k = key.m();
        let r = self.vm.ephemeral_state_get(key);
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && read_it(x.vm, k, r, e)));
        r
    }

    pub fn take_ephemeral_notification(&mut self, completion_id: u32) -> (r: Result<Option<NotificationResult>, Error>)
        requires old(self).inv(),
        ensures tells_end(old(self).vm, self.vm, r, take_bar(old(self).core())), self.inv(), exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && read_taken(old(self).core(), completion_id as nat, r, e),
    {
        let ghost x = *self;
        let r = self.vm.take_ephemeral_notification(completion_id);
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && read_taken(x.core(), completion_id as nat, r, e)));
        r
    }

    pub fn sys_end(&mut self) -> (r: Result<(), Error>)
        requires old(self).inv(),
        ensures tells_end(old(self).vm, self.vm, r, None), self.inv(), exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && stopped(old(self).core(), old(self).vm.ending() is None, r is Ok, e),
    {
        let ghost x = *self;
        let r = self.vm.sys_end();
        self.note(Ghost(x), Ghost(choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && stopped(x.core(), x.vm.ending() is None, r is Ok, e)));
        r
    }
}

impl CoreVM {
    #[verifier::spinoff_prover]
    fn dispatch(&mut self, call: Syscall) -> (r: Result<Answer, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, ask_of(call).0, ask_of(call).1, r),
            r matches Ok(a) ==> handles_of(a) == Seq::new(result_count(ask_of(call).0), |i: int| old(self).core().next_handle + i as nat)
                && a is Run == call is Run && (a matches Answer::Run(h) ==> h.replayed == has_note(old(self).core(), NoteId::Completion(old(self).core().next_cid))),
    {
        hide(asks); hide(bar); hide(ends_once); hide(refusal); hide(CoreVM::core); hide(CoreVM::ending);
        let ghost h = self.core().next_handle;
        let r = match call {
            Syscall::SetState { key, value, name, unstable } => { self.sys_state_set(key, value, name, unstable)?; Answer::Done },
            Syscall::ClearState { key, name } => { self.sys_state_clear(key, name)?; Answer::Done },
            Syscall::ClearAllState { name } => { self.sys_state_clear_all(name)?; Answer::Done },
            Syscall::GetState { key, name, unstable } => Answer::Handle(self.sys_state_get(key, name, unstable)?),
            Syscall::GetStateKeys { name } => Answer::Handle(self.sys_state_get_keys(name)?),
            Syscall::Sleep { name, wake_up_time } => Answer::Handle(self.sys_sleep(name, wake_up_time)?),
            Syscall::Call { target, input, name, unstable } => { let hs = self.sys_call(target, input, name, unstable)?; Answer::Handles(hs.0, hs.1) },
            Syscall::Send { target, input, delay, name, unstable } => Answer::Handle(self.sys_send(target, input, delay, name, unstable)?),
            Syscall::CompleteAwakeable { id, value, unstable } => { self.sys_complete_awakeable(id, value, unstable)?; Answer::Done },
            Syscall::CompleteSignal { target, name, value } => { self.sys_complete_signal(target, name, value)?; Answer::Done },
            Syscall::GetPromise { key } => Answer::Handle(self.sys_get_promise(key)?),
            Syscall::PeekPromise { key } => Answer::Handle(self.sys_peek_promise(key)?),
            Syscall::CompletePromise { key, value, unstable } => Answer::Handle(self.sys_complete_promise(key, value, unstable)?),
            Syscall::CancelInvocation { target } => { self.sys_cancel_invocation(target)?; Answer::Done },
            Syscall::AttachInvocation { target } => Answer::Handle(self.sys_attach_invocation(target)?),
            Syscall::GetInvocationOutput { target } => Answer::Handle(self.sys_get_invocation_output(target)?),
            Syscall::WriteOutput { value, unstable } => { self.sys_write_output(value, unstable)?; Answer::Done },
            Syscall::Run { name } => Answer::Run(self.sys_run(name)?),
        };
        proof {
            let n = result_count(ask_of(call).0);
            assert(handles_of(r) =~= Seq::new(n, |i: int| h + i as nat));
        }
        Ok(r)
    }
}

// ---------------------------------------------------------------
// The histories only grow
// ---------------------------------------------------------------

pub proof fn lemma_later_self(x: Endpoint)
    requires x.inv(),
    ensures x.later(x),
{
    lemma_log_grows_refl::<RestateP>(x.journal.log@@);
    assert(x.journal.received@@ =~= x.journal.received@@.take(x.journal.received@@.len() as int));
    assert(x.journal.sent@@ =~= x.journal.sent@@.take(x.journal.sent@@.len() as int));
}

pub proof fn lemma_later_trans(x: Endpoint, y: Endpoint, z: Endpoint)
    requires y.later(x), z.later(y),
    ensures z.later(x),
{
    lemma_log_grows_trans::<RestateP>(x.journal.log@@, y.journal.log@@, z.journal.log@@);
    lemma_prefix_then(x.journal.received@@, y.journal.received@@, z.journal.received@@);
    lemma_prefix_then(x.journal.sent@@, y.journal.sent@@, z.journal.sent@@);
}

proof fn lemma_prefix_then<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    requires a.is_prefix_of(b), b.is_prefix_of(c),
    ensures a.is_prefix_of(c),
{
    assert(c.take(a.len() as int) =~= b.take(a.len() as int));
}

pub proof fn lemma_later(x: Endpoint, y: Endpoint, a: Act)
    requires x.inv(), y.inv(), y.journal.did(x.journal, a),
    ensures y.later(x),
{
    lemma_later_self(x);
    let g = gained(x.journal.me(), a);
    assert(x.journal.received@@ =~= (x.journal.received@@ + g).take(x.journal.received@@.len() as int));
}

proof fn lemma_acted_none(x: Endpoint)
    ensures x.acted(x, seq![]),
{
    assert(x.journal.received@@ + Seq::<Packet>::empty() =~= x.journal.received@@);
}

proof fn lemma_acted_same(x: Endpoint, y: Endpoint, z: Endpoint, xs: Seq<Act>)
    requires y.acted(x, xs), z.journal == y.journal, z.kept(y), y.core().phase is Over ==> x.core().phase is Over, z.vm.room() == x.vm.room(),
    ensures z.acted(x, xs),
{}

proof fn lemma_acted(x: Endpoint, y: Endpoint, z: Endpoint, xs: Seq<Act>, a: Act)
    requires y.later(x), y.acted(x, xs), z.journal.did(y.journal, a), !(a is Start), z.kept(y), y.core().phase is Over ==> x.core().phase is Over, z.vm.room() == x.vm.room(),
    ensures z.acted(x, xs.push(a)),
{
    assert(xs.push(a).drop_last() =~= xs);
    let me = x.journal.me();
    assert(x.journal.received@@ + all_gained(me, xs) + gained(me, a) =~= x.journal.received@@ + (all_gained(me, xs) + gained(me, a)));
}

/// The act is recorded, and the state machine is where it leads.
proof fn lemma_recorded(x: Endpoint, y: Endpoint, a: Act)
    requires
        x.inv(), y.journal.did(x.journal, a), !(a is Start), can(x.journal.opts(), x.journal.sdk().cur, event_of(a)),
        y.vm.wf(), y.vm.opts() == x.vm.opts(), y.vm.core() == y.journal.sdk().cur.core, ends_once(x.vm, y.vm),
        y.vm.out() == x.vm.out() + emitted(x.journal.opts(), x.journal.sdk(), a),
    ensures y.inv(), y.later(x),
{
    lemma_waiting(x, y, a);
    lemma_failed(x, y, a);
    lemma_later(x, y, a);
}

/// The attempt has the error that it sent.
proof fn lemma_failed(x: Endpoint, y: Endpoint, a: Act)
    requires
        x.inv(), y.journal.did(x.journal, a), !(a is Start), can(x.journal.opts(), x.journal.sdk().cur, event_of(a)), ends_once(x.vm, y.vm), y.vm.core() == y.journal.sdk().cur.core,
        y.vm.out() == x.vm.out() + emitted(x.journal.opts(), x.journal.sdk(), a),
    ensures y.journal.sdk().cur.failed matches Some(code) ==> (y.vm.ending() matches Some(e) && e.0 == code),
{
    let (o, s) = (x.journal.opts(), x.journal.sdk().cur);
    let e = event_of(a);
    let out = outputs(o, s, e);
    if s.failed is None && error_of(o, s, e) is Some {
        lemma_error_ends(o, s, e);
        assert(y.vm.out().last() == out.last());
    }
}

/// An error is the last thing that an attempt sends, and ends it.
proof fn lemma_error_ends(o: Opts, a: Attempt, e: Event)
    requires can(o, a, e), error_of(o, a, e) is Some,
    ensures !(a.core.phase is Over), core_after(o, a.core, e).phase is Over,
{
    if let Event::Poll { f, turns, end } = e {
        let (g, t) = (goes_out(o, a.core, f, turns), ended_out(o, end));
        if t.len() == 0 { assert(g + t =~= g); lemma_goes_says(o, a.core, f, turns); } else { assert((g + t).last() == t.last()); }
    }
}

proof fn lemma_goes_says(o: Opts, c: Core, f: Fut, n: nat)
    ensures goes_out(o, c, f, n).len() > 0 ==> goes_out(o, c, f, n).last() is Cmd,
    decreases n,
{
    if n > 0 {
        lemma_goes_says(o, c, f, (n - 1) as nat);
        let (g, t) = (goes_out(o, c, f, (n - 1) as nat), go_out(o, goes(o, c, f, (n - 1) as nat), f));
        if t.len() == 0 { assert(g + t =~= g); } else { assert((g + t).last() == t.last()); }
    }
}

/// What the act has written waits behind what waited.
proof fn lemma_waiting(x: Endpoint, y: Endpoint, a: Act)
    requires
        x.inv(), y.journal.did(x.journal, a), !(a is Start), y.vm.out() == x.vm.out() + emitted(x.journal.opts(), x.journal.sdk(), a),
    ensures y.vm.out() == y.journal.waiting(),
{
    let s = x.journal.sdk().cur.sent;
    let out = emitted(x.journal.opts(), x.journal.sdk(), a);
    let n = x.journal.flushed@ as int;
    assert(y.journal.sdk().cur.sent == s + out);
    assert((s + out).skip(n) =~= s.skip(n) + out);
}

} // verus!
