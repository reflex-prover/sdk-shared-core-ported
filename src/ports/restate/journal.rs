//! `vm/transitions/journal.rs`: commands against the journal.
use vstd::prelude::*;
use super::async_results_state::*;
use super::base::*;
use super::context::*;
use super::errors::*;
use super::messages::*;
use super::resolve::*;
use super::vm::*;
use crate::protocol::Restate::types::{cancel_handle, cancel_id, Behavior, Bytes, Cmd, CmdTy, Held, NoteId, OutMsg, Opts, Value};
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// Why the journal's next command is not `want`.
pub open spec fn unlike(o: Opts, c: Core, want: Cmd, lax: bool) -> Option<nat> {
    if c.replay.len() == 0 { Some(571) }
    else if c.replay[0].ty != want.ty { Some(570) }
    else { match c.replay[0].cmd { None => Some(500), Some(held) => if agrees(want, held, lax || o.lax) { None } else { Some(570) } } }
}

/// A command of the program has been matched with the journal, or written. `m` is the journal's.
pub open spec fn matched(x: CoreVM, y: CoreVM, want: Cmd, lax: bool, r: Result<Option<CommandMessage>, Error>) -> bool {
    let (o, c) = (x.opts(), x.core());
    &&& y.wf() && y.opts() == o
    &&& c.phase is Live ==> r is Ok && r->Ok_0 is None && y.core() == (Core { tried: untried(), ..c }) && y.out() == x.out().push(OutMsg::Cmd(want)) && same_state(x, y)
    &&& c.phase is Replay ==> match r {
            Ok(m) => unlike(o, c, want, lax) is None && y.core() == popped(c) && y.out() == x.out() && same_state(x, y)
                && m is Some && c.replay[0].cmd == Some(m->Some_0.cmd()),
            Err(e) => unlike(o, c, want, lax) == Some(e.code as nat) && y.core() == over(c) && y.out() == x.out() + error(o, unlike(o, c, want, lax)->Some_0),
        }
}

/// What the journal does not touch.
pub open spec fn same_state(x: CoreVM, y: CoreVM) -> bool {
    &&& y.async_results == x.async_results && y.context.journal == x.context.journal && y.ephemeral_commands == x.ephemeral_commands
    &&& y.eager_state == x.eager_state && y.tracked_invocation_ids == x.tracked_invocation_ids && y.run_state == x.run_state && y.options == x.options
}

/// The ids a command takes are numbered before it is matched, and the local state is updated: `c` is the state before.
pub open spec fn ahead(c: Core, n: nat, e: Eager) -> Core { Core { next_cid: c.next_cid + n, eager: e, ..c } }

/// `d` is `c` after the call `ask` has taken `n` ids and updated the local state.
pub open spec fn begun(c: Core, d: Core, n: nat, ask: Ask) -> bool {
    &&& d.phase == c.phase && d.input_closed == c.input_closed
    &&& c.phase is Over ==> d == c
    &&& runs_code(c) ==> d == ahead(c, n, eager_after(c.eager, ask))
}

/// The command as the program asks for it, without the ids.
pub open spec fn asked(cmd: Cmd) -> Cmd { Cmd { ids: seq![], ..cmd } }

pub proof fn lemma_verdict(o: Opts, c: Core, want: Cmd, count: nat, lax: bool)
    requires runs_code(c), want.ids == numbered(c.next_cid, count), !(want.ty is Input), !eager_ty(want.ty),
    ensures
        c.phase is Replay ==> verdict(o, c, Ask::Issue { cmd: asked(want), count }, lax) == unlike(o, c, want, lax),
        c.phase is Live ==> verdict(o, c, Ask::Issue { cmd: asked(want), count }, lax) is None,
        wanted(c, Ask::Issue { cmd: asked(want), count }, want) == want,
{}

pub proof fn lemma_numbered(n: nat)
    ensures numbered(n, 0) == Seq::<nat>::empty(), numbered(n, 1) == seq![n], numbered(n, 2) == seq![n, n + 1],
{
    assert(numbered(n, 0) =~= Seq::empty());
    assert(numbered(n, 1) =~= seq![n]);
    assert(numbered(n, 2) =~= seq![n, n + 1]);
}

/// The journal has something else: the call is refused.
proof fn lemma_unmatched(o: Opts, c: Core, x: CoreVM, y: CoreVM, want: Cmd, n: nat, lax: bool, e: Error)
    requires
        matched(x, y, want, lax, Err(e)), x.opts() == o, runs_code(c), begun(c, x.core(), n, Ask::Issue { cmd: asked(want), count: n }),
        want.ids == numbered(c.next_cid, n), issuable(Ask::Issue { cmd: asked(want), count: n }), bar(o, c, Ask::Issue { cmd: asked(want), count: n }) is None,
    ensures
        told(o, c, x.out(), y, Some(Event::Ask { ask: Ask::Issue { cmd: asked(want), count: n }, lax, used: None })),
        asks(o, c, x.out(), y, Ask::Issue { cmd: asked(want), count: n }, lax, false),
        verdict(o, c, Ask::Issue { cmd: asked(want), count: n }, lax) == Some(e.code as nat),
{
    lemma_verdict(o, c, want, n, lax);
    assert(told(o, c, x.out(), y, Some(Event::Ask { ask: Ask::Issue { cmd: asked(want), count: n }, lax, used: None })));
}

proof fn lemma_matched_runs(x: CoreVM, y: CoreVM, want: Cmd, lax: bool, m: Option<CommandMessage>)
    requires matched(x, y, want, lax, Ok(m)), runs_code(x.core()),
    ensures y.wf(), !(y.phase() is Over), y.async_results == x.async_results,
{}

/// The command `m` of the journal, or `want` itself, has been entered, and `z` has the handles.
proof fn lemma_completed(o: Opts, c: Core, x: CoreVM, y: CoreVM, z: CoreVM, want: Cmd, n: nat, lax: bool, m: Option<CommandMessage>)
    requires
        matched(x, y, want, lax, Ok(m)), x.opts() == o, runs_code(c), begun(c, x.core(), n, Ask::Issue { cmd: asked(want), count: n }),
        want.ids == numbered(c.next_cid, n), issuable(Ask::Issue { cmd: asked(want), count: n }), z.wf(), z == (CoreVM { async_results: z.async_results, ..y }),
        z.async_results.next_notification_handle == c.next_handle + n,
        z.async_results.handle_mapping.m() == with_handles(y.async_results.handle_mapping.m(), c.next_handle, c.next_cid, n),
        z.async_results.to_process == y.async_results.to_process, z.async_results.ready == y.async_results.ready,
        z.async_results.cached_run_completions == y.async_results.cached_run_completions,
    ensures entered(o, c, x.out(), z, asked(want), n, lax), same_but_handles(x, z),
{
    let ask = Ask::Issue { cmd: asked(want), count: n };
    let used: Cmd = if m is Some { m->Some_0.cmd() } else { want };
    lemma_verdict(o, c, want, n, lax);
    assert(used.ty == want.ty);
    assert(answers(o, c, ask, lax, used));
    assert(z.core() == plain_issued(o, c, ask, used));
    assert(z.out() =~= x.out() + issued_out(c, used));
}

/// A step from `x`, which runs, to `y`, which has just failed with `e`.
proof fn lemma_fails<T>(x: CoreVM, y: CoreVM, e: Error)
    requires
        !(x.phase() is Over), y.phase() is Over, y.ending() == Some(e.m()), y.out().len() > 0,
        y.out().last() == (OutMsg::Error { code: e.m().0, behavior: e.m().1, delay: e.m().2 }),
    ensures tells_end::<T>(x, y, Err(e), None),
{}

proof fn lemma_runs_on<T>(x: CoreVM, y: CoreVM, r: T)
    requires !(x.phase() is Over), !(y.phase() is Over),
    ensures tells_end::<T>(x, y, Ok(r), None),
{}

/// What the errors of the state machine ask of the runtime.
proof fn lemma_plain(o: Opts)
    ensures forall|x: Error, code: u16| #![trigger rated(o, x), plain(x, code)] plain(x, code) ==> rated(o, x) == (code as nat, behavior(o, code as nat), None::<nat>),
{}

impl CoreVM {
    /// The first half of `pop_journal_entry`: the journal's next command, if it has the type of `expected` and decodes.
    #[verifier::spinoff_prover]
    // [port, T1, T2, T5, T7, T8]
    fn next_journal_entry(&mut self, expected: &CommandMessage, Ghost(lax): Ghost<bool>) -> (r: Result<CommandMessage, Error>)
        requires old(self).wf(), old(self).core().phase is Replay,
        ensures
            r matches Ok(m) ==> old(self).commands.m().len() > 0 && *self == (CoreVM { commands: self.commands, ..*old(self) }) && self.commands.m() == old(self).commands.m().skip(1)
                && old(self).commands.m()[0] == (Held { ty: expected.cmd().ty, cmd: Some(m.cmd()) }) && m.cmd().ty == expected.cmd().ty,
            r matches Err(e) ==> tells_end(*old(self), *self, r, None) && matched(*old(self), *self, expected.cmd(), lax, Err(e)),
    {
        hide(ends_once); hide(CoreVM::ending); hide(agrees);
        let actual = match self.commands.pop_front() {
            Some(actual) => actual,
            None => { let e = self.fail(unavailable_entry()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); },
        };
        if !actual.ty.same(&expected.ty()) { let e = self.fail(command_type_mismatch()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); }
        let actual = match actual.body {
            Some(m) => if m.ty().same(&actual.ty) { m } else { let e = self.fail(decoding_error()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); },
            None => { let e = self.fail(decoding_error()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); },
        };
        Ok(actual)
    }

    /// Wrapper for journal entry with payload options for replay checks.
    #[verifier::spinoff_prover]
    // [port, T1, T2, T5, T7, T8]
    pub fn pop_journal_entry(&mut self, expected: &CommandMessage, unstable_serialization: bool) -> (r: Result<CommandMessage, Error>)
        requires old(self).wf(), old(self).core().phase is Replay,
        ensures tells_end(*old(self), *self, r, None), matched(*old(self), *self, expected.cmd(), unstable_serialization, match r { Ok(m) => Ok(Some(m)), Err(e) => Err(e) }),
    {
        hide(ends_once); hide(CoreVM::ending); hide(agrees); hide(rated); hide(behavior);
        proof { lemma_plain(self.opts()); }
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let actual = self.next_journal_entry(expected, Ghost(unstable_serialization))?;
        self.try_transition_to_processing();

        let ignore_payload_equality = self.context.non_deterministic_checks_ignore_payload_equality || unstable_serialization;
        if !actual.header_eq(expected, ignore_payload_equality) { let e = self.fail(command_mismatch()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); }
        proof { lemma_runs_on(*old(self), *self, actual); }
        Ok(actual)
    }

    /// Wrapper for journal entry with payload options for replay checks.
    /// Used for pop-or-write operations.
    // [port, T1, T2, T5, T8]
    pub fn pop_or_write_journal_entry(&mut self, expected: CommandMessage, unstable_serialization: bool) -> (r: Result<Option<CommandMessage>, Error>)
        requires old(self).wf(), runs_code(old(self).core()),
        ensures tells_end(*old(self), *self, r, None), matched(*old(self), *self, expected.cmd(), unstable_serialization, r),
    {
        if self.is_processing() {
            self.processing_first_entry = false;
            self.context.output.send(OutMessage::Command(expected));
            return Ok(None);
        }
        let m = self.pop_journal_entry(&expected, unstable_serialization)?;
        Ok(Some(m))
    }

    /// One handle for each completion id.
    // [port, T3, T7]
    fn create_handles(&mut self, completion_ids: Vec<u32>, Ghost(c): Ghost<Core>) -> (r: Vec<u32>)
        requires
            old(self).wf(), forall|i: int| 0 <= i < completion_ids@.len() ==> #[trigger] completion_ids@[i] == c.next_cid + i,
            c.next_handle == old(self).async_results.next_notification_handle, c.next_handle + completion_ids@.len() <= u32::MAX,
        ensures
            self.wf(), *self == (CoreVM { async_results: self.async_results, ..*old(self) }), r@.len() == completion_ids@.len(),
            forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] == c.next_handle + i,
            self.async_results.next_notification_handle == c.next_handle + completion_ids@.len(),
            self.async_results.handle_mapping.m() == with_handles(old(self).async_results.handle_mapping.m(), c.next_handle, c.next_cid, completion_ids@.len()),
            self.async_results.to_process == old(self).async_results.to_process, self.async_results.ready == old(self).async_results.ready,
            self.async_results.cached_run_completions == old(self).async_results.cached_run_completions,
    {
        let ghost n = completion_ids@.len();
        let ghost y = *self;
        let mut notification_handles = Vec::new();
        let mut i = 0;
        while i < completion_ids.len()
            invariant
                n == completion_ids@.len(), i <= n, notification_handles@.len() == i, y.wf(),
                forall|j: int| 0 <= j < n ==> #[trigger] completion_ids@[j] == c.next_cid + j,
                forall|j: int| 0 <= j < i ==> #[trigger] notification_handles@[j] == c.next_handle + j,
                c.next_handle == y.async_results.next_notification_handle, c.next_handle + n <= u32::MAX,
                self.async_results.next_notification_handle == c.next_handle + i,
                self.async_results.handle_mapping.m() == with_handles(y.async_results.handle_mapping.m(), c.next_handle, c.next_cid, i as nat),
                self.async_results.to_process == y.async_results.to_process, self.async_results.ready == y.async_results.ready,
                self.async_results.cached_run_completions == y.async_results.cached_run_completions,
                *self == (CoreVM { async_results: self.async_results, ..y }), self.wf(),
            decreases n - i,
        {
            let h = self.async_results.create_handle_mapping(NotificationId::CompletionId(completion_ids[i]));
            notification_handles.push(h);
            i += 1;
        }
        notification_handles
    }

    /// `SysCompletableEntryWithMultipleCompletions`, and `SysNonCompletableEntry` without completions.
    // [port, T1, T3, T5, T7]
    pub fn completable_entry(&mut self, expected: CommandMessage, completion_ids: Vec<u32>, unstable_serialization: bool, Ghost(c): Ghost<Core>) -> (r: Result<Vec<u32>, Error>)
        requires
            old(self).wf(), begun(c, old(self).core(), completion_ids@.len(), Ask::Issue { cmd: asked(expected.cmd()), count: completion_ids@.len() }),
            old(self).async_results.next_notification_handle + completion_ids@.len() <= u32::MAX,
            runs_code(c) ==> expected.cmd().ids == numbered(c.next_cid, completion_ids@.len()) && c.next_cid + completion_ids@.len() <= u32::MAX,
            runs_code(c) ==> forall|i: int| 0 <= i < completion_ids@.len() ==> #[trigger] completion_ids@[i] == c.next_cid + i,
            issuable(Ask::Issue { cmd: asked(expected.cmd()), count: completion_ids@.len() }),
            bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: completion_ids@.len() }) is None,
        ensures tells_end(*old(self), *self, r, None),
            r is Err ==> asks(old(self).opts(), c, old(self).out(), *self,
                Ask::Issue { cmd: asked(expected.cmd()), count: completion_ids@.len() }, unstable_serialization, false),
            r is Err && runs_code(c) ==> told(old(self).opts(), c, old(self).out(), *self,
                Some(Event::Ask { ask: Ask::Issue { cmd: asked(expected.cmd()), count: completion_ids@.len() }, lax: unstable_serialization, used: None }))
                && verdict(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: completion_ids@.len() }, unstable_serialization) == Some(r->Err_0.code as nat),
            r matches Ok(hs) ==> entered(old(self).opts(), c, old(self).out(), *self, asked(expected.cmd()), completion_ids@.len(), unstable_serialization)
                && hs@.len() == completion_ids@.len() && (forall|i: int| 0 <= i < hs@.len() ==> #[trigger] hs@[i] == c.next_handle + i)
                && runs_code(c) && same_but_handles(*old(self), *self),
    {
        hide(ends_once); hide(CoreVM::ending); hide(matched); hide(entered); hide(told); hide(asks); hide(verdict); hide(agrees);
        let ghost n = completion_ids@.len();
        let ghost want = expected.cmd();
        let ghost ask = Ask::Issue { cmd: asked(want), count: n };
        let ghost (o, out) = (self.opts(), self.out());
        match self.expect_running() {
            Ok(()) => {},
            Err(e) => {
                proof { lemma_refused_ahead(o, c, *old(self), out, *self, ask, unstable_serialization); }
                return Err(e);
            },
        }
        let ghost x = *self;
        let m = match self.pop_or_write_journal_entry(expected, unstable_serialization) {
            Ok(m) => m,
            Err(e) => {
                proof { lemma_unmatched(o, c, x, *self, want, n, unstable_serialization, e); }
                return Err(e);
            },
        };
        let ghost y = *self;
        proof { lemma_matched_runs(x, y, want, unstable_serialization, m); }
        // Create mapping for all the necessary notification ids
        let notification_handles = self.create_handles(completion_ids, Ghost(c));
        proof {
            lemma_completed(o, c, x, y, *self, want, n, unstable_serialization, m);
            lemma_runs_on(*old(self), *self, notification_handles);
        }
        Ok(notification_handles)
    }
}

impl CoreVM {
    /// `SysNonCompletableEntry`
    // [port, T1, T5]
    pub fn non_completable_entry(&mut self, expected: CommandMessage, unstable_serialization: bool, Ghost(c): Ghost<Core>) -> (r: Result<(), Error>)
        requires
            old(self).wf(), begun(c, old(self).core(), 0, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }), expected.cmd().ids == Seq::<nat>::empty(),
            issuable(Ask::Issue { cmd: asked(expected.cmd()), count: 0 }), runs_code(c) ==> c.next_cid <= u32::MAX,
            bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }) is None,
        ensures tells_end(*old(self), *self, r, None),
            asks(old(self).opts(), c, old(self).out(), *self, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }, unstable_serialization, r is Ok),
            r is Err && runs_code(c) ==> told(old(self).opts(), c, old(self).out(), *self,
                Some(Event::Ask { ask: Ask::Issue { cmd: asked(expected.cmd()), count: 0 }, lax: unstable_serialization, used: None }))
                && verdict(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }, unstable_serialization) == Some(r->Err_0.code as nat),
    {
        proof { lemma_numbered(c.next_cid); }
        let _ = self.completable_entry(expected, Vec::new(), unstable_serialization, Ghost(c))?;
        proof { lemma_entered(old(self).opts(), c, old(self).out(), *self, asked(expected.cmd()), 0, unstable_serialization); }
        Ok(())
    }

    /// `SysSimpleCompletableEntry`
    // [port, T1, T5]
    pub fn simple_completable_entry(&mut self, expected: CommandMessage, completion_id: u32, unstable_serialization: bool, Ghost(c): Ghost<Core>) -> (r: Result<u32, Error>)
        requires
            old(self).wf(), begun(c, old(self).core(), 1, Ask::Issue { cmd: asked(expected.cmd()), count: 1 }), expected.cmd().ids == seq![completion_id as nat],
            runs_code(c) ==> completion_id == c.next_cid, completion_id < u32::MAX, old(self).async_results.next_notification_handle < u32::MAX,
            issuable(Ask::Issue { cmd: asked(expected.cmd()), count: 1 }), !(expected.cmd().ty is Run), !(expected.cmd().ty is OneWayCall),
            bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: 1 }) is None,
        ensures tells_end(*old(self), *self, r, None),
            asks(old(self).opts(), c, old(self).out(), *self, Ask::Issue { cmd: asked(expected.cmd()), count: 1 }, unstable_serialization, r is Ok),
            r matches Ok(h) ==> h == c.next_handle,
    {
        proof { lemma_numbered(c.next_cid); }
        let mut completion_ids = Vec::new();
        completion_ids.push(completion_id);
        let handles = self.completable_entry(expected, completion_ids, unstable_serialization, Ghost(c))?;
        proof { lemma_entered(old(self).opts(), c, old(self).out(), *self, asked(expected.cmd()), 1, unstable_serialization); }
        Ok(handles[0])
    }
}

/// `issued`, but for what only some commands do: note a child, or a run to execute.
pub open spec fn plain_issued(o: Opts, c: Core, ask: Ask, used: Cmd) -> Core {
    Core { children: c.children, runs: c.runs, ..issued(o, c, ask, used) }
}

pub open spec fn entered(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, cmd: Cmd, count: nat, lax: bool) -> bool {
    let ask = Ask::Issue { cmd, count };
    exists|used: Cmd| #[trigger] answers(o, c, ask, lax, used) && y.wf() && y.opts() == o && y.core() == plain_issued(o, c, ask, used)
        && y.out() == out + issued_out(c, used) && used.ty == cmd.ty
}

pub open spec fn same_but_handles(x: CoreVM, y: CoreVM) -> bool {
    &&& y.tracked_invocation_ids == x.tracked_invocation_ids && y.run_state == x.run_state && y.options == x.options && y.context.journal == x.context.journal
    &&& y.ephemeral_commands == x.ephemeral_commands
}

/// The refusal of a call whose ids were already taken is a refusal of the call.
pub proof fn lemma_refused_ahead(o: Opts, c: Core, x: CoreVM, out: Seq<OutMsg>, y: CoreVM, ask: Ask, lax: bool)
    requires
        refused_call(o, x.core(), out, y, None), c.phase == x.core().phase, c.input_closed == x.core().input_closed, c.phase is Over ==> x.core() == c, bar(o, c, ask) is None,
    ensures asks(o, c, out, y, ask, lax, false),
{
    let e = choose|e: Option<Event>| #[trigger] told(o, x.core(), out, y, e) && refuses(x.core(), e, None);
    assert(told(o, c, out, y, e));
}

/// A command that is neither a call nor a run has been entered: the whole call is done.
pub proof fn lemma_entered(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, cmd: Cmd, count: nat, lax: bool)
    requires entered(o, c, out, y, cmd, count, lax), !(cmd.ty is Run), !cancels_callee(o, Ask::Issue { cmd, count }), issuable(Ask::Issue { cmd, count }), runs_code(c), bar(o, c, Ask::Issue { cmd, count }) is None,
    ensures asks(o, c, out, y, Ask::Issue { cmd, count }, lax, true),
{
    let ask = Ask::Issue { cmd, count };
    let used = choose|used: Cmd| #[trigger] answers(o, c, ask, lax, used) && y.wf() && y.opts() == o && y.core() == plain_issued(o, c, ask, used)
        && y.out() == out + issued_out(c, used) && used.ty == cmd.ty;
    assert(told(o, c, out, y, Some(Event::Ask { ask, lax, used: Some(used) })));
}

} // verus!
