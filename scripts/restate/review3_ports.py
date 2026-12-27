"""The ports of the third review by a fresh reader (docs/ghost-log/restate/spec-changes.md). The contracts of that time accepted two of them,
marked `accepted then`. Verus must reject each one. `helper too`: the contract of the changed function is weakened as well."""
P = "ports/restate/"

CASES = [
    # accepted then
    ("review 3: to cancel an invocation needs version 7", [
        (P + "calls.rs", "        ensures made(*old(self), *self, cancel_ask(target_invocation_id.m()), false, r),\n",
         """        ensures made(*old(self), *self, cancel_ask(target_invocation_id.m()), false, r),
    {
        // To cancel another invocation needs version 7
        self.verify_feature_support(V7)?;
        self.send_cancel(target_invocation_id)
    }

    /// The signal itself. The cancellation of a child sends it too.
    pub fn send_cancel(&mut self, target_invocation_id: Octets) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures tells_end(*old(self), *self, r, None),
            bar(old(self).opts(), old(self).core(), cancel_ask(target_invocation_id.m())) is None ==> asks(old(self).opts(), old(self).core(), old(self).out(), *self, cancel_ask(target_invocation_id.m()), false, r is Ok),
            r is Ok ==> exists|used: Cmd| #[trigger] told(old(self).opts(), old(self).core(), old(self).out(), *self, Some(Event::Ask { ask: cancel_ask(target_invocation_id.m()), lax: false, used: Some(used) })),
"""),
        (P + "journal.rs", "        want.ids == numbered(c.next_cid, n), issuable(Ask::Issue { cmd: asked(want), count: n }), bar(o, c, Ask::Issue { cmd: asked(want), count: n }) is None,\n",
         "        want.ids == numbered(c.next_cid, n), issuable(Ask::Issue { cmd: asked(want), count: n }),\n"),
        (P + "journal.rs", "        asks(o, c, x.out(), y, Ask::Issue { cmd: asked(want), count: n }, lax, false),\n",
         "        bar(o, c, Ask::Issue { cmd: asked(want), count: n }) is None ==> asks(o, c, x.out(), y, Ask::Issue { cmd: asked(want), count: n }, lax, false),\n"),
        (P + "journal.rs", "            bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: completion_ids@.len() }) is None,\n",
         ""),
        (P + "journal.rs", "            r is Err ==> asks(old(self).opts(), c, old(self).out(), *self,\n",
         "            r is Err && bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: completion_ids@.len() }) is None ==> asks(old(self).opts(), c, old(self).out(), *self,\n"),
        (P + "journal.rs", "                proof { lemma_refused_ahead(o, c, *old(self), out, *self, ask, unstable_serialization); }\n",
         "                proof { if bar(o, c, ask) is None { lemma_refused_ahead(o, c, *old(self), out, *self, ask, unstable_serialization); } }\n"),
        (P + "journal.rs", "            bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }) is None,\n",
         ""),
        (P + "journal.rs", "            asks(old(self).opts(), c, old(self).out(), *self, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }, unstable_serialization, r is Ok),\n",
         """            r is Ok ==> exists|used: Cmd| #[trigger] told(old(self).opts(), c, old(self).out(), *self, Some(Event::Ask { ask: Ask::Issue { cmd: asked(expected.cmd()), count: 0 }, lax: unstable_serialization, used: Some(used) })),
            bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }) is None ==> asks(old(self).opts(), c, old(self).out(), *self, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }, unstable_serialization, r is Ok),
"""),
        (P + "journal.rs", "        proof { lemma_entered(old(self).opts(), c, old(self).out(), *self, asked(expected.cmd()), 0, unstable_serialization); }\n",
         """        proof {
            lemma_entered_told(old(self).opts(), c, old(self).out(), *self, asked(expected.cmd()), 0, unstable_serialization);
            if bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }) is None { lemma_entered(old(self).opts(), c, old(self).out(), *self, asked(expected.cmd()), 0, unstable_serialization); }
        }
"""),
        (P + "journal.rs", """
/// A command that is neither a call nor a run has been entered: the whole call is done.
""",
         """
/// The same, whether or not a call for it would have been refused.
pub proof fn lemma_entered_told(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, cmd: Cmd, count: nat, lax: bool)
    requires entered(o, c, out, y, cmd, count, lax), !(cmd.ty is Run), !cancels_callee(o, Ask::Issue { cmd, count }), issuable(Ask::Issue { cmd, count }), runs_code(c),
    ensures exists|used: Cmd| #[trigger] told(o, c, out, y, Some(Event::Ask { ask: Ask::Issue { cmd, count }, lax, used: Some(used) })),
{
    let ask = Ask::Issue { cmd, count };
    let used = choose|used: Cmd| #[trigger] answers(o, c, ask, lax, used) && y.wf() && y.opts() == o && y.core() == plain_issued(o, c, ask, used)
        && y.out() == out + issued_out(c, used) && used.ty == cmd.ty;
    assert(told(o, c, out, y, Some(Event::Ask { ask, lax, used: Some(used) })));
}

/// A command that is neither a call nor a run has been entered: the whole call is done.
"""),
        (P + "progress.rs", "            let res = self.sys_cancel_invocation(target);\n",
         "            let res = self.send_cancel(target);\n"),
        (P + "progress.rs", "        b == (Core { children: d.children.drop_first(), ..d }), asks(o, b, xout, y, cancel_ask(t), false, ok),\n",
         """        b == (Core { children: d.children.drop_first(), ..d }),
        ok ==> exists|used: Cmd| #[trigger] told(o, b, xout, y, Some(Event::Ask { ask: cancel_ask(t), lax: false, used: Some(used) })),
"""),
        (P + "progress.rs", """        let e = choose|e: Option<Event>| #[trigger] told(o, b, xout, y, e) && e is Some && (e->Some_0 matches Event::Ask { ask: a, lax: l, used: Some(_) } && a == cancel_ask(t) && l == false);
        let used = match e { Some(Event::Ask { used: Some(u), .. }) => u, _ => arbitrary() };
        assert(e == Some(Event::Ask { ask: cancel_ask(t), lax: false, used: Some(used) }));
""",
         "        let used = choose|used: Cmd| #[trigger] told(o, b, xout, y, Some(Event::Ask { ask: cancel_ask(t), lax: false, used: Some(used) }));\n"),
        (P + "vm.rs", "        CmdTy::AttachInvocation | CmdTy::GetInvocationOutput => args.len() > 2 && ver < 7 && args.last() != none,\n",
         "        CmdTy::AttachInvocation | CmdTy::GetInvocationOutput => args.len() > 2 && ver < 7 && args.last() != none,\n        CmdTy::SendSignal => ver < 7 && args[1] == Arg::Num(1),\n")], None),
    # accepted then
    ("review 3: no version can cancel an invocation", [
        (P + "calls.rs", "        ensures made(*old(self), *self, cancel_ask(target_invocation_id.m()), false, r),\n",
         """        ensures made(*old(self), *self, cancel_ask(target_invocation_id.m()), false, r),
    {
        // Only the cancellation of children is supported
        let e = self.hit_error(unsupported_feature());
        Err(e)
    }

    /// The signal itself. The cancellation of a child sends it too.
    pub fn send_cancel(&mut self, target_invocation_id: Octets) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures tells_end(*old(self), *self, r, None),
            bar(old(self).opts(), old(self).core(), cancel_ask(target_invocation_id.m())) is None ==> asks(old(self).opts(), old(self).core(), old(self).out(), *self, cancel_ask(target_invocation_id.m()), false, r is Ok),
            r is Ok ==> exists|used: Cmd| #[trigger] told(old(self).opts(), old(self).core(), old(self).out(), *self, Some(Event::Ask { ask: cancel_ask(target_invocation_id.m()), lax: false, used: Some(used) })),
"""),
        (P + "journal.rs", "        want.ids == numbered(c.next_cid, n), issuable(Ask::Issue { cmd: asked(want), count: n }), bar(o, c, Ask::Issue { cmd: asked(want), count: n }) is None,\n",
         "        want.ids == numbered(c.next_cid, n), issuable(Ask::Issue { cmd: asked(want), count: n }),\n"),
        (P + "journal.rs", "        asks(o, c, x.out(), y, Ask::Issue { cmd: asked(want), count: n }, lax, false),\n",
         "        bar(o, c, Ask::Issue { cmd: asked(want), count: n }) is None ==> asks(o, c, x.out(), y, Ask::Issue { cmd: asked(want), count: n }, lax, false),\n"),
        (P + "journal.rs", "            bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: completion_ids@.len() }) is None,\n",
         ""),
        (P + "journal.rs", "            r is Err ==> asks(old(self).opts(), c, old(self).out(), *self,\n",
         "            r is Err && bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: completion_ids@.len() }) is None ==> asks(old(self).opts(), c, old(self).out(), *self,\n"),
        (P + "journal.rs", "                proof { lemma_refused_ahead(o, c, *old(self), out, *self, ask, unstable_serialization); }\n",
         "                proof { if bar(o, c, ask) is None { lemma_refused_ahead(o, c, *old(self), out, *self, ask, unstable_serialization); } }\n"),
        (P + "journal.rs", "            bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }) is None,\n",
         ""),
        (P + "journal.rs", "            asks(old(self).opts(), c, old(self).out(), *self, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }, unstable_serialization, r is Ok),\n",
         """            r is Ok ==> exists|used: Cmd| #[trigger] told(old(self).opts(), c, old(self).out(), *self, Some(Event::Ask { ask: Ask::Issue { cmd: asked(expected.cmd()), count: 0 }, lax: unstable_serialization, used: Some(used) })),
            bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }) is None ==> asks(old(self).opts(), c, old(self).out(), *self, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }, unstable_serialization, r is Ok),
"""),
        (P + "journal.rs", "        proof { lemma_entered(old(self).opts(), c, old(self).out(), *self, asked(expected.cmd()), 0, unstable_serialization); }\n",
         """        proof {
            lemma_entered_told(old(self).opts(), c, old(self).out(), *self, asked(expected.cmd()), 0, unstable_serialization);
            if bar(old(self).opts(), c, Ask::Issue { cmd: asked(expected.cmd()), count: 0 }) is None { lemma_entered(old(self).opts(), c, old(self).out(), *self, asked(expected.cmd()), 0, unstable_serialization); }
        }
"""),
        (P + "journal.rs", """
/// A command that is neither a call nor a run has been entered: the whole call is done.
""",
         """
/// The same, whether or not a call for it would have been refused.
pub proof fn lemma_entered_told(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, cmd: Cmd, count: nat, lax: bool)
    requires entered(o, c, out, y, cmd, count, lax), !(cmd.ty is Run), !cancels_callee(o, Ask::Issue { cmd, count }), issuable(Ask::Issue { cmd, count }), runs_code(c),
    ensures exists|used: Cmd| #[trigger] told(o, c, out, y, Some(Event::Ask { ask: Ask::Issue { cmd, count }, lax, used: Some(used) })),
{
    let ask = Ask::Issue { cmd, count };
    let used = choose|used: Cmd| #[trigger] answers(o, c, ask, lax, used) && y.wf() && y.opts() == o && y.core() == plain_issued(o, c, ask, used)
        && y.out() == out + issued_out(c, used) && used.ty == cmd.ty;
    assert(told(o, c, out, y, Some(Event::Ask { ask, lax, used: Some(used) })));
}

/// A command that is neither a call nor a run has been entered: the whole call is done.
"""),
        (P + "progress.rs", "            let res = self.sys_cancel_invocation(target);\n",
         "            let res = self.send_cancel(target);\n"),
        (P + "progress.rs", "        b == (Core { children: d.children.drop_first(), ..d }), asks(o, b, xout, y, cancel_ask(t), false, ok),\n",
         """        b == (Core { children: d.children.drop_first(), ..d }),
        ok ==> exists|used: Cmd| #[trigger] told(o, b, xout, y, Some(Event::Ask { ask: cancel_ask(t), lax: false, used: Some(used) })),
"""),
        (P + "progress.rs", """        let e = choose|e: Option<Event>| #[trigger] told(o, b, xout, y, e) && e is Some && (e->Some_0 matches Event::Ask { ask: a, lax: l, used: Some(_) } && a == cancel_ask(t) && l == false);
        let used = match e { Some(Event::Ask { used: Some(u), .. }) => u, _ => arbitrary() };
        assert(e == Some(Event::Ask { ask: cancel_ask(t), lax: false, used: Some(used) }));
""",
         "        let used = choose|used: Cmd| #[trigger] told(o, b, xout, y, Some(Event::Ask { ask: cancel_ask(t), lax: false, used: Some(used) }));\n"),
        (P + "vm.rs", "        CmdTy::AttachInvocation | CmdTy::GetInvocationOutput => args.len() > 2 && ver < 7 && args.last() != none,\n",
         "        CmdTy::AttachInvocation | CmdTy::GetInvocationOutput => args.len() > 2 && ver < 7 && args.last() != none,\n        CmdTy::SendSignal => args[1] == Arg::Num(1),\n")], None),
    ("review 3: an outcome that nobody waits for is dropped, and the host is told that it counts", [
        (P + "runs.rs", "    if o.ver < 6 && failure_metadata(x) || o.ver < 7 && pauses { Some(573) } else if c.phase is Live && !executes(c, h) { Some(571) } else { None }\n",
         "    if o.ver < 6 && failure_metadata(x) || o.ver < 7 && pauses { Some(573) } else { None }\n"),
        (P + "runs.rs", "    if why is Some { !ok && refuses(c, e, why) } else if !(c.phase is Live) { e is None && ok == clean } else { settles_run(c, h, x, p, ok, e) }\n",
         "    if why is Some { !ok && refuses(c, e, why) } else if !(c.phase is Live) || !executes(c, h) { e is None && ok == clean } else { settles_run(c, h, x, p, ok, e) }\n"),
        (P + "runs.rs", "            _ => { let e = self.hit_error(unexpected_state()); return Err(e); },\n",
         """            // The run is known no more: its outcome was handed in before
            _ => { proof { assert(told(o, c, out, *self, None)); } return Ok(()); },
"""),
        (P + "runs.rs", "        if !self.run_state.is_executing(notification_handle) { let e = self.hit_error(unexpected_state()); return Err(e); }\n",
         "        if !self.run_state.is_executing(notification_handle) { proof { assert(told(o, c, out, *self, None)); } return Ok(()); }\n")], "in published"),
    ("review 3: the options pause and fail for a mismatch are swapped", [
        (P + "vm.rs", """                JournalMismatchRetryBehavior::Pause => Behavior::Pause,
                JournalMismatchRetryBehavior::FailTerminally => Behavior::Fail,
""",
         """                JournalMismatchRetryBehavior::Pause => Behavior::Fail,
                JournalMismatchRetryBehavior::FailTerminally => Behavior::Pause,
"""),
        (P + "vm.rs", """                JournalMismatchRetryBehavior::Pause => ErrorBehavior::Pause,
                JournalMismatchRetryBehavior::FailTerminally => ErrorBehavior::Fail,
""",
         """                JournalMismatchRetryBehavior::Pause => ErrorBehavior::Fail,
                JournalMismatchRetryBehavior::FailTerminally => ErrorBehavior::Pause,
""")], "in published"),
    ("review 3: an attempt that ended with 570 still says that it replays", [
        (P + "endpoint.rs", "        ensures r == state_as(self.core().phase),\n",
         "        ensures r == (if self.vm.ending() matches Some(e) && e.0 == 570 { VmState::Replaying } else { state_as(self.core().phase) }),\n"),
        (P + "vm.rs", "        ensures r == state_as(self.phase()),\n",
         "        ensures r == (if self.ending() matches Some(e) && e.0 == 570 { VmState::Replaying } else { state_as(self.phase()) }),\n"),
        (P + "vm.rs", "            Ok(State::Closed) | Err(_) => VmState::Closed,\n",
         """            // The attempt stopped inside the journal
            Err(e) => if e.code == codes::JOURNAL_MISMATCH { VmState::Replaying } else { VmState::Closed },
            Ok(State::Closed) => VmState::Closed,
""")], None),
    ("review 3: closures that nobody awaits are started", [
        (P + "progress.rs", """                assert(waits_on(d, w, run_to_execute));
                assert(some_run(d, w, false));
""",
         "                assert(d.runs.dom().contains(run_to_execute as nat) && !d.runs[run_to_execute as nat]);\n"),
        (P + "run_state.rs", "            r matches Some(h) ==> any_handle@.contains(h) && old(self).0.m().dom().contains(h as nat) && !old(self).0.m()[h as nat]\n",
         "            r matches Some(h) ==> old(self).0.m().dom().contains(h as nat) && !old(self).0.m()[h as nat]\n"),
        (P + "run_state.rs", "            if matches!(run, RunStateInner::ToExecute) && contains(any_handle, handle) {\n",
         """            // Whatever is there to execute: the sooner it runs the better
            if matches!(run, RunStateInner::ToExecute) {
"""),
        (P + "turns.rs", "    else if some_run(c, w, false) { match e { End::Run(h) => leaf(w, h) && state_of(c, h) is Pending && c.runs.dom().contains(h) && !c.runs[h], _ => false } }\n",
         """    else if e is Run { c.runs.dom().contains(e->Run_0) && !c.runs[e->Run_0] }
    else if some_run(c, w, false) { false }
""")], None),
    ("review 3: a signal that equals the one that waits is dropped", [
        (P + "async_results_state.rs", "            self.ready.m() == pushed(old(self).ready.m(), id.m(), result.m()), self.to_process == old(self).to_process,\n",
         """            self.ready.m() == pushed(old(self).ready.m(), id.m(), result.m()) || !(id.m() is Completion) && old(self).ready.m().dom().contains(id.m()) && old(self).ready.m()[id.m()].len() > 0
                && old(self).ready.m()[id.m()][0] == result.m() && self.ready.m() == old(self).ready.m(),
            self.to_process == old(self).to_process,
"""),
        (P + "async_results_state.rs", "                if queue { e.push_back(result); }\n",
         """                // A sender that is not sure sends its signal again: the same one twice is one
                let again = match e.front() { Some(v) => v.same(&result), None => false };
                if queue && !again { e.push_back(result); }
"""),
        (P + "async_results_state.rs", "        proof { assert(self.ready.m() =~= pushed(old(self).ready.m(), id.m(), result.m())); }\n",
         "        proof { assert(self.ready.m() =~= pushed(old(self).ready.m(), id.m(), result.m()) || self.ready.m() =~= old(self).ready.m()); }\n")], None),
    ("review 3: an ephemeral answer stays after it was taken", [
        (P + "ephemeral_commands.rs", "                if m.dom().contains(i) && m[i] is Some { r is Some && r.m() == m[i] && self.commands.m() == m.remove(i) } else { r is None && self.commands.m() == m }\n",
         "                if m.dom().contains(i) && m[i] is Some { r is Some && r.m() == m[i] && self.commands.m() == m } else { r is None && self.commands.m() == m }\n"),
        (P + "ephemeral_commands.rs", "            match self.commands.remove(&completion_id) { Some(v) => v, None => None }\n",
         """            // The caller may ask again
            match self.commands.get(&completion_id) { Some(v) => v.dup(), None => None }
""")], "in runs"),
    ("review 3: the handle of a cancelled child is forgotten", [
        (P + "progress.rs", "                Ok(()) => {\n",
         """                Ok(()) => {
                    // The child is cancelled: nobody asks for it any more
                    self.async_results.handle_mapping.remove(&tracked_invocation_id.handle);
""")], None),
    ("review 3: a signal named 17 is the signal 17", [
        (P + "calls.rs", "    match o { Some(s) => s.is_empty(), None => false }\n",
         """    match o { Some(s) => s.is_empty(), None => false }
}

/// The index that a name of two digits spells.
fn as_index(name: &Octets) -> (r: Option<u32>) {
    if name.0.len() == 2 && name.0[0] >= 49 && name.0[0] <= 57 && name.0[1] >= 48 && name.0[1] <= 57 {
        Some((name.0[0] - 48) as u32 * 10 + (name.0[1] - 48) as u32)
    } else { None }
"""),
        (P + "calls.rs", "        let handle = self.async_results.create_handle_mapping(NotificationId::SignalName(signal_name));\n",
         """        let ghost name = signal_name.m();
        let id = match as_index(&signal_name) { Some(i) => NotificationId::SignalId(i), None => NotificationId::SignalName(signal_name) };
        let handle = self.async_results.create_handle_mapping(id);
""")], None),
    ("review 3: the first awakeable has the index of the cancellation", [
        (P + "context.rs", "        ensures r.completion_index == 1, r.signal_index == 17,\n",
         "        ensures r.completion_index == 1, r.signal_index == 1,\n"),
        (P + "context.rs", """            // 1 to 16 are reserved!
            signal_index: 17,
""",
         "            signal_index: 1,\n")], "in vm"),
    ("review 3: completions go before the signals that came first", [
        (P + "async_results_state.rs", "    if n == 0 { c } else { look(looks(c, (n - 1) as nat)) }\n",
         """    if n == 0 { c } else { look(looks(c, (n - 1) as nat)) }
}

/// A signal lets the next one go first.
pub open spec fn turned(q: Seq<crate::protocol::Restate::types::Note>) -> Seq<crate::protocol::Restate::types::Note> {
    if q.len() > 1 && !(q[0].id is Completion) { q.drop_first().push(q[0]) } else { q }
"""),
        (P + "async_results_state.rs", "            r ==> forall|c: Core| #[trigger] old(self).holds(c) ==> self.holds(look(c)),\n",
         "            r ==> forall|c: Core| #[trigger] old(self).holds(c) ==> self.holds(look(Core { queue: turned(c.queue), ..c })),\n"),
        (P + "async_results_state.rs", "        if self.to_process.is_empty() { return false; }\n",
         """        if self.to_process.is_empty() { return false; }
        // What the program asked for goes before what others send
        let signal = match self.to_process.front() { Some(n) => !matches!(&n.id, NotificationId::CompletionId(_)), None => false };
        if signal && self.to_process.len() > 1 {
            if let Some(n) = self.to_process.pop_front() { self.to_process.push_back(n); }
        }
""")], None),
    ("review 3: a named signal that comes live overtakes the queue", [
        (P + "input.rs", "                    Some(notification) => self.async_results.enqueue(notification),\n",
         """                    Some(notification) => if matches!(&self.last_transition, Ok(State::Processing)) && matches!(&notification.id, NotificationId::SignalName(_)) {
                        // The program is live: it can have it at once
                        proof { super::resolve::lemma_pushed_full(self.async_results.ready.m(), notification.id.m(), notification.result.m()); }
                        self.async_results.insert_ready(notification)
                    } else { self.async_results.enqueue(notification) },
""")], None),
    ("review 3: a run that an earlier attempt began is not executed again", [
        (P + "runs.rs", """        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let result_completion_id = self.context.journal.next_completion_notification_id();
""",
         """        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        // The command is in the journal: an earlier attempt has begun this run
        let begun_before = !self.is_processing();
        let result_completion_id = self.context.journal.next_completion_notification_id();
"""),
        (P + "runs.rs", "        if needs_execution {\n",
         "        if needs_execution && !begun_before {\n")], None),
    ("review 3: a key that is known to be empty is asked for", [
        (P + "runs.rs", "        match self.eager_state.get(&key) {\n",
         """        // Only a value is known for sure
        let known = match self.eager_state.get(&key) { EagerGetState::Empty => EagerGetState::Unknown, known => known };
        match known {
""")], None),
    ("review 3: taking a result looks ahead in the queue", [
        (P + "async_results_state.rs", """    }

    // [port, T4]
    pub fn is_handle_completed(&self, handle: u32, Ghost(c): Ghost<Core>) -> (r: bool)
""",
         """    }

    /// Looks at what has arrived until the handle has its result.
    pub fn look_for(&mut self, handle: u32, Ghost(c): Ghost<Core>) -> (n: Ghost<nat>)
        requires old(self).holds(c), full(c.ready),
        ensures self.holds(looks(c, n@)), full(looks(c, n@).ready),
    {
        let ghost mut n: nat = 0;
        loop
            invariant self.holds(looks(c, n)), full(looks(c, n).ready),
            decreases looks(c, n).queue.len(),
        {
            let ghost d = looks(c, n);
            if self.is_handle_completed(handle, Ghost(d)) || !self.pop_notification_queue() { return Ghost(n); }
            proof { lemma_look_later(d); n = n + 1; assert(looks(c, n) == look(d)); }
        }
    }

    // [port, T4]
    pub fn is_handle_completed(&self, handle: u32, Ghost(c): Ghost<Core>) -> (r: bool)
"""),
        (P + "runs.rs", "        let value = match self.async_results.take_handle(handle, Ghost(c)) {\n",
         """        // It may have arrived
        let Ghost(n) = self.async_results.look_for(handle, Ghost(c));
        let value = match self.async_results.take_handle(handle, Ghost(looks(c, n))) {
""")], None),
    ("review 3: at the end of a replay every notification is made ready", [
        (P + "vm.rs", "        requires old(self).phase() is Replay,\n",
         "        requires old(self).phase() is Replay, full(old(self).async_results.ready.m()),\n"),
        (P + "vm.rs", "            *self == (CoreVM { last_transition: self.last_transition, processing_first_entry: self.processing_first_entry, ..*old(self) }),\n",
         """            *self == (CoreVM { last_transition: self.last_transition, processing_first_entry: self.processing_first_entry, async_results: self.async_results, ..*old(self) }), full(self.async_results.ready.m()),
            self.async_results.handle_mapping == old(self).async_results.handle_mapping, self.async_results.next_notification_handle == old(self).async_results.next_notification_handle,
"""),
        (P + "vm.rs", "            self.processing_first_entry = true;\n",
         """            self.processing_first_entry = true;
            // The journal has been read: the program can have all its results
            while self.async_results.to_process.len() > 0
                invariant
                    *self == (CoreVM { last_transition: self.last_transition, processing_first_entry: self.processing_first_entry, async_results: self.async_results, ..*old(self) }),
                    self.phase() is Live, self.processing_first_entry, full(self.async_results.ready.m()), self.async_results.handle_mapping == old(self).async_results.handle_mapping,
                    self.async_results.next_notification_handle == old(self).async_results.next_notification_handle,
                decreases self.async_results.to_process.m().len(),
            {
                if let Some(n) = self.async_results.to_process.pop_front() {
                    proof { lemma_pushed_full(self.async_results.ready.m(), n.id.m(), n.result.m()); }
                    self.async_results.insert_ready(n);
                }
            }
""")], "whole"),
    ("review 3: a cancellation is told only if there are children", [
        (P + "progress.rs", "                if implicit && self._is_completed(CANCEL_NOTIFICATION_HANDLE) {\n",
         "                if implicit && self._is_completed(CANCEL_NOTIFICATION_HANDLE) && self.tracked_invocation_ids.0.len() > 0 {\n")], None),
    ("review 3: a mismatch drops the rest of the journal, and the program goes on", [
        (P + "journal.rs", "    &&& c.phase is Replay ==> match r {\n",
         """    &&& c.phase is Replay && c.replay.len() > 0 && c.replay[0].ty != want.ty && r is Ok ==> r->Ok_0 is None && y.core() == (Core { phase: Phase::Live, replay: seq![], tried: untried(), ..c })
        && y.out() == x.out().push(OutMsg::Cmd(want)) && same_state(x, y)
    &&& c.phase is Replay && !(c.replay.len() > 0 && c.replay[0].ty != want.ty && r is Ok) ==> match r {
"""),
        (P + "journal.rs", "        if self.is_processing() {\n",
         """        if self.is_processing() {
            self.processing_first_entry = false;
            self.context.output.send(OutMessage::Command(expected));
            return Ok(None);
        }
        let other = match self.commands.front() { Some(next) => !next.ty.same(&expected.ty()), None => false };
        if other {
            // The code has changed: what is left of the journal is of the old one
            self.commands = Queue::new();
            self.last_transition = Ok(State::Processing);
""")], None),
    ("review 3: a journal that begins with no input gives an empty one", [
        (P + "reads.rs", "        let expected = CommandMessage::Input(InputCommandMessage { headers: List(Vec::new()), value: None, name: Octets::empty() });\n",
         """        let expected = CommandMessage::Input(InputCommandMessage { headers: List(Vec::new()), value: None, name: Octets::empty() });
        let there = match self.commands.front() { Some(next) => next.ty.same(&CommandType::Input), None => false };
        // No input was recorded: the handler takes none
        if !there { return Ok(expected); }
""")], None),
    ("review 3: an ephemeral read during a replay is a protocol violation", [
        (P + "errors.rs", "pub fn ephemeral_command_during_replay() -> (r: Error) ensures plain(r, 570) { Error::new(codes::JOURNAL_MISMATCH) }\n",
         "pub fn ephemeral_command_during_replay() -> (r: Error) ensures plain(r, 571) { Error::new(codes::PROTOCOL_VIOLATION) }\n")], "in runs"),
    ("review 3: an old runtime is told to pause by the policy", [
        (P + "runs.rs", "    if o.ver < 6 && failure_metadata(x) || o.ver < 7 && pauses { Some(573) } else if c.phase is Live && !executes(c, h) { Some(571) } else { None }\n",
         "    if o.ver < 6 && failure_metadata(x) { Some(573) } else if c.phase is Live && !executes(c, h) { Some(571) } else { None }\n"),
        (P + "runs.rs", """        }
        if retry_policy.should_pause_on_max_attempts() {
            self.verify_feature_support(V7)?;
""",
         "")], "in published"),
    ("review 3: a signal named 17 is the signal 17, helper too", [
        (P + "calls.rs", "    match o { Some(s) => s.is_empty(), None => false }\n",
         """    match o { Some(s) => s.is_empty(), None => false }
}

/// The index that a name of two digits spells.
fn as_index(name: &Octets) -> (r: Option<u32>) {
    if name.0.len() == 2 && name.0[0] >= 49 && name.0[0] <= 57 && name.0[1] >= 48 && name.0[1] <= 57 {
        Some((name.0[0] - 48) as u32 * 10 + (name.0[1] - 48) as u32)
    } else { None }
"""),
        (P + "calls.rs", "            listens(old(self).opts(), old(self).core(), old(self).out(), *self, Some(signal_name.m()), r is Ok),\n",
         "            self.wf(), r is Err ==> listens(old(self).opts(), old(self).core(), old(self).out(), *self, Some(signal_name.m()), false),\n"),
        (P + "calls.rs", """        let handle = self.async_results.create_handle_mapping(NotificationId::SignalName(signal_name));
        proof { assert(out + Seq::<OutMsg>::empty() =~= out); assert(told(o, c, out, *self, Some(Event::Listen(Some(signal_name.m()))))); }
""",
         """        let ghost name = signal_name.m();
        let id = match as_index(&signal_name) { Some(i) => NotificationId::SignalId(i), None => NotificationId::SignalName(signal_name) };
        let handle = self.async_results.create_handle_mapping(id);
        proof { assert(out + Seq::<OutMsg>::empty() =~= out); }
""")], "in endpoint"),
    ("review 3: a named signal that comes live overtakes the queue, helper too", [
        (P + "input.rs", "        ensures moved(*old(self), *self, Message::Notification(msg).m(), r),\n",
         """        ensures (old(self).phase() is Live && r is Ok && (msg matches Some(n) && n.id.m() is Named) && self.wf() && self.opts() == old(self).opts() && self.out() == old(self).out()
            && same_numbers(*old(self), *self) && self.ending() == old(self).ending() && self.phase() is Live) || moved(*old(self), *self, Message::Notification(msg).m(), r),
"""),
        (P + "input.rs", "                    Some(notification) => self.async_results.enqueue(notification),\n",
         """                    Some(notification) => if matches!(&self.last_transition, Ok(State::Processing)) && matches!(&notification.id, NotificationId::SignalName(_)) {
                        // The program is live: it can have it at once
                        proof { super::resolve::lemma_pushed_full(self.async_results.ready.m(), notification.id.m(), notification.result.m()); }
                        self.async_results.insert_ready(notification)
                    } else { self.async_results.enqueue(notification) },
""")], None),
    ("review 3: a run that an earlier attempt began is not executed again, helper too", [
        (P + "runs.rs", "        ensures made(*old(self), *self, issue(CmdTy::Run, name.m(), seq![], None, 0), false, r),\n",
         "        ensures r is Err || old(self).phase() is Live ==> made(*old(self), *self, issue(CmdTy::Run, name.m(), seq![], None, 0), false, r), self.wf(),\n"),
        (P + "runs.rs", """        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let result_completion_id = self.context.journal.next_completion_notification_id();
""",
         """        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        // The command is in the journal: an earlier attempt has begun this run
        let begun_before = !self.is_processing();
        let result_completion_id = self.context.journal.next_completion_notification_id();
"""),
        (P + "runs.rs", "        if needs_execution {\n",
         "        if needs_execution && !begun_before {\n"),
        (P + "runs.rs", """            assert(self.core() == issued(o, c, ask, used));
            assert(told(o, c, out, *self, Some(Event::Ask { ask, lax: false, used: Some(used) })));
""",
         "            if c.phase is Live { assert(self.core() == issued(o, c, ask, used)); assert(told(o, c, out, *self, Some(Event::Ask { ask, lax: false, used: Some(used) }))); }\n")], "in endpoint"),
    ("review 3: a key that is known to be empty is asked for, helper too", [
        (P + "runs.rs", """            r matches Ok(i) ==> i == old(self).core().next_read,
            exists|e: Option<Event>| #[trigger] told(old(self).opts(), old(self).core(), old(self).out(), *self, e)
""",
         """            r matches Ok(i) ==> i == old(self).core().next_read,
            self.wf(), known_value(old(self).core().eager, key.m()) == Some(Value::Void) || exists|e: Option<Event>| #[trigger] told(old(self).opts(), old(self).core(), old(self).out(), *self, e)
"""),
        (P + "runs.rs", "        match self.eager_state.get(&key) {\n",
         """        // Only a value is known for sure
        let known = match self.eager_state.get(&key) { EagerGetState::Empty => EagerGetState::Unknown, known => known };
        match known {
"""),
        (P + "runs.rs", "                    proof { assert(self.out() =~= out + error(o, 500)); assert(told(o, c, out, *self, read)); }\n",
         "                    proof { assert(self.out() =~= out + error(o, 500)); if known_value(c.eager, key.m()) is None { assert(told(o, c, out, *self, read)); } }\n"),
        (P + "runs.rs", "                proof { assert(self.out() =~= out + outputs(o, probe(c), Event::Read(key.m()))); assert(told(o, c, out, *self, read)); }\n",
         "                proof { if known_value(c.eager, key.m()) is None { assert(self.out() =~= out + outputs(o, probe(c), Event::Read(key.m()))); assert(told(o, c, out, *self, read)); } }\n")], "in endpoint"),
]
