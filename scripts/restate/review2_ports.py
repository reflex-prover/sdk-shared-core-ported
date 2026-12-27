"""The ports of the second review by a fresh reader (docs/ghost-log/restate/spec-changes.md). The contracts of that time accepted six of them,
marked `accepted then`. Verus must reject each one, but for one which was found not to be wrong. `helper too`: the contract or the definition
next to the code is changed as well."""
P = "ports/restate/"

CASES = [
    # accepted then
    ("review 2: a result that comes after a suspension fails the attempt", [
        (P + "input.rs", """                }
            },
            Ok(State::Closed) => {
                // Can ignore
            },
            _ => return Err(unexpected_state()),
""",
         """                }
            },
            _ => return Err(unexpected_state()),
""")], None),
    # accepted then
    ("review 2: an ack that comes after the end fails the attempt", [
        (P + "input.rs", """                self.async_results.enqueue_run_completion_ack(completion_id, Ghost(self.parts()))?;
            },
            Ok(State::Closed) => {
                // Can ignore
            },
            _ => return Err(unexpected_state()),
""",
         """                self.async_results.enqueue_run_completion_ack(completion_id, Ghost(self.parts()))?;
            },
            _ => return Err(unexpected_state()),
""")], None),
    # accepted then
    ("review 2: the input closes after the end, and that is a failure", [
        (P + "input.rs", "        if matches!(&self.last_transition, Ok(State::WaitingStart) | Ok(State::WaitingReplayEntries)) {\n",
         """        // Neither a replay nor a live attempt needs more input. In every other state it is missing
        if matches!(&self.last_transition, Ok(State::WaitingStart) | Ok(State::WaitingReplayEntries) | Ok(State::Closed)) {
""")], None),
    # accepted then
    ("review 2: the input closes after the end, and that is a mismatch", [
        (P + "input.rs", "            self.fail(input_closed_while_waiting_entries());\n",
         """            self.fail(input_closed_while_waiting_entries());
        } else if matches!(&self.last_transition, Ok(State::Closed)) {
            self.fail(uncompleted_do_progress_during_replay());
""")], None),
    # accepted then
    ("review 2: the question whether a handle is completed fails an attempt that is over", [
        (P + "endpoint.rs", """        let ghost x = *self;
        let r = self.vm.is_completed(handle);
""",
         """        let ghost x = *self;
        // A handle can be asked for only while the program runs
        if matches!(&self.vm.last_transition, Ok(State::Closed)) { let _ = self.vm.hit_error(closed()); }
        let r = self.vm.is_completed(handle);
""")], None),
    # "COMBINATOR_TYPE_UNKNOWN: should be treated as FIRST_COMPLETED" (protocol.proto)
    ("review 2: another code: a suspension calls a race unknown, which the runtime reads alike", [
        (P + "progress.rs", "proof fn lemma_polled(o: Opts,",
         """/// A race and a combinator that is not known settle alike.
proof fn lemma_race_unknown(d: Core, w: Fut, g0: Fut, g: Fut)
    requires trims(d, w, g0), g == g0 || (g0 is First && g is Unknown && children(g) == children(g0)),
    ensures trims(d, w, g),
{
    if g != g0 {
        let fs = children(g);
        assert forall|h: nat| #[trigger] leaf(g, h) <==> leaf(g0, h) by { lemma_leaf(g, h); lemma_leaf(g0, h); }
        assert forall|x: Core| #![trigger eval(x, g)] #![trigger eval(x, g0)] eval(x, g) == eval(x, g0) by {
            lemma_evals(x, fs);
            lemma_settle_among(g, evals(x, fs));
            lemma_settle_among(g0, evals(x, fs));
        }
        lemma_race_shaved(d, w, g0, g);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_race_shaved(d: Core, w: Fut, g0: Fut, g: Fut)
    requires shaved(d, w, g0), g0 is First, g is Unknown, children(g) == children(g0),
    ensures shaved(d, w, g),
{
    hide(shaved);
    hide(eval);
    lemma_shaved_kind(d, w, g0);
    assert forall|y: Fut| #[trigger] children(g).contains(y) implies exists|x: Fut| #[trigger] children(w).contains(x) && !spent(w, eval(d, x)) && shaved(d, x, y) by {
        let x = lemma_left_of(d, w, g0, y);
    }
    assert forall|x: Fut| #[trigger] children(w).contains(x) && !spent(w, eval(d, x)) implies exists|y: Fut| #[trigger] children(g).contains(y) && shaved(d, x, y) by {
        let y = lemma_leaves(d, w, g0, x);
    }
    lemma_shaved(d, w, g);
}

proof fn lemma_polled(o: Opts,"""),
        (P + "progress.rs", """        let ghost d = self.core();
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        let ghost d = self.core();
        let ghost (u0, g0) = (unresolved_future, fut(unresolved_future));
        let unresolved_future = match unresolved_future { UnresolvedFuture::FirstCompleted(v) => UnresolvedFuture::Unknown(v), other => other };
        proof { if u0 is FirstCompleted { lemma_kids(u0); lemma_kids(unresolved_future); } lemma_race_unknown(d, w, g0, fut(unresolved_future)); }
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""")], "ok"),
    ("review 2: the state keys are listed in any order", [
        (P + "context.rs", "                    n == self.values.size(), i <= n, vs == self.values.m(), sorted(keys.m()),\n",
         "                    n == self.values.size(), i <= n, vs == self.values.m(),\n"),
        (P + "context.rs", "                    insert_sorted(&mut keys, k.dup());\n",
         """                    let ghost s = keys.m();
                    let ghost q = k.m();
                    keys.0.push(k.dup());
                    proof {
                        let t = keys.m();
                        assert(t =~= s.push(q));
                        assert forall|x: Bytes| #[trigger] t.contains(x) <==> s.contains(x) || x == q by {
                            if s.contains(x) { let j = choose|j: int| 0 <= j < s.len() && s[j] == x; assert(t[j] == x); }
                            if x == q { assert(t[s.len() as int] == x); }
                            if t.contains(x) { let j = choose|j: int| 0 <= j < t.len() && t[j] == x; if j < s.len() { assert(s[j] == x); } }
                        }
                    }
""")], None),
    ("review 2: an await waits for a closure that it does not need", [
        (P + "progress.rs", """        let waiting_run_proposal = self.run_state.any_executing_in_this_set(&awaiting_on_handles);
        proof { lemma_runs_awaited(d, *old(self), awaiting_on_handles@, w, waiting_run_proposal); }
""",
         """        let waiting_run_proposal = self.run_state.any_executing();
        proof { lemma_runs_awaited(d, *old(self), awaiting_on_handles@, w, exists|h: u32| #[trigger] awaiting_on_handles@.contains(h) && d.runs.dom().contains(h as nat) && d.runs[h as nat]); }
""")], None),
    ("review 2: the attempt is ready after its first command", [
        (P + "vm.rs", "            Ok(State::WaitingStart) | Ok(State::WaitingReplayEntries) => Ok(false),\n",
         """            Ok(State::WaitingStart) => Ok(false),
            // The input is here: the program can start
            Ok(State::WaitingReplayEntries) => Ok(self.commands.len() > 0),
""")], None),
    ("review 2: the frames beyond a batch are dropped", [
        (P + "endpoint.rs", """        let mut open = true;
        proof {
""",
         """        let mut open = true;
        // One call does not hold the caller for longer than this
        let mut budget: u32 = 64;
        proof {
"""),
        (P + "endpoint.rs", "        while open && frames.len() > 0\n",
         "        while open && budget > 0 && frames.len() > 0\n"),
        (P + "endpoint.rs", """                progress_made = true;
                proof {
""",
         """                progress_made = true;
                budget -= 1;
                proof {
""")], None),
    ("review 2: a cancellation drops what has arrived", [
        (P + "progress.rs", "        let _ = self.async_results.take_handle(CANCEL_NOTIFICATION_HANDLE, Ghost(d));\n",
         """        let _ = self.async_results.take_handle(CANCEL_NOTIFICATION_HANDLE, Ghost(d));
        // The program unwinds now, and waits for nothing that has come before
        self.async_results.to_process = Queue::new();
""")], None),
    ("review 2: an awakeable is named by its handle", [
        (P + "calls.rs", "        Ok((signal_id, handle))\n",
         "        Ok((handle, handle))\n")], None),
    ("review 2: signal names are compared up to the shorter", [
        (P + "base.rs", "        if self.0.len() != other.0.len() { return false; }\n",
         ""),
        (P + "base.rs", """        while i < self.0.len()
            invariant self.0@.len() == other.0@.len(), i <= self.0@.len(), forall|k: int| 0 <= k < i ==> self.0@[k] == other.0@[k],
""",
         """        while i < self.0.len() && i < other.0.len()
            invariant i <= self.0@.len(), i <= other.0@.len(), forall|k: int| 0 <= k < i ==> self.0@[k] == other.0@[k],
"""),
        (P + "base.rs", "        proof { assert(self.0@ =~= other.0@); }\n",
         "        proof { if self.0@.len() == other.0@.len() { assert(self.0@ =~= other.0@); } }\n")], None),
    ("review 2: an await looks at the newest first", [
        (P + "async_results_state.rs", "        if let Some(notif) = self.to_process.pop_front() {\n",
         "        if let Some(notif) = self.to_process.0.pop_back() {\n")], None),
    ("review 2: the frames of a read are taken from the back", [
        (P + "endpoint.rs", """            if let Some(frame) = frames.pop_front() {
                progress_made = true;
                proof {
                    assert(frame == all[n]);
                    assert(all.skip(n).drop_first() =~= all.skip(n + 1));
""",
         """            if let Some(frame) = frames.pop_back() {
                progress_made = true;
                proof {
""")], None),
    ("review 2: what a replay writes does not reach the state", [
        (P + "calls.rs", "        ensures runs_code(self.core()) ==> r, self.phase() is Over || self.phase() is Start ==> !r,\n",
         "        ensures self.phase() is Live ==> r, self.phase() is Over || self.phase() is Start ==> !r,\n"),
        (P + "calls.rs", "        matches!(&self.last_transition, Ok(State::WaitingReplayEntries) | Ok(State::Replaying) | Ok(State::Processing))\n",
         "        matches!(&self.last_transition, Ok(State::Processing))\n")], None),
    ("review 2: an empty value reads as no value", [
        (P + "context.rs", "                Some(s) => EagerGetState::Value(s.dup()),\n",
         "                Some(s) => if s.is_empty() { EagerGetState::Empty } else { EagerGetState::Value(s.dup()) },\n")], None),
    ("review 2: the outcome of a closure is not recorded after a cancellation", [
        (P + "runs.rs", "        proof { assert(executes(c, h)); }\n",
         """        proof { assert(executes(c, h)); }
        // The invocation is cancelled: nobody waits for this result
        if self.has_cancel_pending() { proof { assert(told(o, c, out, *self, None)); } return Ok(()); }
""")], None),
    ("review 2: a run is done before its result is stored", [
        (P + "runs.rs", "            self.async_results.cache_run_completion(result_completion_id, value.dup());\n",
         """            self.async_results.cache_run_completion(result_completion_id, value.dup());
            // The result is known here: no need to wait for the ack
            self.async_results.insert_ready(Notification { id: NotificationId::CompletionId(result_completion_id), result: value.dup() });
""")], None),
    ("review 2: an await waits though results are unread", [
        (P + "async_results_state.rs", "        let mut unresolved_future = awaited;\n",
         """        let mut unresolved_future = awaited;
        let mut looked = false;
"""),
        (P + "async_results_state.rs", "                    if !self.pop_notification_queue() {\n",
         """                    // One at a time: the caller comes back
                    if looked || !self.pop_notification_queue() {
"""),
        (P + "async_results_state.rs", """                    proof {
                        lemma_look_later(d);
""",
         """                    looked = true;
                    proof {
                        lemma_look_later(d);
""")], None),
    ("review 2: a child whose id the program knows is forgotten", [
        (P + "runs.rs", """                self.tracked_invocation_ids.0.set(i, TrackedInvocationId { handle, invocation_id: Some(invocation_id) });
                proof { assert(self.tracked_invocation_ids.m() =~= c.children.update(i as int, Child { handle: h, id: Some(invocation_id.m()) })); }
""",
         """                // The program has the id now
                let _ = invocation_id;
""")], None),
    ("review 2: a step that was removed is skipped", [
        (P + "journal.rs", """        };
        if !actual.ty.same(&expected.ty()) { let e = self.fail(command_type_mismatch()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); }
""",
         """        };
        // The program may have lost a step since: look at the next one too
        let actual = if !actual.ty.same(&expected.ty()) { match self.commands.pop_front() { Some(next) => next, None => actual } } else { actual };
        if !actual.ty.same(&expected.ty()) { let e = self.fail(command_type_mismatch()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); }
""")], None),
    ("review 2: the name of a run is not compared", [
        (P + "messages.rs", """            let (a, b) = (self.cmd(), other.cmd());
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        self.result_completion_id.same(&other.result_completion_id) && self.name.same(&other.name)
    }
}

pub struct AttachInvocationCommandMessage {
""",
         """            let (a, b) = (self.cmd(), other.cmd());
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        // The name is for people
        self.result_completion_id.same(&other.result_completion_id)
    }
}

pub struct AttachInvocationCommandMessage {
""")], None),
    ("review 2: a replay that diverges suspends", [
        (P + "progress.rs", """        if !self.is_processing() {
            // This assertion proves the user mutated the code, adding an await point.
""",
         """        if self.context.input_is_closed && !self.is_processing() {
            // Nothing more comes in this attempt: the next one goes on from here
            let awaiting_on = self.async_results.resolve_unresolved_future(pending.future);
            let ghost t = tree(awaiting_on);
            self.hit_suspension_point(awaiting_on);
            proof { assert(self.out() =~= out + seq![OutMsg::Suspend(t)]); }
            return (Err(suspended()), Ghost((k, End::Suspend(t))));
        }
        if !self.is_processing() {
            // This assertion proves the user mutated the code, adding an await point.
"""),
        (P + "progress.rs", """    fn hit_suspension_point(&mut self, awaiting_on: Future)
        requires old(self).wf(), old(self).phase() is Live,
""",
         """    fn hit_suspension_point(&mut self, awaiting_on: Future)
        requires old(self).wf(), runs_code(old(self).core()),
""")], None),
    ("review 2: an old runtime is told to pause or to fail", [
        (P + "vm.rs", "        if e.code == codes::JOURNAL_MISMATCH && self.context.negotiated_protocol_version >= V7 {\n",
         "        if e.code == codes::JOURNAL_MISMATCH && self.context.negotiated_protocol_version >= V6 {\n")], None),
    # accepted then
    ("review 2: a suspension uses up the ids", [
        (P + "progress.rs", "        self.context.output.send_eof();\n",
         """        self.context.output.send_eof();
        // No id is given out after the end
        self.context.journal.completion_index = u32::MAX;
""")], None),
    ("review 2: an await suspends before its closure has run", [
        (P + "progress.rs", "        let PendingFuture { future: unresolved_future, handles: awaiting_on_handles, resolvable_by_run_acks } = pending;\n",
         """        let PendingFuture { future: unresolved_future, handles: awaiting_on_handles, resolvable_by_run_acks } = pending;

        // Nothing more comes in this attempt: do not start new work
        if self.context.input_is_closed && !self.ephemeral_commands.has_in_flight() && !self.run_state.any_executing() {
            let Ghost(t) = self.suspend_on(unresolved_future, Ghost(w));
            return (Err(suspended()), Ghost(End::Suspend(t)));
        }
"""),
        (P + "turns.rs", "    if c.phase is Replay { e == End::Fail(570) }\n",
         """    if c.phase is Replay { e == End::Fail(570) }
    else if c.input_closed && !reading(c) && !(exists|h: nat| #[trigger] c.runs.dom().contains(h) && c.runs[h]) { match e { End::Suspend(t) => tells(c, w, t), _ => false } }
""")], None),
    ("review 2: the state keys are listed in any order, helper too", [
        (P + "context.rs", "            r matches EagerGetStateKeys::Keys(ks) ==> lists_keys(self.m(), ks.m()),\n",
         "            r matches EagerGetStateKeys::Keys(ks) ==> !self.m().partial && forall|k: Bytes| #[trigger] ks.m().contains(k) <==> self.m().values.dom().contains(k) && self.m().values[k] is Some,\n"),
        (P + "context.rs", "                    n == self.values.size(), i <= n, vs == self.values.m(), sorted(keys.m()),\n",
         "                    n == self.values.size(), i <= n, vs == self.values.m(),\n"),
        (P + "context.rs", "                    insert_sorted(&mut keys, k.dup());\n",
         """                    let ghost s = keys.m();
                    let ghost q = k.m();
                    keys.0.push(k.dup());
                    proof {
                        let t = keys.m();
                        assert(t =~= s.push(q));
                        assert forall|x: Bytes| #[trigger] t.contains(x) <==> s.contains(x) || x == q by {
                            if s.contains(x) { let j = choose|j: int| 0 <= j < s.len() && s[j] == x; assert(t[j] == x); }
                            if x == q { assert(t[s.len() as int] == x); }
                            if t.contains(x) { let j = choose|j: int| 0 <= j < t.len() && t[j] == x; if j < s.len() { assert(s[j] == x); } }
                        }
                    }
""")], "whole"),
    ("review 2: an awakeable is named by its handle, helper too", [
        (P + "calls.rs", "            r matches Ok(p) ==> p.0 == old(self).core().next_sid && p.1 == old(self).core().next_handle,\n",
         "            r matches Ok(p) ==> p.1 == old(self).core().next_handle,\n"),
        (P + "calls.rs", "        Ok((signal_id, handle))\n",
         "        Ok((handle, handle))\n"),
        (P + "endpoint.rs", "            r matches Ok(p) ==> p.0 == old(self).core().next_sid && p.1 == old(self).core().next_handle,\n",
         "            r matches Ok(p) ==> p.1 == old(self).core().next_handle,\n")], None),
    ("review 2: an await looks at the newest first, helper too", [
        (P + "async_results_state.rs", "            r ==> forall|c: Core| #[trigger] old(self).holds(c) ==> self.holds(look(c)),\n",
         "            r ==> forall|c: Core| #[trigger] old(self).holds(c) ==> self.holds(Core { queue: c.queue.drop_last(), ready: pushed(c.ready, c.queue.last().id, c.queue.last().value), ..c }),\n"),
        (P + "async_results_state.rs", "        if let Some(notif) = self.to_process.pop_front() {\n",
         "        if let Some(notif) = self.to_process.0.pop_back() {\n")], None),
    ("review 2: an empty value reads as no value, helper too", [
        (P + "context.rs", "    known == match v { EagerGetState::Unknown => None, EagerGetState::Empty => Some(Value::Void), EagerGetState::Value(b) => Some(Value::Bytes(b.m())) }\n",
         "    known == match v { EagerGetState::Unknown => None, EagerGetState::Empty => if known == Some(Value::Bytes(seq![])) { known } else { Some(Value::Void) }, EagerGetState::Value(b) => Some(Value::Bytes(b.m())) }\n"),
        (P + "context.rs", "                Some(s) => EagerGetState::Value(s.dup()),\n",
         "                Some(s) => if s.is_empty() { proof { assert(s.m() =~= seq![]); } EagerGetState::Empty } else { EagerGetState::Value(s.dup()) },\n")], "whole"),
    ("review 2: the name of a run is not compared, helper too", [
        (P + "messages.rs", """    }

    // [port, T5, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        self.result_completion_id.same(&other.result_completion_id) && self.name.same(&other.name)
    }
}

pub struct AttachInvocationCommandMessage {
""",
         """    }

    // [port, T5, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(Cmd { name: self.cmd().name, ..other.cmd() }, self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        // The name is for people
        self.result_completion_id.same(&other.result_completion_id)
    }
}

pub struct AttachInvocationCommandMessage {
"""),
        (P + "messages.rs", """    // [port, T5]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
""",
         """    // [port, T5]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(if other is Run && self is Run { Cmd { name: self.cmd().name, ..other.cmd() } } else { other.cmd() }, self.cmd(), ignore_payload_equality),
    {
""")], "whole"),
    ("review 2: an old runtime is told to pause or to fail, helper too", [
        (P + "vm.rs", "pub open spec fn rated(o: Opts, x: Error) -> (nat, Behavior, Option<nat>) { (x.m().0, if x.code == 570 && o.ver >= 7 { o.on_mismatch } else { x.m().1 }, x.m().2) }\n",
         "pub open spec fn rated(o: Opts, x: Error) -> (nat, Behavior, Option<nat>) { (x.m().0, if x.code == 570 && o.ver >= 6 { o.on_mismatch } else { x.m().1 }, x.m().2) }\n"),
        (P + "vm.rs", "        if e.code == codes::JOURNAL_MISMATCH && self.context.negotiated_protocol_version >= V7 {\n",
         "        if e.code == codes::JOURNAL_MISMATCH && self.context.negotiated_protocol_version >= V6 {\n")], None),
    ("review 2: an await waits for a closure that it does not need, helper too", [
        (P + "progress.rs", """        let waiting_run_proposal = self.run_state.any_executing_in_this_set(&awaiting_on_handles);
        proof { lemma_runs_awaited(d, *old(self), awaiting_on_handles@, w, waiting_run_proposal); }
""",
         """        let waiting_run_proposal = self.run_state.any_executing();
        proof { lemma_runs_awaited(d, *old(self), awaiting_on_handles@, w, exists|h: u32| #[trigger] awaiting_on_handles@.contains(h) && d.runs.dom().contains(h as nat) && d.runs[h as nat]); }
"""),
        (P + "turns.rs", "    else if !c.input_closed { match e { End::Wait { input, run, hint } => input && run == some_run(c, w, true) && hints(o, c, w, hint), _ => false } }\n",
         "    else if !c.input_closed { match e { End::Wait { input, run, hint } => input && run == (exists|h: nat| #[trigger] c.runs.dom().contains(h) && c.runs[h]) && hints(o, c, w, hint), _ => false } }\n"),
        (P + "turns.rs", "    else if some_run(c, w, true) { e == (End::Wait { input: false, run: true, hint: None }) }\n",
         "    else if exists|h: nat| #[trigger] c.runs.dom().contains(h) && c.runs[h] { e == (End::Wait { input: false, run: true, hint: None }) }\n")], None),
    ("review 2: version 7 gets no hint, helper too", [
        (P + "progress.rs", "        if self.context.negotiated_protocol_version >= V7\n",
         "        if self.context.negotiated_protocol_version >= V8\n"),
        (P + "turns.rs", "    &&& o.ver >= 7 && exists|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending\n",
         "    &&& o.ver >= 8 && exists|h: nat| #[trigger] leaf(w, h) && state_of(c, h) is Pending\n")], None),
    ("review 2: the hint calls an attempt idle that has results to store, helper too", [
        (P + "progress.rs", "        let waiting_useful_run_work = self.run_state.any_executing() || resolvable_by_run_acks;\n",
         "        let waiting_useful_run_work = self.run_state.any_executing();\n"),
        (P + "turns.rs", "pub open spec fn at_work(c: Core, w: Fut) -> bool { (exists|h: nat| #[trigger] c.runs.dom().contains(h) && c.runs[h]) || would(c, w) is Done }\n",
         "pub open spec fn at_work(c: Core, w: Fut) -> bool { (exists|h: nat| #[trigger] c.runs.dom().contains(h) && c.runs[h]) }\n")], None),
    ("review 2: a replay that diverges suspends, helper too", [
        (P + "progress.rs", """        if !self.is_processing() {
            // This assertion proves the user mutated the code, adding an await point.
""",
         """        if self.context.input_is_closed && !self.is_processing() {
            // Nothing more comes in this attempt: the next one goes on from here
            let Ghost(t) = self.suspend_on(pending.future, Ghost(w));
            return (Err(suspended()), Ghost((k, End::Suspend(t))));
        }
        if !self.is_processing() {
            // This assertion proves the user mutated the code, adding an await point.
"""),
        (P + "progress.rs", """        requires old(self).wf(), old(self).core().phase is Live, trims(old(self).core(), w, fut(unresolved_future)),
        ensures
            self.wf(), self.opts() == old(self).opts(), self.core() == over(""",
         """        requires old(self).wf(), runs_code(old(self).core()), trims(old(self).core(), w, fut(unresolved_future)),
        ensures
            self.wf(), self.opts() == old(self).opts(), self.core() == over("""),
        (P + "progress.rs", """    fn hit_suspension_point(&mut self, awaiting_on: Future)
        requires old(self).wf(), old(self).phase() is Live,
""",
         """    fn hit_suspension_point(&mut self, awaiting_on: Future)
        requires old(self).wf(), runs_code(old(self).core()),
"""),
        (P + "turns.rs", "    if c.phase is Replay { e == End::Fail(570) }\n",
         """    if c.phase is Replay && c.input_closed { match e { End::Suspend(t) => tells(c, w, t), _ => false } }
    else if c.phase is Replay { e == End::Fail(570) }
""")], None),
]
