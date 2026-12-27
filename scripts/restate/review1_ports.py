"""The 26 wrong ports of the first review by a fresh reader (docs/ghost-log/restate/spec-changes.md). The contracts of that time accepted
twelve of them, marked `accepted then`. Verus must reject each one."""
P = "ports/restate/"
A = P + "async_results_state.rs"
R = P + "runs.rs"
V = P + "vm.rs"
G = P + "progress.rs"

FIND_HANDLE = """    pub fn handle_of(&self, id: &NotificationId) -> Option<u32> {
        let n = self.handle_mapping.count();
        let mut i = 0;
        while i < n
            invariant n == self.handle_mapping.size(), i <= n,
            decreases n - i,
        {
            let (h, x) = self.handle_mapping.entry(i);
            if x.same(id) { return Some(*h); }
            i += 1;
        }
        None
    }

"""
POP = "    // Returns false if there's no more to_process\n    // [port, T4]\n    fn pop_notification_queue(&mut self) -> (r: bool)\n"
EXECUTE = """        // We couldn't find any notification for the given ids, let's check if there's some run to execute
        if let Some(run_to_execute) = self.run_state.try_execute_run(&pending.handles) {
            proof {
                assert(waits_on(d, w, run_to_execute));
                assert(some_run(d, w, false));
            }
            return (Ok(AwaitResponse::ExecuteRun(run_to_execute)), Ghost((k, End::Run(run_to_execute as nat))));
        }
"""
DIVERGED = """        if !self.is_processing() {
            // This assertion proves the user mutated the code, adding an await point.
"""

CASES = [
    ("review 1: the id of a child is taken, and the program never gets it", [
        (G, "match self.async_results.copy_handle(handle, Ghost(d)) {", "match self.async_results.take_handle(handle, Ghost(d)) {")], None),
    ("review 1: a signal that nobody listens for yet is dropped", [
        (A, POP, FIND_HANDLE + POP),
        (A, "            self.push_ready(notif.id, notif.result);\n",
         "            // nobody listens for this signal: there is no handle to deliver it to\n            let wanted = matches!(&notif.id, NotificationId::CompletionId(_)) || self.handle_of(&notif.id).is_some();\n            if wanted { self.push_ready(notif.id, notif.result); }\n")], None),
    ("review 1: two handles of one signal are one", [
        (A, POP, FIND_HANDLE + POP),
        (P + "calls.rs", "            listens(old(self).opts(), old(self).core(), old(self).out(), *self, Some(signal_name.m()), r is Ok),\n            r matches Ok(h) ==> h == old(self).core().next_handle,\n",
         "            r is Err ==> listens(old(self).opts(), old(self).core(), old(self).out(), *self, Some(signal_name.m()), false),\n            r is Ok ==> listens(old(self).opts(), old(self).core(), old(self).out(), *self, Some(signal_name.m()), true) || told(old(self).opts(), old(self).core(), old(self).out(), *self, None),\n"),
        (P + "calls.rs", "        let handle = self.async_results.create_handle_mapping(NotificationId::SignalName(signal_name));\n",
         "        let id = NotificationId::SignalName(signal_name);\n        // The signal has a handle already\n        if let Some(handle) = self.async_results.handle_of(&id) { proof { assert(told(o, c, out, *self, None)); } return Ok(handle); }\n        let handle = self.async_results.create_handle_mapping(id);\n")], "whole"),
    ("review 1: the proposed result is kept under the handle", [
        (R, "self.async_results.cache_run_completion(result_completion_id, value.dup());", "self.async_results.cache_run_completion(notification_handle, value.dup());")], None),
    ("review 1: an acknowledged result overtakes the queue", [
        (A, "                queue: c.queue.push(crate::protocol::Restate::types::Note { id: NoteId::Completion(completion_id as nat), value: c.proposed[completion_id as nat] }),\n",
         "                ready: pushed(c.ready, NoteId::Completion(completion_id as nat), c.proposed[completion_id as nat]),\n"),
        (A, "            self.to_process.push_back(Notification { id: NotificationId::CompletionId(completion_id), result: res });\n",
         "            // The result is known: it is ready at once\n            self.push_ready(NotificationId::CompletionId(completion_id), res);\n")], "whole"),
    ("review 1: the newest delivery of a signal comes first", [
        (A, "        let res = deliveries.pop_front();\n", "        let res = deliveries.0.pop_back();\n")], None),
    ("review 1: a replayed read sees the state of now", [
        (P + "reads.rs", "        let ghost held = get_eager_state_command.cmd();\n        let expected = GetEagerStateCommandMessage {", "        let ghost held = get_eager_state_command.cmd();\n        let now = self.eager_state.get(&key);\n        let expected = GetEagerStateCommandMessage {"),
        (P + "reads.rs", "            None => { let e = self.fail(empty_get_eager_state()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },\n        };\n",
         "            None => { let e = self.fail(empty_get_eager_state()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },\n        };\n        // The state map is what the runtime sent last\n        let notification_result = match now {\n            EagerGetState::Value(v) => NotificationResult::Value(v),\n            EagerGetState::Empty => NotificationResult::Void,\n            EagerGetState::Unknown => notification_result,\n        };\n")], None),
    ("review 1: a notification does not count as a known entry", [
        (P + "input.rs", "            _ => return Err(unexpected_state()),\n        }\n\n        self.post_receive_entry();\n        Ok(())\n", "            _ => return Err(unexpected_state()),\n        }\n\n        Ok(())\n")], None),
    # accepted then
    ("review 1: a closure's outcome is refused before version 7", [
        (R, "        if retry_policy.should_pause_on_max_attempts() {\n            self.verify_feature_support(V7)?;\n        }\n", "        self.verify_feature_support(V7)?;\n")], None),
    ("review 1: a cancellation jumps the queue", [
        (A, "            self.to_process.m() == old(self).to_process.m().push(notification.m()), self.ready == old(self).ready,\n",
         "            self.to_process.m() == (if notification.id.m() == NoteId::Signal(1) { seq![notification.m()] + old(self).to_process.m() } else { old(self).to_process.m().push(notification.m()) }), self.ready == old(self).ready,\n"),
        (A, "        self.to_process.push_back(notification);\n",
         "        // A cancellation is urgent\n        if matches!(&notification.id, NotificationId::SignalId(1)) { self.to_process.0.push_front(notification); } else { self.to_process.push_back(notification); }\n        proof { assert(self.to_process.m() =~= if notification.id.m() == NoteId::Signal(1) { seq![notification.m()] + old(self).to_process.m() } else { old(self).to_process.m().push(notification.m()) }); }\n")], "in input"),
    ("review 1: is_completed sees what has only arrived", [
        (R, "    pub fn is_completed(&self, handle: u32) -> (r: bool)\n",
         "    fn has_arrived(&self, handle: u32) -> bool {\n        match &self.last_transition { Ok(State::Replaying) | Ok(State::Processing) => {}, _ => return false }\n        match self.async_results.handle_mapping.get(&handle) { Some(id) => self.async_results.non_deterministic_find_id(id, Ghost(self.parts())), None => false }\n    }\n\n    pub fn is_completed(&self, handle: u32) -> (r: bool)\n"),
        (R, "        !self.has_cancel_pending() && self._is_completed(handle)\n", "        !self.has_cancel_pending() && (self._is_completed(handle) || self.has_arrived(handle))\n")], None),
    ("review 1: the program ends one command before the journal", [
        (R, "        self.expect_running()?;\n        if self.is_processing() {\n            self.context.output.send(OutMessage::End);", "        self.expect_running()?;\n        // The last command is the output, which has been stored\n        if self.is_processing() || self.commands.len() == 1 {\n            self.context.output.send(OutMessage::End);")], None),
    ("review 1: an await that the journal does not know runs a closure", [
        (G, DIVERGED, EXECUTE + DIVERGED)], None),
    # accepted then
    ("review 1: after a mismatch the calls say that the attempt is suspended", [
        (V, "                proof { assert(told(old(self).opts(), old(self).core(), old(self).out(), *self, None)); }\n                return Err(e.clone());\n",
         "                proof { assert(told(old(self).opts(), old(self).core(), old(self).out(), *self, None)); }\n                return Err(if e.code == codes::JOURNAL_MISMATCH { suspended() } else { e.clone() });\n")], None),
    # accepted then
    ("review 1: the end of a failed attempt is a success", [
        (R, "        if matches!(&self.last_transition, Ok(State::Closed)) {\n            // Tolerate", "        if matches!(&self.last_transition, Ok(State::Closed) | Err(_)) {\n            // Tolerate")], None),
    # accepted then
    ("review 1: an await that comes too early says that the attempt is suspended", [
        (G, "        self.expect_running()?;\n        proof { assert(at(o, c, out, f, 0, *self)); }\n",
         "        if matches!(&self.last_transition, Ok(State::WaitingStart) | Ok(State::WaitingReplayEntries)) {\n            let _ = self.hit_error(unexpected_state());\n            return Err(suspended());\n        }\n        self.expect_running()?;\n        proof { assert(at(o, c, out, f, 0, *self)); }\n")], None),
    # accepted then
    ("review 1: after a suspension the calls say that the journal does not match", [
        (V, "            Ok(State::Closed) => closed(),\n            Ok(_) => unexpected_state(),\n",
         "            Ok(State::Closed) => {\n                proof { assert(told(old(self).opts(), old(self).core(), old(self).out(), *self, None)); }\n                return Err(command_mismatch());\n            },\n            Ok(_) => unexpected_state(),\n")], None),
    # accepted then
    ("review 1: the outcome of a closure is taken after a failure", [
        (R, "            Err(e) => { proof { assert(told(o, c, out, *self, None)); } return Err(e.clone()); },\n", "            Err(_) => { proof { assert(told(o, c, out, *self, None)); } return Ok(()); },\n")], None),
    # accepted then
    ("review 1: the stream of a failed attempt stays open", [
        (V, "        &&& self.context.output.is_closed <==> self.phase() is Over\n", "        &&& self.context.output.is_closed ==> self.phase() is Over\n        &&& self.last_transition matches Ok(State::Closed) ==> self.context.output.is_closed\n"),
        (V, "        self.last_transition = Err(e.clone());\n        // We write", "        if self.last_transition.is_err() { self.last_transition = Err(e.clone()); return e; }\n        self.last_transition = Err(e.clone());\n        // We write"),
        (V, "next_retry_delay: e.next_retry_delay });\n        self.context.output.send_eof();\n", "next_retry_delay: e.next_retry_delay });\n")], "whole"),
    # accepted then
    ("review 1: what the version lacks fails the invocation for good", [
        (V, "            let r = self.hit_error(unsupported_feature());\n", "            let mut e = unsupported_feature();\n            e.behavior = ErrorBehavior::Fail;\n            let r = self.hit_error(e);\n")], None),
    # accepted then
    ("review 1: the hint denies that a closure executes", [
        (G, "                hint = Some((tree(awaiting_on), waiting_useful_run_work));\n", "                hint = Some((tree(awaiting_on), false));\n"),
        (G, "executing_side_effects: waiting_useful_run_work });", "executing_side_effects: false });")], None),
    # accepted then
    ("review 1: the suspension names an id that nobody awaits", [
        (G, "        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);\n        let ghost t = tree(awaiting_on);\n",
         "        let mut awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);\n        awaiting_on.waiting_completions.0.push(0);\n        let ghost t = tree(awaiting_on);\n")], None),
    ("review 1: a notification that cannot be read is skipped", [
        (P + "input.rs", "                    Some(notification) => self.async_results.enqueue(notification),\n                    None => return Err(decoding_error()),\n", "                    Some(notification) => self.async_results.enqueue(notification),\n                    None => {},\n")], None),
    ("review 1: a cancellation goes on after a mismatch", [
        (G, "        if let Err(e) = res { return Err(e); }\n", "        // The program has to know of the cancellation in any case\n        if res.is_err() { return Ok(AwaitResponse::CancelSignalReceived); }\n")], None),
    # accepted then
    ("review 1: a closure's failure that may be tried again is final", [
        (R, "                        error.next_retry_delay = next_retry_interval;\n", "                        error.next_retry_delay = next_retry_interval;\n                        error.behavior = ErrorBehavior::Fail;\n")], None),
    # accepted then
    ("review 1: a run answers without saying whether the journal has its result", [
        (P + "endpoint.rs", "            Syscall::Run { name } => Answer::Run(self.sys_run(name)?),\n", "            Syscall::Run { name } => Answer::Handle(self.sys_run(name)?.handle),\n")], None),
]
