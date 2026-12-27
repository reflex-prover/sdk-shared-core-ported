"""Wrong ports: changes to the ported code that a reader might take for the original, by the clause of the property they break
(docs/ghost-log/restate/property-map.md). Verus must reject each one."""
import review4_ports

P = "ports/restate/"
A = P + "async_results_state.rs"
C = P + "contracts.rs"
E = P + "endpoint.rs"
J = P + "journal.rs"
K = "protocol/Restate/core.rs"

CASES = [
    # ---- R1: each result once, to its handle, in the journal's order ----
    ("a signal's delivery is handed out and stays", [
        (A, "        let res = deliveries.pop_front();\n", "        let res = match deliveries.front() { Some(v) => Some(v.dup()), None => None };\n")], None),
    ("the deliveries behind the first are dropped", [
        (A, "        if !deliveries.is_empty() {\n            self.ready.insert(id, deliveries);\n        }\n", "")], None),
    ("a second signal replaces the first (SignalDelivery::Overwrite)", [
        (A, "                if queue { e.push_back(result); }\n                self.ready.insert(id, e);\n", "                if queue { self.ready.insert(id, Queue::from(result)); } else { self.ready.insert(id, e); }\n")], None),
    ("the handle of a result that was taken stays", [
        (A, "        if handle != CANCEL_NOTIFICATION_HANDLE {\n            self.handle_mapping.remove(&handle);\n            // Don't remove the CANCEL handle mapping\n        }\n", "")], None),
    ("the cancel handle goes with the first cancellation", [
        (A, "        if handle != CANCEL_NOTIFICATION_HANDLE {\n            self.handle_mapping.remove(&handle);\n            // Don't remove the CANCEL handle mapping\n        }\n", "        self.handle_mapping.remove(&handle);\n")], None),
    ("an ack delivers another run's result", [
        (A, "            self.to_process.push_back(Notification { id: NotificationId::CompletionId(completion_id), result: res });\n",
         "            self.to_process.push_back(Notification { id: NotificationId::CompletionId(completion_id), result: NotificationResult::Void });\n")], None),
    ("an ack for a run that proposed nothing is ignored", [
        (A, "            Err(bad_propose_run_completion_ack())\n", "            Ok(())\n")], None),
    ("a notification is dropped while the journal is replayed", [
        (P + "input.rs", "            Ok(State::WaitingReplayEntries) | Ok(State::Replaying) | Ok(State::Processing) => {\n                match msg {\n                    Some(notification) => self.async_results.enqueue(notification),",
         "            Ok(State::WaitingReplayEntries) | Ok(State::Replaying) | Ok(State::Processing) => {\n                match msg {\n                    Some(notification) => if self.is_processing() { self.async_results.enqueue(notification) },")], None),
    ("the two handles of a call are swapped", [
        (P + "calls.rs", "        completion_ids.push(call_invocation_id_completion_id);\n        completion_ids.push(result_completion_id);\n", "        completion_ids.push(result_completion_id);\n        completion_ids.push(call_invocation_id_completion_id);\n")], None),
    ("two awakeables share an index", [
        (P + "context.rs", "        self.signal_index += 1;\n", "")], None),
    ("a run's proposal goes out under its handle, not its completion id", [
        (P + "runs.rs", "            self.context.output.send(OutMessage::ProposeRunCompletion { result_completion_id, result: value, requested_ack: true });",
         "            self.context.output.send(OutMessage::ProposeRunCompletion { result_completion_id: notification_handle, result: value, requested_ack: true });")], None),
    ("a run's result is kept but no ack is asked for", [
        (P + "runs.rs", "result: value, requested_ack: true });", "result: value, requested_ack: false });")], None),
    ("a run whose result is in the journal is executed again", [
        (P + "runs.rs", "            needs_execution = false;\n", "")], None),
    ("an ephemeral answer is delivered under any id", [
        (P + "ephemeral_commands.rs", "        if self.commands.contains_key(&completion_id) {\n            self.commands.insert(completion_id, Some(value));\n        }\n", "        self.commands.insert(completion_id, Some(value));\n")], None),
    # ---- a suspension tells the runtime what the attempt waits for ----
    ("a suspension leaves out the signals that have a name", [
        (A, "            Some(NotificationId::SignalName(name)) => {\n                future.waiting_named_signals.0.push(name.dup())\n            },\n", "            Some(NotificationId::SignalName(name)) => {},\n")], None),
    ("a suspension leaves out what nested futures wait for", [
        (A, "                    future.nested_futures.push(nested);\n", "")], None),
    ("a suspension does not say that a cancellation ends the wait", [
        (A, "            Some(NotificationId::SignalId(id)) => future.waiting_signals.0.push(*id),\n", "            Some(NotificationId::SignalId(id)) => if *id != 1 { future.waiting_signals.0.push(*id) },\n")], None),
    # ---- R2: a replay sees the order that the live run saw ----
    ("an await looks at two notifications at once", [
        (A, "            self.push_ready(notif.id, notif.result);\n            true\n",
         "            self.push_ready(notif.id, notif.result);\n            if let Some(next) = self.to_process.pop_front() { self.push_ready(next.id, next.result); }\n            true\n")], None),
    ("the first of several futures waits for all of them", [
        (A, "            if res.state.is_completed() {\n                any_completed = true;\n                proof { lemma_walk_cut(c, f, v0, v, p, i as int); }\n                break;\n            }\n",
         "            if res.state.is_completed() {\n                any_completed = true;\n                proof { lemma_walk_cut(c, f, v0, v, p, i as int); }\n            }\n")], None),
    ("one failed child ends the wait for a success", [
        (A, "                HandleState::Failed => {\n                    futures.swap_remove(i);\n", "                HandleState::Failed => {\n                    if futures.len() == 1 { futures.swap_remove(i); } else { return Err(HandleState::Failed); }\n")], None),
    ("one failed child does not end the wait for all successes", [
        (A, "                HandleState::Failed => {\n                    proof { lemma_walk_cut(c, f, v0, v, p, i as int); }\n                    futures.clear();\n                    return Err(HandleState::Failed);\n                },",
         "                HandleState::Failed => {\n                    futures.swap_remove(i);\n                    proof {\n                        assert(futures@ =~= dropped(v.update(i as int, g), i as int));\n                        lemma_walk_drop(c, f, v0, v, p, i as int, g);\n                        lemma_walked_drop(c, f, v0, v, p, i as int, h0, hs, pending_handles@);\n                        p = dropped(p, i as int);\n                    }\n                },")], None),
    ("an await during a replay waits for the runtime instead of failing", [
        (P + "progress.rs", "            let e = self.fail(uncompleted_do_progress_during_replay());\n            proof { assert(self.out() =~= out + error(o, 570)); }\n            return (Err(e), Ghost((k, End::Fail(570))));\n",
         "            return (Ok(AwaitResponse::WaitingExternalProgress { waiting_input: true, waiting_run_proposal: false }), Ghost((k, End::Wait { input: true, run: false, hint: None })));\n")], None),
    ("the cancellation is told before the children's ids are known", [
        (P + "progress.rs", "            if self.tracked_invocation_ids.0[i].is_resolved() {", "            if true {")], None),
    ("an attempt that waits for a run suspends", [
        (P + "progress.rs", "            if waiting_run_proposal {\n", "            if false {\n")], None),
    ("an attempt suspends while an ephemeral read is out", [
        (P + "progress.rs", "            if self.ephemeral_commands.has_in_flight() {\n", "            if false {\n")], None),
    # ---- R3: a replay that diverges writes nothing and ends with 570 ----
    ("a command of another type is taken for the journal's", [
        (J, "        if !actual.ty.same(&expected.ty()) { let e = self.fail(command_type_mismatch()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); }\n", "")], None),
    ("a command with other arguments is taken for the journal's", [
        (J, "        if !actual.header_eq(expected, ignore_payload_equality) { let e = self.fail(command_mismatch()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); }\n", "")], None),
    ("payloads are never compared", [
        (J, "        let ignore_payload_equality = self.context.non_deterministic_checks_ignore_payload_equality || unstable_serialization;\n        if !actual.header_eq",
         "        let ignore_payload_equality = true;\n        if !actual.header_eq")], None),
    ("a mismatch is reported as a protocol violation", [
        (J, "let e = self.fail(command_mismatch());", "let e = self.fail(unavailable_entry());")], None),
    ("the command that does not match is written", [
        (J, "        if !actual.header_eq(expected, ignore_payload_equality) { let e", "        if !actual.header_eq(expected, ignore_payload_equality) { self.context.output.send(OutMessage::End); let e")], None),
    ("the replay ends one command early", [
        (P + "vm.rs", "        if self.commands.is_empty() {\n            self.last_transition = Ok(State::Processing);", "        if self.commands.0.len() <= 1 {\n            self.last_transition = Ok(State::Processing);")], None),
    ("the journal counts as read one entry early", [
        (P + "input.rs", "            if entries_to_replay == self.received_entries {", "            if entries_to_replay <= self.received_entries + 1 {")], None),
    ("a state read of another key is taken for the journal's", [
        (P + "reads.rs", "        let expected = GetLazyStateCommandMessage { name, key, result_completion_id: completion_id };\n        proof { assert(expected.cmd() == wanted(c, ask, held)); }\n        if !get_lazy_state_command.header_eq(&expected, ignore_payload_equality) {", "        let expected = GetLazyStateCommandMessage { name, key, result_completion_id: completion_id };\n        proof { assert(expected.cmd() == wanted(c, ask, held)); }\n        if false {")], None),
    ("an ephemeral read during a replay goes out", [
        (P + "runs.rs", "        if !self.is_processing() {\n            let e = self.fail(ephemeral_command_during_replay());\n            proof { assert(self.out() =~= out + error(o, 570)); assert(told(o, c, out, *self, read)); }\n            return Err(e);\n        }\n", "")], None),
    ("the target of a send is not compared", [
        (P + "messages.rs", "        self.target_invocation_id.same(&other.target_invocation_id) && self.entry_name.same(&other.entry_name)", "        self.entry_name.same(&other.entry_name)")], None),
    ("the id of a call's result is not compared", [
        (P + "messages.rs", "            && self.result_completion_id.same(&other.result_completion_id)\n            && self.name.same(&other.name)\n    }\n}\n\npub struct OneWayCallCommandMessage", "            && self.name.same(&other.name)\n    }\n}\n\npub struct OneWayCallCommandMessage")], None),
    # ---- an attempt, its state and its end ----
    ("a new attempt goes on with the state of the last one", [
        (P + "endpoint.rs", "        self.vm = CoreVM::new(version, options, ignore_payload_equality, awaiting_on_policy);\n        self.journal.act(Ghost(Some(Act::Start { no })));", "        self.journal.act(Ghost(Some(Act::Start { no })));")], None),
    ("a second error goes out after the first", [
        (P + "vm.rs", "            Err(e) => return e.clone(),\n            Ok(_) => {},\n        }\n        self.fail(e)", "            _ => {},\n        }\n        self.context.output.is_closed = false;\n        self.fail(e)")], None),
    ("a cleared key is forgotten, and asked for again", [
        (P + "context.rs", "        self.values.insert(k, None);\n", "        self.values.remove(&k);\n")], None),
    ("the state after a clear counts as partial", [
        (P + "context.rs", "        self.values.clear();\n        self.is_partial = false;\n", "        self.values.clear();\n")], None),
    ("an unknown key reads as empty", [
        (P + "context.rs", "            None => if self.is_partial { EagerGetState::Unknown } else { EagerGetState::Empty },", "            None => EagerGetState::Empty,")], None),
    ("a run is executed twice at once", [
        (P + "run_state.rs", "                self.0.insert(handle, RunStateInner::Executing);\n", "")], None),
    # ---- found by reading the contracts for what they leave open (docs/ghost-log/restate/spec-changes.md) ----
    ("a replay that diverges is refused with another error", [
        (P + "calls.rs", "        let wake_up_time = wake_up_time_since_unix_epoch as u64;\n",
         "        let other = match self.commands.front() { Some(m) => !m.ty.same(&CommandType::Sleep), None => false };\n        if !self.is_processing() && other { let e = self.hit_error(unexpected_state()); return Err(e); }\n        let wake_up_time = wake_up_time_since_unix_epoch as u64;\n")], None),
    ("a read that diverges tells the program that it is suspended", [
        (P + "reads.rs", "        let expected = GetLazyStateCommandMessage { name, key, result_completion_id: completion_id };\n        proof { assert(expected.cmd() == wanted(c, ask, held)); }\n        if !get_lazy_state_command.header_eq(&expected, ignore_payload_equality) {\n            let e = self.fail(command_mismatch());\n            proof { lemma_read_fails(o, c, out, *self, ask, lax); }\n            return Err(e);\n",
         "        let expected = GetLazyStateCommandMessage { name, key, result_completion_id: completion_id };\n        proof { assert(expected.cmd() == wanted(c, ask, held)); }\n        if !get_lazy_state_command.header_eq(&expected, ignore_payload_equality) {\n            let e = self.fail(command_mismatch());\n            proof { lemma_read_fails(o, c, out, *self, ask, lax); }\n            return Err(suspended());\n")], None),
    ("a call that comes too early tells the program that the attempt is over", [
        (P + "vm.rs", "        let r = self.hit_error(e);\n        Err(r)\n    }\n\n    // [port, T8]\n    pub fn verify_feature_support", "        let _ = self.hit_error(e);\n        Err(closed())\n    }\n\n    // [port, T8]\n    pub fn verify_feature_support")], None),
    ("the host's error is reported as another one", [
        (P + "runs.rs", "        self.hit_error(error);\n", "        self.hit_error(unexpected_state());\n")], None),
    ("a call that needs nothing is refused in an old version", [
        (P + "calls.rs", "        if target.affinity != 0 {\n            self.verify_feature_support(V9)?;\n        }\n", "        self.verify_feature_support(V9)?;\n")], None),
    ("the outcome of a closure is refused", [
        (P + "runs.rs", "        if !self.run_state.is_executing(notification_handle) { let e", "        if !self.run_state.is_executing(notification_handle) || matches!(&value, RunExitResult::Success(_)) { let e")], None),
    ("a read that the runtime cannot answer looks as if it had gone out", [
        (P + "runs.rs", "                    proof { assert(self.out() =~= out + error(o, 500)); assert(told(o, c, out, *self, read)); }\n                    return Err(e);", "                    proof { assert(self.out() =~= out + error(o, 500)); assert(told(o, c, out, *self, read)); }\n                    return Ok(self.ephemeral_commands.last_completion_id);")], None),
    ("the children are cancelled, but one", [
        (P + "progress.rs", "        while self.tracked_invocation_ids.0.len() > 0\n", "        while self.tracked_invocation_ids.0.len() > 1\n")], None),
    ("a cancellation is told and not taken", [
        (P + "progress.rs", "        let _ = self.async_results.take_handle(CANCEL_NOTIFICATION_HANDLE, Ghost(d));\n", "")], None),
    ("a sleep that does not fit is cut", [
        (P + "calls.rs", "            let e = self.hit_error(out_of_bounds_duration());\n            return Err(e);\n        }\n        let wake_up_time =", "        }\n        let wake_up_time =")], None),
    # ---- the clauses that the first review made exact, broken in other ways ----
    ("the policy is not told of the tries before this attempt", [
        (P + "runs.rs", "                let mut retry_info = if self.processing_first_entry {\n", "                let mut retry_info = if false {\n")], None),
    ("the policy is told of tries that were made for an entry that is stored", [
        (P + "runs.rs", "                let mut retry_info = if self.processing_first_entry {\n", "                let mut retry_info = if true {\n")], None),
    ("the time since the last entry counts although nothing was tried", [
        (P + "context.rs", "retry_loop_duration: if start_info.retry_count_since_last_stored_entry == 0 { 0 } else { start_info.duration_since_last_stored_entry },", "retry_loop_duration: start_info.duration_since_last_stored_entry,")], None),
    ("the delay that the policy asks for is dropped", [
        (P + "runs.rs", "                        error.next_retry_delay = next_retry_interval;\n", "")], None),
    ("the policy pauses, and the invocation is retried", [
        (P + "runs.rs", "                        error.behavior = ErrorBehavior::Pause;\n", "")], None),
    ("a call after a suspension says that the program came too early", [
        (P + "vm.rs", "            Ok(State::Closed) => closed(),\n            Ok(_) => unexpected_state(),\n", "            Ok(_) => unexpected_state(),\n")], None),
    ("an attempt that failed is ready, or not, but not over", [
        (P + "vm.rs", "            Ok(State::Closed) => Err(closed()),\n            Err(e) => Err(e.clone()),\n", "            Ok(State::Closed) => Err(closed()),\n            Err(_) => Ok(false),\n")], None),
    ("a replay counts as processing", [
        (P + "vm.rs", "            Ok(State::Replaying) => VmState::Replaying,\n", "            Ok(State::Replaying) => VmState::Processing,\n")], None),
    ("the hint goes out although the host asked for none", [
        (P + "progress.rs", "                AwaitingOnPolicy::DontSend => false,\n", "                AwaitingOnPolicy::DontSend => true,\n")], None),
    ("the hint is sent while a closure executes", [
        (P + "progress.rs", "                AwaitingOnPolicy::DontSendWhenExecutingRun => !waiting_useful_run_work,\n", "                AwaitingOnPolicy::DontSendWhenExecutingRun => true,\n")], None),
    ("the hint forgets the results that only wait for their acknowledgement", [
        (P + "progress.rs", "let waiting_useful_run_work = self.run_state.any_executing() || resolvable_by_run_acks;", "let waiting_useful_run_work = self.run_state.any_executing();")], None),
    ("a race is suspended as if it waited for all", [
        (P + "async_results_state.rs", "            UnresolvedFuture::FirstCompleted(c) => {\n                future.combinator_type = 1;\n", "            UnresolvedFuture::FirstCompleted(c) => {\n                future.combinator_type = 2;\n")], None),
    ("a nested await is suspended as one list", [
        (P + "async_results_state.rs", "                    future.nested_futures.push(nested);\n", "                    let mut nested = nested;\n                    future.waiting_completions.0.append(&mut nested.waiting_completions.0);\n")], None),
    ("an await that acknowledgements will fail counts as one they do not settle", [
        (P + "async_results_state.rs", "            Some(res) => if res.is_failure() { HandleState::Failed } else { HandleState::Succeeded },\n            None => HandleState::Pending,\n        }\n    }\n\n    // [port, T3]\n    pub fn non_deterministic_find_id",
         "            Some(res) => if res.is_failure() { HandleState::Pending } else { HandleState::Succeeded },\n            None => HandleState::Pending,\n        }\n    }\n\n    // [port, T3]\n    pub fn non_deterministic_find_id")], None),
    ("a missing feature is named before an argument that no version carries", [
        (P + "calls.rs", "        if is_empty(&target.idempotency_key) { let e", "        if target.affinity != 0 { self.verify_feature_support(V9)?; }\n        if is_empty(&target.idempotency_key) { let e")], None),
    ("an error of the host that an old version cannot carry goes out as it is", [
        (P + "runs.rs", "        if !matches!(error.behavior, ErrorBehavior::Retry) {\n", "        if false {\n")], None),
    ("a closed attempt that is asked for a missing feature says 598", [
        (P + "vm.rs", "            let r = self.hit_error(unsupported_feature());\n", "            let e = if matches!(&self.last_transition, Ok(State::Closed)) { closed() } else { unsupported_feature() };\n            let r = self.hit_error(e);\n")], None),
    ("the last output does not say that it is the last", [
        (P + "vm.rs", "        &&& self.context.output.is_closed <==> self.phase() is Over\n", "        &&& self.context.output.is_closed ==> self.phase() is Over\n")], "in published"),
    ("a failed call may tell another error than the runtime gets", [
        (P + "vm.rs", "    &&& !(x.phase() is Over) && y.phase() is Over ==> y.out().len() > 0 && y.ending() == last_error(y.out())\n", "    &&& !(x.phase() is Over) && y.phase() is Over ==> y.out().len() > 0\n")], "in published"),
    ("the await's contract promises less: nothing of how the attempt ended", [
        (P + "endpoint.rs", "ensures tells_await(old(self).vm, self.vm, r), self.inv(),", "ensures self.inv(),")], "in contracts"),
    ("after a bad frame the machine keeps another behavior than it sent", [
        (P + "endpoint.rs", "                let ok = self.vm.new_message(msg).is_ok();\n", "                let ok = self.vm.new_message(msg).is_ok();\n                if let Err(e) = &self.vm.last_transition { let mut e = e.clone(); e.behavior = ErrorBehavior::Pause; self.vm.last_transition = Err(e); }\n")], None),
    ("an input that ends early leaves another delay than was sent", [
        (P + "endpoint.rs", "        self.vm.notify_input_closed();\n", "        self.vm.notify_input_closed();\n        if let Err(e) = &self.vm.last_transition { let mut e = e.clone(); e.next_retry_delay = Some(0); self.vm.last_transition = Err(e); }\n")], None),
    ("the policy is specified as one that never pauses", [
        (P + "runs.rs", "if o.ver < 6 && failure_metadata(x) || o.ver < 7 && pauses { Some(573) }", "if o.ver < 6 && failure_metadata(x) { Some(573) }")], "in published"),
    # ---- after the end: an attempt that is over without an error (the clauses that the second review made exact) ----
    ("a command after the end is reported as a mismatch", [
        (P + "input.rs", "            _ => return Err(unexpected_entry_message()),\n", "            Ok(State::Closed) => return Err(command_type_mismatch()),\n            _ => return Err(unexpected_entry_message()),\n")], None),
    ("octets that are no message are ignored after the end", [
        (P + "input.rs", "            Message::DecodingError => Err(decoding_error()),\n",
         "            Message::DecodingError => if matches!(&self.last_transition, Ok(State::Closed)) { Ok(()) } else { Err(decoding_error()) },\n")], None),
    ("a message that only the service sends is ignored after the end", [
        (P + "input.rs", "            Message::Unexpected => Err(unexpected_input_message()),\n",
         "            Message::Unexpected => if matches!(&self.last_transition, Ok(State::Closed)) { Ok(()) } else { Err(unexpected_input_message()) },\n")], None),
    ("a bad frame after the end is reported as another error", [
        (E, "                self.vm.hit_error(e);\n                self.note(Ghost(y), Ghost(ev));\n",
         "                let e = if self.vm.context.output.is_closed { unexpected_state() } else { e };\n                self.vm.hit_error(e);\n                self.note(Ghost(y), Ghost(ev));\n")], None),
    ("the last output taken uses up the handles", [
        (E, "        self.journal.flush();\n", "        if self.vm.context.output.is_closed { self.vm.async_results.next_notification_handle = u32::MAX; }\n        self.journal.flush();\n")], None),
    ("closing the input of a closed attempt uses up the handles", [
        (P + "input.rs", "        self.context.input_is_closed = true;\n",
         "        self.context.input_is_closed = true;\n        if matches!(&self.last_transition, Ok(State::Closed)) { self.async_results.next_notification_handle = u32::MAX; }\n")], None),
    ("an outcome that comes after the end is an error that the caller is not told", [
        (P + "runs.rs", "            Ok(_) => { proof { assert(told(o, c, out, *self, None)); } return Ok(()); },\n        }\n        // [port, T10] a handle",
         "            Ok(_) => { if matches!(&self.last_transition, Ok(State::Closed)) { self.hit_error(closed()); } return Ok(()); },\n        }\n        // [port, T10] a handle")], None),
    ("the contract of the input leaves open what a late frame does", [
        (E, "            old(self).vm.phase() is Over && old(self).vm.ending() is None ==> self.vm.ending() == late_error(old(self).vm.opts(), frames@),\n", "")], "in contracts"),
    ("the contract of closing the input leaves open what it does to a closed attempt", [
        (E, "ensures self.inv(), self.did(*old(self), Some(Event::CloseInput)), old(self).vm.phase() is Over ==> self.vm.ending() == old(self).vm.ending(),",
         "ensures self.inv(), self.did(*old(self), Some(Event::CloseInput)),")], "in contracts"),
    ("the contract of a question leaves open what it does to a closed attempt", [
        (E, "{ Some(Event::Peek(handle as nat)) } else { None }), self.vm.ending() == old(self).vm.ending(),\n", "{ Some(Event::Peek(handle as nat)) } else { None }),\n")], "in contracts"),
    ("the contract of the output leaves open what waits then", [
        (E, "            self.journal.waiting() == Seq::<OutMsg>::empty(),\n", "")], "in contracts"),
    ("a late command is specified as one to ignore", [
        (P + "input.rs", "InMsg::Broken => Some(500), InMsg::Start { .. } | InMsg::Cmd(_) | InMsg::Other => Some(571)", "InMsg::Cmd(_) => None, InMsg::Broken => Some(500), InMsg::Start { .. } | InMsg::Other => Some(571)")], "in published"),
    ("a record is specified without what the specification allows", [
        (P + "vm_log.rs", "self.log@.consts() == old.log@.consts() && may(old.opts(), old.sdk(), x)\n", "self.log@.consts() == old.log@.consts()\n")], "in published"),
    ("the room of an attempt that is over is specified as whatever it is", [
        (P + "vm.rs", "bool { y.phase() is Over && y.ending() is None ==> y.room() == x.room() }", "bool { true }")], "in published"),
    # ---- twins.rs: two endpoints that look the same behave the same. It fails if a contract says less, here of the second statement ----
    ("twins: the contracts leave open what a late frame does", [
        (C, "        old(x).core().phase is Over && old(x).vm.ending() is None ==> x.vm.ending() == late_error(old(x).vm.opts(), frames@),\n", "")], "in twins"),
    ("twins: the contracts leave open what closing the input does to a closed attempt", [
        (C, "ensures x.did(*old(x), Some(Event::CloseInput)), old(x).core().phase is Over ==> x.vm.ending() == old(x).vm.ending(),", "ensures x.did(*old(x), Some(Event::CloseInput)),")], "in twins"),
    ("twins: the contracts leave open what a question does to a closed attempt", [
        (C, "{ Some(Event::Peek(handle as nat)) } else { None }), x.vm.ending() == old(x).vm.ending(),\n", "{ Some(Event::Peek(handle as nat)) } else { None }),\n")], "in twins"),
    ("twins: the contracts leave open whether there is room once the output is taken", [
        (C, " x.vm.room() == old(x).vm.room(),\n", "\n")], "in twins"),
    ("twins: the contracts leave open what waits once the output is taken", [
        (C, "        x.journal.waiting().len() == 0,\n", "")], "in twins"),
    ("twins: the contracts leave open which error the host's becomes", [
        (C, "        old(x).vm.ending() is None ==> x.vm.ending() == Some(taken_as(old(x).vm.opts(), error)),\n", "")], "in twins"),
    ("twins: the contracts leave open whether a run was replayed", [
        (C, "(a matches Answer::Run(h) ==> h.replayed == has_note(old(x).core(), NoteId::Completion(old(x).core().next_cid)))", "true")], "in twins"),
    ("twins: the contracts leave open which input is returned", [
        (C, "        r matches Ok(m) ==> old(x).core().replay[0].cmd == Some(m.cmd()),\n", "")], "in twins"),
    ("twins: the contracts leave open the error of an attempt that is over", [
        (C, "(r matches Err(e) && e.m() == (match x.vm.ending() { Some(e) => e, None => (598nat, Behavior::Retry, None::<nat>) }))", "r is Err")], "in twins"),
    # ---- which calls are refused: the definition changes along with the code. Only published.rs says what it was ----
    ("a limit key goes out in a version that lacks it, by definition too", [
        (P + "vm.rs", "ver < 7 && (args[5] != none || args[6] != none)", "ver < 7 && args[5] != none"),
        (P + "calls.rs", "        if target.limit_key.is_some() {\n            self.verify_feature_support(V7)?;\n        }\n", "")], None),
    ("a deployment goes out in a version that lacks it, by definition too", [
        (P + "vm.rs", " || ver < 9 && args[7] != Arg::Num(0)", ""),
        (P + "calls.rs", "        if target.affinity != 0 {\n            self.verify_feature_support(V9)?;\n        }\n", "")], "in published"),
    ("the scope of an invocation to attach to goes out in a version that lacks it, by definition too", [
        (P + "vm.rs", "args.len() > 2 && ver < 7 && args.last() != none,", "false,"),
        (P + "calls.rs", "return Err(e); }\n                self.verify_feature_support(V7)?;\n", "return Err(e); }\n")], None),
    ("a signal carries the metadata of a failure in a version that lacks it, by definition too", [
        (P + "vm.rs", "o.ver < 6 && with_metadata(cmd.payload) { Some(573) }", "o.ver < 6 && !(cmd.ty is SendSignal) && with_metadata(cmd.payload) { Some(573) }"),
        (P + "calls.rs", "        self.verify_error_metadata_feature_support(&result)?;\n        self.non_completable_entry(CommandMessage::SendSignal(", "        self.non_completable_entry(CommandMessage::SendSignal(")], None),
    # ---- what a suspension says of nested awaits (review round 4) ----
    ("the model leaves open which combinators a suspension has", [
        (K, "    &&& shaved(c, w, g)\n", "")], "in twins"),
    ("the model lets a suspension have nodes that are over", [
        (K, "fs.contains(x) && !spent(f, eval(c, x)) && shaved(c, x, y)\n", "fs.contains(x) && shaved(c, x, y)\n")], "in resolve"),
    ("the model takes a race for a wait for all", [
        (K, "        Fut::All(_) => g is All,\n", "        Fut::All(_) => g is All || g is First,\n")], "in trees"),
]


def told(label, *swaps):
    """The port of review 4 that suspends the first success of races as another combinator, for other combinators."""
    case = next(c for c in review4_ports.CASES if c[0] == "review 4: the first success of races is suspended as a wait for all of them")
    edits = [list(e) for e in case[1]]
    for old, new in swaps:
        hits = [e for e in edits if old in e[2]]
        assert len(hits) == 1 and hits[0][2].count(old) == 1, old
        hits[0][2] = hits[0][2].replace(old, new)
    return (label, [tuple(e) for e in edits], case[2])


# Both settle as the await does, even when no combinator is cut short, if a race counts as a success however it ends
CASES += [
    told("all of races is suspended as a wait until all have settled",
         ("requires f is Any, g == Fut::All(", "requires f is Every, g == Fut::All("),
         ("UnresolvedFuture::FirstSucceededOrAllFailed(v) if only_nodes(&v)", "UnresolvedFuture::AllSucceededOrFirstFailed(v) if only_nodes(&v)")),
    told("the first success of races is suspended as a race",
         ("requires f is Any, g == Fut::All(", "requires f is Any, g == Fut::First("),
         ("let r = UnresolvedFuture::AllCompleted(v);", "let r = UnresolvedFuture::FirstCompleted(v);")),
]
