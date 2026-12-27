"""The wrong versions of the case that Verus must reject, and the other fixes it must accept.

A case is (label, edits, how). An edit is (path under src/, old text, new text); the old text occurs once. `how`:
  None     verify the module of the edited file only
  "whole"  verify the whole case: the change breaks its users
  "in M"   verify module M only: one of the port, or a whole path
  "ok"     the change must verify
What Verus must report for each is in expected.json."""
import check1_ports
import check2_ports
import check4_ports
import review1_ports
import review2_ports
import review3_ports
import review4_ports
import wrong_ports

P = "ports/restate/"
M = "protocol/Restate/"
FALSE = "        proof { assert(false); }\n"
E = P + "endpoint.rs"
A = P + "async_results_state.rs"

PENDING = "        // [fix F1]\n        if self.has_cancel_pending() {\n            return Ok(None);\n        }\n"
END_ERROR = "let e = if self.commands.is_empty() { unexpected_state() } else { command_type_mismatch() };"
START = "        if !matches!(&self.last_transition, Ok(State::WaitingStart)) { return Err(unexpected_state()); }\n"
TAKE = """                    _ => {
                        let e = self.fail(unexpected_state());
                        proof { assert(self.out() =~= out + error(o, 571)); }
                        return Err(e);
                    },
"""
KEEP_FIRST = """            Some(mut e) => {
                // [fix F5] a completion that repeats an id does not replace the one that was looked at
                if queue { e.push_back(result); }
                self.ready.insert(id, e);
            },
"""
VALUED = """                // [fix F6] a key that was cleared has no value
                if v.is_some() {
                    insert_sorted(&mut keys, k.dup());
                }
"""

WAIVED = """            && match (&self.result, &other.result) {
                (Some(NotificationResult::Value(_)), Some(NotificationResult::Value(_))) if ignore_payload_equality => true,
                (x, y) => x.same(y),
            }
"""

CASES = [
    # ---- what crosses is what the log records (guide section 11) ----
    ("the output is handed out with no record", [
        (E, "        self.journal.flush();\n", "")], None),
    ("a message is handed in with no record", [
        (E, "                self.journal.hear(Ghost(m));\n", "")], None),
    ("another message is recorded than the one handed in", [
        (E, "                self.journal.hear(Ghost(m));\n", "                self.journal.hear(Ghost(InMsg::Other));\n")], None),
    ("the log says the output left, and nothing crossed", [
        (P + "vm_log.rs", "            self.output.borrow_mut().cross(ps);\n", "")], None),
    ("the log says a message came, and nothing crossed", [
        (P + "vm_log.rs", "            self.input.borrow_mut().cross(gained(old(self).me(), x));\n", "")], None),
    ("one message fewer is recorded than is handed out", [
        (P + "vm_log.rs", "            let ps = leaving(*self);\n", "            let ps = leaving(*self).drop_last();\n")], None),
    ("an action is recorded that the state does not allow", [
        (P + "vm_log.rs", "        requires old(self).inv(), x matches Some(x) ==> may(old(self).opts(), old(self).sdk(), x) && !(x is Hear),",
         "        requires old(self).inv(), x matches Some(x) ==> !(x is Hear),")], None),
    ("an action is recorded with a message it did not send", [
        (P + "vm_log.rs", "    let out = up_packets(me, s.cur, emitted(o, s, x));\n    let label",
         "    let out = up_packets(me, s.cur, emitted(o, s, x).push(OutMsg::End));\n    let label")], None),
    ("an action is left open in the log", [
        (P + "endpoint.rs", "        self.journal.act(Ghost(match e { Some(e) => Some(Act::Do(e)), None => None }));\n", "")], None),
    # ---- F1 to F7: regressions and alternative fixes ----
    ("F1: a result is delivered while a cancellation is owed, as at the pin", [
        (P + "runs.rs", PENDING, "")], None),
    ("F1: a result is announced while a cancellation is owed, as at the pin", [
        (P + "runs.rs", "        !self.has_cancel_pending() && self._is_completed(handle)\n", "        self._is_completed(handle)\n")], None),
    ("F1, fixed in another way: a call that would not announce a result does not deliver one", [
        (P + "runs.rs", PENDING, "        if !self.is_completed(handle) {\n            return Ok(None);\n        }\n")], "ok"),
    ("F2: a program that ends too early is a protocol violation, as at the pin", [
        (P + "runs.rs", END_ERROR, "let e = unexpected_state();")], None),
    ("F2, fixed in another way: the other mismatch error", [
        (P + "runs.rs", END_ERROR, "let e = if !self.commands.is_empty() { command_mismatch() } else { unexpected_state() };")], "ok"),
    ("F3: another result is noted as an empty id", [(P + "runs.rs", TAKE, "                    _ => Octets::empty(),\n")], None),
    ("F3, fixed in another way", [(P + "runs.rs", TAKE, TAKE.replace("self.fail(unexpected_state())", "self.fail(bad_propose_run_completion_ack())"))], "ok"),
    ("F3: the attempt fails and the program is not told", [(P + "runs.rs", TAKE, TAKE.replace("return Err(e);", "return Ok(None);"))], None),
    ("F3: the await skips the child", [
        (P + "progress.rs", "                            return (Some(Err(e)), Ghost(n));", "                            return (Some(Ok(AwaitResponse::AnyCompleted)), Ghost(n));")], None),
    ("F4: a second start is taken, as at the pin", [(P + "input.rs", START, "")], None),
    ("F4: a second start is taken while the journal is read", [
        (P + "input.rs", START, "        if matches!(&self.last_transition, Ok(State::Replaying) | Ok(State::Processing)) { return Err(unexpected_state()); }\n")], None),
    ("F4, fixed in another way", [
        (P + "input.rs", START, "        match &self.last_transition { Ok(State::WaitingStart) => {}, _ => return Err(unexpected_state()) }\n")], "ok"),
    ("F5: a completion that repeats an id replaces the first, as at the pin", [
        (A, KEEP_FIRST, """            Some(mut e) => {
                if queue { e.push_back(result); self.ready.insert(id, e); } else { self.ready.insert(id, Queue::from(result)); }
            },
""")], None),
    ("F5, fixed in another way: the repeated completion is refused first", [
        (A, KEEP_FIRST, """            Some(mut e) => {
                if !queue {
                    self.ready.insert(id, e);
                    proof { assert(self.ready.m() =~= pushed(old(self).ready.m(), id.m(), result.m())); }
                    return;
                }
                e.push_back(result);
                self.ready.insert(id, e);
            },
""")], "ok"),
    ("F6: cleared keys are listed, as at the pin", [
        (P + "context.rs", VALUED, "                insert_sorted(&mut keys, k.dup());\n")], None),
    ("F6, fixed in another way: a key is listed if it reads as a value", [
        (P + "context.rs", VALUED, "                if matches!(self.get(k), EagerGetState::Value(_)) {\n                    insert_sorted(&mut keys, k.dup());\n                }\n")], "ok"),
    ("F7: the value of a signal is compared though its check is waived, as at the pin", [
        (P + "messages.rs", WAIVED, "            && self.result.same(&other.result)\n")], None),
    ("F7, fixed in another way: the arms of upstream's pull request 136", [
        (P + "messages.rs", """        self.target_invocation_id.same(&other.target_invocation_id) && self.entry_name.same(&other.entry_name) && self.signal_id.same(&other.signal_id)
""" + WAIVED, """        if ignore_payload_equality {
            self.target_invocation_id.same(&other.target_invocation_id) && self.entry_name.same(&other.entry_name) && self.signal_id.same(&other.signal_id)
                && match (&self.result, &other.result) {
                    (Some(NotificationResult::Value(_)), Some(NotificationResult::Value(_))) => true,
                    (x, y) => x.same(y),
                }
        } else {
            self.target_invocation_id.same(&other.target_invocation_id) && self.entry_name.same(&other.entry_name) && self.signal_id.same(&other.signal_id)
                && self.result.same(&other.result)
        }
""")], "ok"),
    # ---- the views, the contracts and the claim cannot be changed unseen ----
    ("a completion id is viewed as a signal's", [
        (P + "messages.rs", "            NotificationId::CompletionId(i) => NoteId::Completion(i as nat),", "            NotificationId::CompletionId(i) => NoteId::Signal(i as nat),")], "in published"),
    ("a void result is viewed as an empty value", [
        (P + "messages.rs", "            NotificationResult::Void => Value::Void,", "            NotificationResult::Void => Value::Bytes(seq![]),")], "in published"),
    ("a call is viewed without its scope", [
        (P + "messages.rs", "        Cmd { ty: CmdTy::OneWayCall, name: self.name.m(), args: seq![Arg::Text(self.service_name.m()), Arg::Text(self.handler_name.m()), Arg::Pairs(self.headers.m()), Arg::Text(self.key.m()), Arg::Opt(self.idempotency_key.m()), Arg::Opt(self.scope.m()),",
         "        Cmd { ty: CmdTy::OneWayCall, name: self.name.m(), args: seq![Arg::Text(self.service_name.m()), Arg::Text(self.handler_name.m()), Arg::Pairs(self.headers.m()), Arg::Text(self.key.m()), Arg::Opt(self.idempotency_key.m()), Arg::Opt(None),")], "in published"),
    ("the state is viewed without the results that wait", [
        (P + "vm.rs", "            queue: self.async_results.to_process.m(),   // [code]", "            queue: seq![],   // [code]")], "in published"),
    ("a closed attempt is viewed as live", [
        (P + "vm.rs", "            Ok(State::Closed) => Phase::Over,", "            Ok(State::Closed) => Phase::Live,")], "in published"),
    ("the program is told nothing of what its call returned", [
        (E, "    &&& r matches Ok(v) ==> v.m() == offer(o, c, h)\n", "")], "in published"),
    ("a call may refuse with a journal mismatch", [
        (P + "vm.rs", "refusal(c, why) == Some(code) && behavior is Retry", "(refusal(c, why) == Some(code) || code == 570) && behavior is Retry")], "in published"),
    ("a failed call may return any error", [
        (P + "vm.rs", "            Err(e) => y.phase() is Over && y.ending() == Some(e.m())\n", "            Err(e) => y.phase() is Over && y.ending() is Some\n")], "in published"),
    ("a call may be refused for no reason", [
        (P + "vm.rs", "refusal(c, why) == Some(code) && behavior is Retry", "(refusal(c, why) == Some(code) || refusal(c, why) is None && code != 570) && behavior is Retry")], "in published"),
    ("the calls that may be refused are more than the code refuses", [
        (P + "vm.rs", "CmdTy::OneWayCall => ver < 7 && (args[5] != none || args[6] != none) ||", "CmdTy::OneWayCall => ver < 7 ||")], "in published"),
    ("the output's contract promises less: nothing of what was handed out", [
        (E, "            sent_gains(old(self).journal.sent@@, self.journal.sent@@, leaving(old(self).journal)), recvd_same(old(self).journal.received@@, self.journal.received@@),\n    {",
         "            recvd_same(old(self).journal.received@@, self.journal.received@@),\n    {")], "in contracts"),
    ("the await's contract promises less: nothing of how it returned", [
        (E, "exists|e: Option<Event>| #[trigger] self.did(*old(self), e) && awaited_it(old(self).core(), fut(unresolved_future), r, e),",
         "exists|e: Option<Event>| #[trigger] self.did(*old(self), e),")], "in contracts"),
    ("a call's contract promises less: nothing of its handles", [
        (E, """            r matches Ok(a) ==> handles_of(a) == Seq::new(result_count(ask_of(call).0), |i: int| old(self).core().next_handle + i as nat)
                && a is Run == call is Run && (a matches Answer::Run(h) ==> h.replayed == has_note(old(self).core(), NoteId::Completion(old(self).core().next_cid))),
    {
        self.check_room()?;""", "    {\n        self.check_room()?;")], "in contracts"),
    ("a call asks for more: an attempt that is not over", [
        (E, "    pub fn sys_end(&mut self) -> (r: Result<(), Error>)\n        requires old(self).inv(),",
         "    pub fn sys_end(&mut self) -> (r: Result<(), Error>)\n        requires old(self).inv(), !(old(self).core().phase is Over),")], "in contracts"),
    ("an attempt is started only after the last one ended", [
        (E, "            old(self).inv(), no > old(self).journal.sdk().cur.no,\n", "            old(self).inv(), no > old(self).journal.sdk().cur.no, old(self).core().phase is Over,\n")], "in contracts"),
    ("the retry policy must never pause", [
        (P + "runs.rs", "    fn should_pause_on_max_attempts(&self) -> (r: bool)\n        ensures r == self.pauses();", "    fn should_pause_on_max_attempts(&self) -> (r: bool)\n        ensures r == self.pauses(), !r;")], "in contracts"),
    ("the claim asks for more: no endpoint restarts", [
        (P + "exec_bridge.rs", "        xs.len() == cfg.n, runtime_ok(cfg, rt),\n        forall|i: int| 1 <= i <= xs.len() ==> calls_ok(cfg, i, #[trigger] xs[i - 1]),\n        gx::net_ok::<RestateP, RestateWire>(RestateWire, cfg, runs(rt, xs)),\n    ensures\n        reached(cfg, b)",
         "        xs.len() == cfg.n, runtime_ok(cfg, rt), forall|i: int| 1 <= i <= xs.len() ==> last(#[trigger] xs[i - 1]).journal.sdk().past.len() == 0,\n        forall|i: int| 1 <= i <= xs.len() ==> calls_ok(cfg, i, #[trigger] xs[i - 1]),\n        gx::net_ok::<RestateP, RestateWire>(RestateWire, cfg, runs(rt, xs)),\n    ensures\n        reached(cfg, b)")], "in contracts"),
    ("the claim forgets that a diverged replay writes nothing", [
        (M + "outcome.rs", "    &&& forall|i: int, k: int| #[trigger] has(s, i, k) && on_stream(s.rt, i, att(s, i, k)) ==> silent(s.rt, att(s, i, k))\n", "")], "in contracts"),
    ("the claim forgets what two attempts have to do with each other", [
        (M + "outcome.rs", "    &&& forall|i: int, k: int, j: int, l: int| #[trigger] has(s, i, k) && #[trigger] has(s, j, l) ==> in_line(o, s, i, k, j, l)\n", "")], "in contracts"),
    ("the claim forgets the journal's order", [
        (M + "outcome.rs", "    &&& forall|i: int, k: int, id: NoteId| #![trigger has(s, i, k), delivered(s.rt, att(s, i, k), id)] has(s, i, k) ==> delivered(s.rt, att(s, i, k), id)\n", "")], "in contracts"),
    # ---- the model can fail ----
    ("the model lets a result be taken twice", [
        (M + "core.rs", "        ready: if c.ready[id].len() == 1 { c.ready.remove(id) } else { c.ready.insert(id, c.ready[id].drop_first()) },\n        handles: if h == cancel_handle() { c.handles } else { c.handles.remove(h) }, ..c",
         "        ready: c.ready, handles: c.handles, ..c")], "in protocol::Restate::step"),
    ("the model's await looks at what has arrived all at once", [
        (M + "core.rs", "    } else if !(eval(c, f) is Pending) { Turn::Ready }\n    else { more }", "    } else if c.queue.len() > 0 { Turn::Look }\n    else if !(eval(c, f) is Pending) { Turn::Ready }\n    else { more }")], "in protocol::Restate::point"),
    ("the model lets a replay with another command go on", [
        (M + "core.rs", "                if !agrees(wanted(c, ask, held), held, lax || o.lax) { Some(mismatch()) }\n                else if", "                if")], "in protocol::Restate::step"),
    ("the model's runtime forgets the order of the journal", [
        (M + "runtime.rs", "        RtAct::Feed => told_as(r.journal[s.upto as int], s.upto < s.base, r.streams.len()),", "        RtAct::Feed => told_as(r.journal.last(), s.upto < s.base, r.streams.len()),")], "whole"),
    # ---- the top theorems use what they rest on ----
    ("the endpoint's log is not shown to be a behavior", [
        (P + "exec_bridge.rs", "    theorem_log_refines::<RestateP>(l, (i, o));\n", "")], None),
    ("the nodes' runs are not shown to compose", [
        (P + "exec_bridge.rs", "        let s = theorem_crash_run::<RestateP, RestateWire>(RestateWire, cfg, ns);\n", "        let s: Seq<int> = arbitrary();\n")], None),
    ("the model's theorem is not used", [
        (P + "exec_bridge.rs", "b.last())) by { theorem_model(cfg, b, n); }\n", "b.last()));\n")], None),
    ("the end of the behavior is not tied to the model", [
        (P + "exec_bridge.rs", "xs.len()) by { lemma_ds_at_props::<RestateP>(cfg, logs, sched, n); }\n", "xs.len());\n")], None),
] + wrong_ports.CASES + review1_ports.CASES + review2_ports.CASES + review3_ports.CASES + review4_ports.CASES + check1_ports.CASES + check2_ports.CASES + check4_ports.CASES


NOTE = "        self.note(Ghost(x), Ghost("
RETURN = "\n        r\n    }\n"


def after(name, note):
    """`assert(false)` behind the record of the call `name`: the text of its record occurs once."""
    return (f"assert(false) at the end of {name}", [(E, note + RETURN, note + "\n" + FALSE + RETURN[1:])], None)


W = "choose|e: Option<Event>| #[trigger] told(x.vm.opts(), x.core(), x.vm.out(), self.vm, e) && "
CASES += [
    ("assert(false) at the end of theorem_exec_attempt", [(P + "exec_bridge.rs", "        lemma_good(cfg.o, attempt(e.journal.sdk(), k));\n    }\n", "        lemma_good(cfg.o, attempt(e.journal.sdk(), k));\n    }\n    assert(false);\n")], None),
    ("assert(false) at the end of theorem_exec_restate", [(P + "exec_bridge.rs", "b.last())) by { theorem_model(cfg, b, n); }\n", "b.last())) by { theorem_model(cfg, b, n); }\n    assert(false);\n")], None),
    ("assert(false) at the end of new", [(E, "        proof { assert(journal.waiting() =~= seq![]); }\n", "        proof { assert(journal.waiting() =~= seq![]); assert(false); }\n")], None),
    ("assert(false) at the end of start", [(E, "            lemma_later(x, *self, Act::Start { no });\n", "            lemma_later(x, *self, Act::Start { no });\n            assert(false);\n")], None),
    ("assert(false) at the end of notify_input", [(E, "        progress_made\n", "        proof { assert(false); }\n        progress_made\n")], None),
    ("assert(false) at the end of notify_input_closed", [(E, NOTE + "Some(Event::CloseInput)));\n", NOTE + "Some(Event::CloseInput)));\n" + FALSE)], None),
    ("assert(false) at the end of notify_error", [(E, NOTE + W + "reported(x.vm.opts(), x.core(), error, e)));\n", NOTE + W + "reported(x.vm.opts(), x.core(), error, e)));\n" + FALSE)], None),
    ("assert(false) at the end of take_output", [(E, "        buffer\n", FALSE + "        buffer\n")], None),
    ("assert(false) at the end of is_ready_to_execute", [(E, "        self.vm.is_ready_to_execute()\n", FALSE + "        self.vm.is_ready_to_execute()\n")], None),
    ("assert(false) at the end of state", [(E, "        self.vm.state()\n", FALSE + "        self.vm.state()\n")], None),
    after("sys_input", NOTE + W + "ask_done(x.vm.opts(), x.core(), Ask::Input, false, r is Ok, e)));"),
    after("call", NOTE + W + "asked_it(x.vm, ask, lax, r is Ok, e)));"),
    after("sys_awakeable", NOTE + W + "listened(x.vm, None, r is Ok, e)));"),
    after("create_signal_handle", NOTE + W + "listened(x.vm, Some(name), r is Ok, e)));"),
    after("do_await", NOTE + W + "awaited_it(x.core(), f, r, e)));"),
    after("is_completed", NOTE + "if runs_code(x.core()) { Some(Event::Peek(handle as nat)) } else { None }));"),
    after("take_notification", NOTE + W + "took_it(x.vm.opts(), x.core(), handle as nat, r, e)));"),
    after("propose_run_completion", NOTE + W + "proposed_it(x.vm.opts(), x.core(), notification_handle as nat, value, *retry_policy, x.vm.ending() is None, r is Ok, e)));"),
    after("ephemeral_state_get", NOTE + W + "read_it(x.vm, k, r, e)));"),
    after("take_ephemeral_notification", NOTE + W + "read_taken(x.core(), completion_id as nat, r, e)));"),
    after("sys_end", NOTE + W + "stopped(x.core(), x.vm.ending() is None, r is Ok, e)));"),
]
