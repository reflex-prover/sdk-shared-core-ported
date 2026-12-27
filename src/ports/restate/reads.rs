//! The input and the state reads (`transitions/journal.rs`).
use vstd::prelude::*;
use super::async_results_state::*;
use super::base::*;
use super::calls::*;
use super::context::*;
use super::errors::*;
use super::journal::*;
use super::messages::*;
use super::resolve::*;
use super::vm::*;
use crate::protocol::Restate::types::{Arg, Bytes, Cmd, CmdTy, NoteId, OutMsg, Opts, Value};
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// A state read has been answered by `used`: the core and the output after it.
proof fn lemma_read(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, ask: Ask, lax: bool, used: Cmd)
    requires
        runs_code(c), ask is Get || ask is GetKeys, answers(o, c, ask, lax, used), y.wf(), y.opts() == o, y.out() == out + issued_out(c, used),
        eager_ty(used.ty) || !eager_ty(used.ty) && !(used.ty is Run),
        y.core() == (Core {
            handles: c.handles.insert(c.next_handle, NoteId::Completion(c.next_cid)), next_handle: c.next_handle + 1, next_cid: c.next_cid + 1,
            ready: if eager_ty(used.ty) { pushed(c.ready, NoteId::Completion(c.next_cid), used.payload->Some_0) } else { c.ready },
            tried: if c.phase is Live { untried() } else { c.tried }, ..popped(c) }),
    ensures asks(o, c, out, y, ask, lax, true),
{
    reveal_with_fuel(with_handles, 2);
    assert(y.core() == issued(o, c, ask, used));
    assert(told(o, c, out, y, Some(Event::Ask { ask, lax, used: Some(used) })));
}

/// The replay does not hold the read.
proof fn lemma_read_fails(o: Opts, c: Core, out: Seq<OutMsg>, y: CoreVM, ask: Ask, lax: bool)
    requires c.phase is Replay, ask is Get || ask is GetKeys, verdict(o, c, ask, lax) is Some, issuable(ask), y.wf(), y.opts() == o, y.core() == over(c), y.out() == out + error(o, verdict(o, c, ask, lax)->Some_0),
    ensures asks(o, c, out, y, ask, lax, false),
{
    assert(told(o, c, out, y, Some(Event::Ask { ask, lax, used: None })));
}

/// Where the attempt stands once the journal's next command has been taken for a read, which has its id and its handle.
pub open spec fn read_begun(c: Core) -> Core {
    Core {
        replay: c.replay.drop_first(), handles: c.handles.insert(c.next_handle, NoteId::Completion(c.next_cid)), next_handle: c.next_handle + 1,
        next_cid: c.next_cid + 1, ..c
    }
}

pub open spec fn reading(x: CoreVM, c: Core, ty: CommandType, body: Option<CommandMessage>, completion_id: u32) -> bool {
    &&& x.wf() && c.phase is Replay && c.replay.len() > 0 && c.replay[0] == (RawMessage { ty, body }).m() && x.core() == read_begun(c)
    &&& completion_id == c.next_cid && c.next_cid < u32::MAX && c.next_handle < u32::MAX
}

impl CoreVM {
    /// Returns the journal's input command. What else upstream returns the host keeps from the `StartMessage`.
    // [port, T1, T2, T6, T7, T8]
    pub fn sys_input(&mut self) -> (r: Result<CommandMessage, Error>)
        requires old(self).wf(),
        ensures made(*old(self), *self, Ask::Input, false, r),
            r matches Ok(m) ==> old(self).core().replay[0].cmd == Some(m.cmd()),
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        match self.expect_running() {
            Ok(()) => {},
            Err(e) => {
                proof { let e = choose|e: Option<Event>| #[trigger] told(o, c, out, *self, e) && refuses(c, e, None); assert(told(o, c, out, *self, e)); }
                return Err(e);
            },
        }
        if self.is_processing() {
            let e = self.hit_error(unexpected_state());
            return Err(e);
        }
        let expected = CommandMessage::Input(InputCommandMessage { headers: List(Vec::new()), value: None, name: Octets::empty() });
        match self.pop_journal_entry(&expected, false) {
            Ok(msg) => {
                proof {
                    let used = msg.cmd();
                    assert(answers(o, c, Ask::Input, false, used));
                    assert(self.core() == issued(o, c, Ask::Input, used));
                    assert(self.out() =~= out + issued_out(c, used));
                    assert(told(o, c, out, *self, Some(Event::Ask { ask: Ask::Input, lax: false, used: Some(used) })));
                }
                Ok(msg)
            },
            Err(e) => {
                proof { assert(told(o, c, out, *self, Some(Event::Ask { ask: Ask::Input, lax: false, used: None }))); }
                Err(e)
            },
        }
    }

    // [port, T1, T2, T6, T7]
    pub fn sys_state_get(&mut self, key: Octets, name: Option<Octets>, unstable_serialization: bool) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, Ask::Get { key: key.m(), name: named(name.m()) }, unstable_serialization, r),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let ghost ask = Ask::Get { key: key.m(), name: named(name.m()) };
        let name = unwrap_or_default(name);
        let completion_id = self.context.journal.next_completion_notification_id();
        match self.expect_running() {
            Ok(()) => {},
            Err(e) => { proof { lemma_refused_begun(o, c, out, *old(self), *self, 1, ask, unstable_serialization); } return Err(e); },
        }
        if !self.is_processing() {
            return self.process_get_entry_during_replay(key, name, completion_id, unstable_serialization, Ghost(c));
        }
        self.processing_first_entry = false;

        // Let's look into the eager_state
        let result = match self.eager_state.get(&key) {
            EagerGetState::Unknown => None,
            EagerGetState::Empty => Some(NotificationResult::Void),
            EagerGetState::Value(v) => Some(NotificationResult::Value(v)),
        };

        proof { lemma_pushed_full(c.ready, NoteId::Completion(c.next_cid), known_value(c.eager, key.m())->Some_0); }
        if let Some(result) = result {
            // Eager state case, we're good let's prepare the ready notification and send the get eager state entry
            let new_notification = Notification { id: NotificationId::CompletionId(completion_id), result: result.dup() };
            let new_entry = CommandMessage::GetEagerState(GetEagerStateCommandMessage { name, key, result: Some(result) });
            let handle = self.async_results.create_handle_mapping(new_notification.id.dup());
            let ghost used = new_entry.cmd();

            self.async_results.insert_ready(new_notification);
            self.context.output.send(OutMessage::Command(new_entry));
            proof {
                assert(self.out() =~= out + issued_out(c, used));
                assert(used == read_now(key.m(), name.m(), known_value(c.eager, key.m())));
                lemma_read(o, c, out, *self, ask, unstable_serialization, used);
            }
            Ok(handle)
        } else {
            let new_entry = CommandMessage::GetLazyState(GetLazyStateCommandMessage { name, key, result_completion_id: completion_id });
            let handle = self.async_results.create_handle_mapping(NotificationId::CompletionId(completion_id));
            let ghost used = new_entry.cmd();

            self.context.output.send(OutMessage::Command(new_entry));
            proof {
                assert(self.out() =~= out + issued_out(c, used));
                assert(used == read_later(key.m(), name.m(), c.next_cid));
                lemma_read(o, c, out, *self, ask, unstable_serialization, used);
            }
            Ok(handle)
        }
    }

    /// `process_get_entry_during_replay`, once it is known that a matching type of read comes next: the read of a value the journal holds.
    #[verifier::spinoff_prover]
    // [port, T1, T2, T5, T6, T7, T8]
    fn replay_eager_get(&mut self, body: Option<CommandMessage>, key: Octets, name: Octets, completion_id: u32, unstable_serialization: bool, Ghost(c): Ghost<Core>) -> (r: Result<(), Error>)
        requires reading(*old(self), c, CommandType::GetEagerState, body, completion_id),
        ensures tells_end(*old(self), *self, r, None), r is Ok ==> !(self.phase() is Over), asks(old(self).opts(), c, old(self).out(), *self, Ask::Get { key: key.m(), name: name.m() }, unstable_serialization, r is Ok),
    {
        let ghost (o, out, lax, ask) = (self.opts(), self.out(), unstable_serialization, Ask::Get { key: key.m(), name: name.m() });
        let ignore_payload_equality = self.context.non_deterministic_checks_ignore_payload_equality || unstable_serialization;
        let get_eager_state_command = match body {
            Some(CommandMessage::GetEagerState(m)) => m,
            _ => { let e = self.fail(decoding_error()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },
        };
        let ghost held = get_eager_state_command.cmd();
        let expected = GetEagerStateCommandMessage { name, key, result: get_eager_state_command.result.dup() };
        proof { assert(expected.cmd() == wanted(c, ask, held)); }
        if !get_eager_state_command.header_eq(&expected, ignore_payload_equality) {
            let e = self.fail(command_mismatch());
            proof { lemma_read_fails(o, c, out, *self, ask, lax); }
            return Err(e);
        }

        let notification_result = match get_eager_state_command.result {
            Some(result) => result,
            None => { let e = self.fail(empty_get_eager_state()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },
        };

        proof { lemma_pushed_full(c.ready, NoteId::Completion(c.next_cid), notification_result.m()); }
        self.async_results.insert_ready(Notification { id: NotificationId::CompletionId(completion_id), result: notification_result });
        self.try_transition_to_processing();
        proof { assert(self.out() =~= out + issued_out(c, held)); lemma_read(o, c, out, *self, ask, lax, held); }
        Ok(())
    }

    /// The same for a read whose result comes later.
    #[verifier::spinoff_prover]
    // [port, T1, T2, T5, T6, T7, T8]
    fn replay_lazy_get(&mut self, body: Option<CommandMessage>, key: Octets, name: Octets, completion_id: u32, unstable_serialization: bool, Ghost(c): Ghost<Core>) -> (r: Result<(), Error>)
        requires reading(*old(self), c, CommandType::GetLazyState, body, completion_id),
        ensures tells_end(*old(self), *self, r, None), r is Ok ==> !(self.phase() is Over), asks(old(self).opts(), c, old(self).out(), *self, Ask::Get { key: key.m(), name: name.m() }, unstable_serialization, r is Ok),
    {
        let ghost (o, out, lax, ask) = (self.opts(), self.out(), unstable_serialization, Ask::Get { key: key.m(), name: name.m() });
        let ignore_payload_equality = self.context.non_deterministic_checks_ignore_payload_equality || unstable_serialization;
        let get_lazy_state_command = match body {
            Some(CommandMessage::GetLazyState(m)) => m,
            _ => { let e = self.fail(decoding_error()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },
        };
        let ghost held = get_lazy_state_command.cmd();
        let expected = GetLazyStateCommandMessage { name, key, result_completion_id: completion_id };
        proof { assert(expected.cmd() == wanted(c, ask, held)); }
        if !get_lazy_state_command.header_eq(&expected, ignore_payload_equality) {
            let e = self.fail(command_mismatch());
            proof { lemma_read_fails(o, c, out, *self, ask, lax); }
            return Err(e);
        }
        self.try_transition_to_processing();
        proof { assert(self.out() =~= out + issued_out(c, held)); lemma_read(o, c, out, *self, ask, lax, held); }
        Ok(())
    }

    #[verifier::spinoff_prover]
    // [port, T1, T2, T5, T6, T7, T8]
    fn process_get_entry_during_replay(&mut self, key: Octets, name: Octets, completion_id: u32, unstable_serialization: bool, Ghost(c): Ghost<Core>) -> (r: Result<u32, Error>)
        requires
            old(self).wf(), c.phase is Replay, old(self).core() == ahead(c, 1, c.eager), completion_id == c.next_cid, c.next_cid < u32::MAX, c.next_handle < u32::MAX,
        ensures tells_end(*old(self), *self, r, None),
            asks(old(self).opts(), c, old(self).out(), *self, Ask::Get { key: key.m(), name: name.m() }, unstable_serialization, r is Ok),
            r matches Ok(h) ==> h == c.next_handle,
    {
        hide(asks);
        let ghost (o, out, lax, ask) = (self.opts(), self.out(), unstable_serialization, Ask::Get { key: key.m(), name: name.m() });
        let handle = self.async_results.create_handle_mapping(NotificationId::CompletionId(completion_id));
        let actual = match self.commands.pop_front() {
            Some(actual) => actual,
            None => { let e = self.fail(unavailable_entry()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },
        };
        proof { assert(actual.m() == c.replay[0]); assert(self.core() == read_begun(c)); }

        match actual.ty {
            CommandType::GetEagerState => self.replay_eager_get(actual.body, key, name, completion_id, unstable_serialization, Ghost(c))?,
            CommandType::GetLazyState => self.replay_lazy_get(actual.body, key, name, completion_id, unstable_serialization, Ghost(c))?,
            _ => {
                let e = self.fail(command_type_mismatch());
                proof { lemma_read_fails(o, c, out, *self, ask, lax); }
                return Err(e);
            },
        }

        Ok(handle)
    }

    // [port, T1, T2, T6, T7]
    pub fn sys_state_get_keys(&mut self, name: Option<Octets>) -> (r: Result<u32, Error>)
        requires old(self).wf(), old(self).room(),
        ensures made(*old(self), *self, Ask::GetKeys { name: named(name.m()) }, false, r),
            r matches Ok(h) ==> h == old(self).core().next_handle,
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        let ghost ask = Ask::GetKeys { name: named(name.m()) };
        let name = unwrap_or_default(name);
        let completion_id = self.context.journal.next_completion_notification_id();
        match self.expect_running() {
            Ok(()) => {},
            Err(e) => { proof { lemma_refused_begun(o, c, out, *old(self), *self, 1, ask, false); } return Err(e); },
        }
        if !self.is_processing() {
            return self.process_get_entry_keys_during_replay(name, completion_id, Ghost(c));
        }
        self.processing_first_entry = false;

        // Let's look into the eager_state
        let result = match self.eager_state.get_keys() {
            EagerGetStateKeys::Unknown => None,
            EagerGetStateKeys::Keys(keys) => Some(keys),
        };

        if let Some(keys) = result {
            // Eager state case, we're good let's prepare the ready notification and send the get eager state entry
            let new_notification = Notification { id: NotificationId::CompletionId(completion_id), result: NotificationResult::StateKeys(keys.dup()) };
            let new_entry = CommandMessage::GetEagerStateKeys(GetEagerStateKeysCommandMessage { value: Some(keys), name });
            let handle = self.async_results.create_handle_mapping(new_notification.id.dup());
            let ghost used = new_entry.cmd();

            proof { lemma_pushed_full(c.ready, NoteId::Completion(c.next_cid), new_notification.result.m()); }
            self.async_results.insert_ready(new_notification);
            self.context.output.send(OutMessage::Command(new_entry));
            proof {
                assert(self.out() =~= out + issued_out(c, used));
                assert(used == keys_now(name.m(), used.payload));
                lemma_read(o, c, out, *self, ask, false, used);
            }
            Ok(handle)
        } else {
            let new_entry = CommandMessage::GetLazyStateKeys(GetLazyStateKeysCommandMessage { result_completion_id: completion_id, name });
            let handle = self.async_results.create_handle_mapping(NotificationId::CompletionId(completion_id));
            let ghost used = new_entry.cmd();

            self.context.output.send(OutMessage::Command(new_entry));
            proof {
                assert(self.out() =~= out + issued_out(c, used));
                assert(used == keys_later(name.m(), c.next_cid));
                lemma_read(o, c, out, *self, ask, false, used);
            }
            Ok(handle)
        }
    }

    /// `process_get_entry_keys_during_replay`, once it is known that a matching type of read comes next: the keys are in the journal.
    #[verifier::spinoff_prover]
    // [port, T1, T2, T5, T6, T7, T8]
    fn replay_eager_get_keys(&mut self, body: Option<CommandMessage>, name: Octets, completion_id: u32, Ghost(c): Ghost<Core>) -> (r: Result<(), Error>)
        requires reading(*old(self), c, CommandType::GetEagerStateKeys, body, completion_id),
        ensures tells_end(*old(self), *self, r, None), r is Ok ==> !(self.phase() is Over), asks(old(self).opts(), c, old(self).out(), *self, Ask::GetKeys { name: name.m() }, false, r is Ok),
    {
        let ghost (o, out, lax, ask) = (self.opts(), self.out(), false, Ask::GetKeys { name: name.m() });
        // State keys don't contain payload bytes, so we only use the global flag
        let ignore_payload_equality = self.context.non_deterministic_checks_ignore_payload_equality;
        let get_eager_state_command = match body {
            Some(CommandMessage::GetEagerStateKeys(m)) => m,
            _ => { let e = self.fail(decoding_error()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },
        };
        let ghost held = get_eager_state_command.cmd();
        let expected = GetEagerStateKeysCommandMessage { value: get_eager_state_command.value.dup(), name };
        proof { assert(expected.cmd() == wanted(c, ask, held)); }
        if !get_eager_state_command.header_eq(&expected, ignore_payload_equality) {
            let e = self.fail(command_mismatch());
            proof { lemma_read_fails(o, c, out, *self, ask, lax); }
            return Err(e);
        }

        let notification_result = match get_eager_state_command.value {
            Some(value) => NotificationResult::StateKeys(value),
            None => { let e = self.fail(empty_get_eager_state_keys()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },
        };

        proof { lemma_pushed_full(c.ready, NoteId::Completion(c.next_cid), notification_result.m()); }
        self.async_results.insert_ready(Notification { id: NotificationId::CompletionId(completion_id), result: notification_result });
        self.try_transition_to_processing();
        proof { assert(self.out() =~= out + issued_out(c, held)); lemma_read(o, c, out, *self, ask, lax, held); }
        Ok(())
    }

    /// The same for a read whose result comes later.
    #[verifier::spinoff_prover]
    // [port, T1, T2, T5, T6, T7, T8]
    fn replay_lazy_get_keys(&mut self, body: Option<CommandMessage>, name: Octets, completion_id: u32, Ghost(c): Ghost<Core>) -> (r: Result<(), Error>)
        requires reading(*old(self), c, CommandType::GetLazyStateKeys, body, completion_id),
        ensures tells_end(*old(self), *self, r, None), r is Ok ==> !(self.phase() is Over), asks(old(self).opts(), c, old(self).out(), *self, Ask::GetKeys { name: name.m() }, false, r is Ok),
    {
        let ghost (o, out, lax, ask) = (self.opts(), self.out(), false, Ask::GetKeys { name: name.m() });
        let ignore_payload_equality = self.context.non_deterministic_checks_ignore_payload_equality;
        let get_lazy_state_command = match body {
            Some(CommandMessage::GetLazyStateKeys(m)) => m,
            _ => { let e = self.fail(decoding_error()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },
        };
        let ghost held = get_lazy_state_command.cmd();
        let expected = GetLazyStateKeysCommandMessage { result_completion_id: completion_id, name };
        proof { assert(expected.cmd() == wanted(c, ask, held)); }
        if !get_lazy_state_command.header_eq(&expected, ignore_payload_equality) {
            let e = self.fail(command_mismatch());
            proof { lemma_read_fails(o, c, out, *self, ask, lax); }
            return Err(e);
        }
        self.try_transition_to_processing();
        proof { assert(self.out() =~= out + issued_out(c, held)); lemma_read(o, c, out, *self, ask, lax, held); }
        Ok(())
    }

    #[verifier::spinoff_prover]
    // [port, T1, T2, T5, T6, T7, T8]
    fn process_get_entry_keys_during_replay(&mut self, name: Octets, completion_id: u32, Ghost(c): Ghost<Core>) -> (r: Result<u32, Error>)
        requires
            old(self).wf(), c.phase is Replay, old(self).core() == ahead(c, 1, c.eager), completion_id == c.next_cid, c.next_cid < u32::MAX, c.next_handle < u32::MAX,
        ensures tells_end(*old(self), *self, r, None),
            asks(old(self).opts(), c, old(self).out(), *self, Ask::GetKeys { name: name.m() }, false, r is Ok),
            r matches Ok(h) ==> h == c.next_handle,
    {
        hide(asks);
        let ghost (o, out, lax, ask) = (self.opts(), self.out(), false, Ask::GetKeys { name: name.m() });
        let handle = self.async_results.create_handle_mapping(NotificationId::CompletionId(completion_id));
        let actual = match self.commands.pop_front() {
            Some(actual) => actual,
            None => { let e = self.fail(unavailable_entry()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },
        };
        proof { assert(actual.m() == c.replay[0]); assert(self.core() == read_begun(c)); }

        match actual.ty {
            CommandType::GetEagerStateKeys => self.replay_eager_get_keys(actual.body, name, completion_id, Ghost(c))?,
            CommandType::GetLazyStateKeys => self.replay_lazy_get_keys(actual.body, name, completion_id, Ghost(c))?,
            _ => {
                let e = self.fail(command_type_mismatch());
                proof { lemma_read_fails(o, c, out, *self, ask, lax); }
                return Err(e);
            },
        }

        Ok(handle)
    }
}

/// `lemma_refused_ahead` for a call that had only taken its ids: `b` is the state before, `y` the one after.
proof fn lemma_refused_begun(o: Opts, c: Core, out: Seq<OutMsg>, b: CoreVM, y: CoreVM, n: nat, ask: Ask, lax: bool)
    requires
        b.core() == c, y.phase() is Over, bar(o, c, ask) is None, exists|d: Core| begun(c, d, n, ask) && #[trigger] refused_call(o, d, out, y, None),
    ensures asks(o, c, out, y, ask, lax, false),
{
    let d = choose|d: Core| begun(c, d, n, ask) && #[trigger] refused_call(o, d, out, y, None);
    let e = choose|e: Option<Event>| #[trigger] told(o, d, out, y, e) && refuses(d, e, None);
    assert(told(o, c, out, y, e));
}

} // verus!
