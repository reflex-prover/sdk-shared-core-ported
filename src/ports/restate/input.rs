//! `vm/transitions/input.rs`, and the part of `ephemeral.rs` that receives.
use vstd::prelude::*;
use super::async_results_state::*;
use super::base::*;
use super::context::*;
use super::errors::*;
use super::messages::*;
use super::vm::*;
use crate::protocol::Restate::types::{Behavior, InMsg, OutMsg};
use crate::protocol::Restate::core::*;
use crate::protocol::Restate::attempt::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// The counters of `x`.
pub open spec fn same_numbers(x: CoreVM, y: CoreVM) -> bool {
    &&& x.async_results.next_notification_handle == y.async_results.next_notification_handle
    &&& x.context.journal == y.context.journal && x.ephemeral_commands.last_completion_id == y.ephemeral_commands.last_completion_id
}

/// Whether the message `m` is out of place in an attempt that is over without an error, and the code that the program is told from then on. What the
/// runtime may have sent before it knew of the end is ignored, whatever it holds; anything else is an error, and nobody writes it out (source: code).
pub open spec fn late(m: InMsg) -> Option<nat> {
    match m { InMsg::Note(_) | InMsg::RunAck(_) | InMsg::Ephemeral(_) => None, InMsg::Broken => Some(500), InMsg::Start { .. } | InMsg::Cmd(_) | InMsg::Other => Some(571) }
}

/// The error with this code, as a check of the machine makes it.
pub open spec fn plainly(code: Option<nat>) -> Option<(nat, Behavior, Option<nat>)> { match code { Some(code) => Some((code, Behavior::Retry, None)), None => None } }

/// A transition on the message `m` took `x` to `y`, or it ends in an error that is still to be reported.
pub open spec fn moved(x: CoreVM, y: CoreVM, m: InMsg, r: Result<(), Error>) -> bool {
    &&& y.wf() && y.opts() == x.opts() && y.out() == x.out() && same_numbers(x, y) && y.ending() == x.ending()
    &&& match r {
            Ok(_) => refused(x.core(), m) is None && y.core() == accept(x.core(), m) && (x.phase() is Over ==> late(m) is None),
            Err(e) => y.phase() == x.phase() && y.context.input_is_closed == x.context.input_is_closed && plain(e, e.code)
                && (if x.phase() is Over { late(m) } else { refused(x.core(), m) }) == Some(e.code as nat),
        }
}

impl CoreVM {
    /// `do_transition(NewMessage(msg))`
    // [port, T1]
    pub fn new_message(&mut self, msg: Message) -> (r: Result<(), Error>)
        requires old(self).wf(),
        ensures told(old(self).opts(), old(self).core(), old(self).out(), *self, Some(Event::Receive(msg.m()))), same_numbers(*old(self), *self),
            r is Err ==> self.phase() is Over, r is Err == self.ending() is Some, r is Ok && self.phase() is Over ==> old(self).phase() is Over, ends_once(*old(self), *self),
            old(self).phase() is Over && old(self).ending() is None ==> self.ending() == plainly(late(msg.m())),
    {
        let ghost (o, c, out) = (self.opts(), self.core(), self.out());
        proof { assert(out + Seq::<OutMsg>::empty() =~= out); }
        match &self.last_transition {
            Err(e) => return Err(e.clone()),
            Ok(_) => {},
        }
        let r = match msg {
            Message::Start(msg) => self.new_start_message(msg),
            Message::Command(msg) => self.new_command_message(msg),
            Message::Notification(msg) => self.new_notification_message(msg),
            Message::ProposeRunCompletionAck(msg) => self.new_propose_run_completion_ack_message(msg),
            Message::GetStateEphemeralNotification(msg) => self.new_get_state_ephemeral_notification_message(msg),
            Message::Unexpected => Err(unexpected_input_message()),
            Message::DecodingError => Err(decoding_error()),
        };
        match r {
            Ok(()) => Ok(()),
            Err(e) => {
                let e = self.fail(e);
                proof { assert(self.out() =~= out + receive_out(o, c, msg.m())); }
                Err(e)
            },
        }
    }

    // [port, T1, T2, T8]
    fn new_start_message(&mut self, msg: StartMessage) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).ending() is None,
        ensures moved(*old(self), *self, Message::Start(msg).m(), r),
    {
        // [fix F4] A second start must not replace the journal and queued results.
        if !matches!(&self.last_transition, Ok(State::WaitingStart)) { return Err(unexpected_state()); }
        self.context.start_info = Some(StartInfo {
            entries_to_replay: msg.known_entries,
            retry_count_since_last_stored_entry: msg.retry_count_since_last_stored_entry,
            duration_since_last_stored_entry: msg.duration_since_last_stored_entry,
        });
        let eager_state = match &msg.state_map {
            Some(state_map) => EagerState::new(msg.partial_state, state_map),
            None => return Err(bad_eager_state_key()),
        };

        if msg.known_entries == 0 {
            return Err(known_entries_is_zero());
        }

        self.last_transition = Ok(State::WaitingReplayEntries);
        self.received_entries = 0;
        self.eager_state = eager_state;
        Ok(())
    }

    // [port, T1, T2]
    fn new_notification_message(&mut self, msg: Option<Notification>) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).ending() is None,
        ensures moved(*old(self), *self, Message::Notification(msg).m(), r),
    {
        match &self.last_transition {
            Ok(State::WaitingReplayEntries) | Ok(State::Replaying) | Ok(State::Processing) => {
                match msg {
                    Some(notification) => self.async_results.enqueue(notification),
                    None => return Err(decoding_error()),
                }
            },
            Ok(State::Closed) => {
                // Can ignore
            },
            _ => return Err(unexpected_state()),
        }

        self.post_receive_entry();
        Ok(())
    }

    // [port, T1, T2]
    fn new_propose_run_completion_ack_message(&mut self, msg: Option<u32>) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).ending() is None,
        ensures moved(*old(self), *self, Message::ProposeRunCompletionAck(msg).m(), r),
    {
        match &self.last_transition {
            Ok(State::Processing) => {
                let completion_id = match msg { Some(completion_id) => completion_id, None => return Err(decoding_error()) };
                self.async_results.enqueue_run_completion_ack(completion_id, Ghost(self.parts()))?;
            },
            Ok(State::Closed) => {
                // Can ignore
            },
            _ => return Err(unexpected_state()),
        }
        Ok(())
    }

    // [port, T1, T2]
    fn new_get_state_ephemeral_notification_message(&mut self, msg: Option<(u32, Option<NotificationResult>)>) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).ending() is None,
        ensures moved(*old(self), *self, Message::GetStateEphemeralNotification(msg).m(), r),
    {
        match &self.last_transition {
            Ok(State::Processing) => {
                let msg = match msg { Some(msg) => msg, None => return Err(decoding_error()) };
                let value = match msg.1 { Some(value) => value, None => return Err(empty_get_state_ephemeral_notification()) };
                self.ephemeral_commands.complete(msg.0, value);
            },
            Ok(State::Closed) => {
                // Can ignore
            },
            _ => return Err(unexpected_state()),
        }
        Ok(())
    }

    // [port, T1, T2]
    fn new_command_message(&mut self, msg: RawMessage) -> (r: Result<(), Error>)
        requires old(self).wf(), old(self).ending() is None,
        ensures moved(*old(self), *self, Message::Command(msg).m(), r),
    {
        match &self.last_transition {
            Ok(State::WaitingReplayEntries) => {
                self.commands.push_back(msg);
            },
            _ => return Err(unexpected_entry_message()),
        }

        self.post_receive_entry();
        Ok(())
    }

    // [port, T1, T2]
    fn post_receive_entry(&mut self)
        requires old(self).wf(),
        ensures
            self.wf(), self.opts() == old(self).opts(), self.out() == old(self).out(), same_numbers(*old(self), *self), self.ending() == old(self).ending(),
            self.core() == counted(old(self).core()),
    {
        if let Ok(State::WaitingReplayEntries) = &self.last_transition {
            let entries_to_replay = match &self.context.start_info { Some(start_info) => start_info.entries_to_replay, None => return };
            self.received_entries += 1;
            if entries_to_replay == self.received_entries {
                self.last_transition = Ok(State::Replaying);
            }
        }
    }

    /// `do_transition(NotifyInputClosed)`, with the flag set before.
    // [port, T1, T7]
    pub fn notify_input_closed(&mut self)
        requires old(self).wf(),
        ensures told(old(self).opts(), old(self).core(), old(self).out(), *self, Some(Event::CloseInput)), same_numbers(*old(self), *self), ends_once(*old(self), *self),
            old(self).phase() is Over ==> self.ending() == old(self).ending(),
    {
        proof { assert(self.out() + Seq::<OutMsg>::empty() =~= self.out()); }
        self.context.input_is_closed = true;
        if matches!(&self.last_transition, Ok(State::WaitingStart) | Ok(State::WaitingReplayEntries)) {
            self.fail(input_closed_while_waiting_entries());
        }
    }
}

} // verus!
