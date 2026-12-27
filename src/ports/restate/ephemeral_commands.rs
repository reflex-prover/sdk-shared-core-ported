use vstd::prelude::*;
use super::base::*;
use super::messages::NotificationResult;

verus! {

/// Tracks ephemeral commands, that is commands that are neither recorded in the journal, nor replayed,
/// such as the ephemeral state get. Their results are delivered as ephemeral notifications.
pub struct EphemeralCommands {
    pub last_completion_id: u32,
    /// `None` when the command is in-flight (sent to the runtime), `Some` when its notification is ready to be taken.
    pub commands: Table<u32, Option<NotificationResult>>,
}

impl EphemeralCommands {
    // [port, T6]
    pub fn default() -> (r: EphemeralCommands)
        ensures r.last_completion_id == 0, r.commands.m() == Map::<nat, Option<crate::protocol::Restate::types::Value>>::empty(),
    {
        EphemeralCommands { last_completion_id: 0, commands: Table::new() }
    }

    pub fn next_completion_id(&mut self) -> (r: u32)
        requires old(self).last_completion_id < u32::MAX,
        ensures r == old(self).last_completion_id + 1, self.last_completion_id == r, self.commands == old(self).commands,
    {
        self.last_completion_id += 1;
        self.last_completion_id
    }

    pub fn register_in_flight(&mut self, completion_id: u32)
        ensures self.commands.m() == old(self).commands.m().insert(completion_id as nat, None), self.last_completion_id == old(self).last_completion_id,
    {
        self.commands.insert(completion_id, None);
    }

    // [port, T6]
    pub fn register_ready(&mut self, completion_id: u32, value: NotificationResult)
        ensures self.commands.m() == old(self).commands.m().insert(completion_id as nat, Some(value.m())), self.last_completion_id == old(self).last_completion_id,
    {
        self.commands.insert(completion_id, Some(value));
    }

    // [port, T4, T8]
    pub fn complete(&mut self, completion_id: u32, value: NotificationResult)
        ensures
            self.last_completion_id == old(self).last_completion_id,
            self.commands.m() == (if old(self).commands.m().dom().contains(completion_id as nat) { old(self).commands.m().insert(completion_id as nat, Some(value.m())) }
                else { old(self).commands.m() }),
    {
        if self.commands.contains_key(&completion_id) {
            self.commands.insert(completion_id, Some(value));
        }
    }

    // [port, T3]
    pub fn any_ready(&self) -> (r: Option<u32>)
        ensures
            r matches Some(i) ==> self.commands.m().dom().contains(i as nat) && self.commands.m()[i as nat] is Some,
            r is None ==> forall|i: nat| #[trigger] self.commands.m().dom().contains(i) ==> self.commands.m()[i] is None,
    {
        let n = self.commands.count();
        let mut i = 0;
        while i < n
            invariant
                n == self.commands.size(), i <= n,
                forall|k: nat| #[trigger] self.commands.m().dom().contains(k) ==> 0 <= self.commands.place(k) < n,
                forall|k: nat| #[trigger] self.commands.m().dom().contains(k) && self.commands.place(k) < i ==> self.commands.m()[k] is None,
            decreases n - i,
        {
            let (id, v) = self.commands.entry(i);
            if v.is_some() { return Some(*id); }
            i += 1;
        }
        None
    }

    // [port, T4]
    pub fn take_notification(&mut self, completion_id: u32) -> (r: Option<NotificationResult>)
        ensures
            self.last_completion_id == old(self).last_completion_id,
            ({
                let (m, i) = (old(self).commands.m(), completion_id as nat);
                if m.dom().contains(i) && m[i] is Some { r is Some && r.m() == m[i] && self.commands.m() == m.remove(i) } else { r is None && self.commands.m() == m }
            }),
    {
        let ready = match self.commands.get(&completion_id) { Some(v) => v.is_some(), None => false };
        if ready {
            match self.commands.remove(&completion_id) { Some(v) => v, None => None }
        } else {
            None
        }
    }

    // [port, T3]
    pub fn has_in_flight(&self) -> (r: bool)
        ensures r == exists|i: nat| #[trigger] self.commands.m().dom().contains(i) && self.commands.m()[i] is None,
    {
        let n = self.commands.count();
        let mut i = 0;
        while i < n
            invariant
                n == self.commands.size(), i <= n,
                forall|k: nat| #[trigger] self.commands.m().dom().contains(k) ==> 0 <= self.commands.place(k) < n,
                forall|k: nat| #[trigger] self.commands.m().dom().contains(k) && self.commands.place(k) < i ==> self.commands.m()[k] is Some,
            decreases n - i,
        {
            if self.commands.entry(i).1.is_none() { return true; }
            i += 1;
        }
        false
    }
}

} // verus!
