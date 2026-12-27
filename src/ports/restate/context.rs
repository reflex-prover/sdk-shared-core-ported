use vstd::prelude::*;
use super::base::*;
use super::messages::*;
use super::order::*;
use crate::protocol::Restate::types::{Bytes, Hints, OutMsg, Tries, Value};
use crate::protocol::Restate::core::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// [port, T8] Without what only the program reads (ids, key, seed, scope), which the host keeps.
pub struct StartInfo {
    pub entries_to_replay: u32,
    pub retry_count_since_last_stored_entry: u32,
    pub duration_since_last_stored_entry: u64,
}

impl StartInfo {
    pub open spec fn tries(&self) -> Tries { Tries { count: self.retry_count_since_last_stored_entry as nat, time: self.duration_since_last_stored_entry as nat } }
}

/// [port, T8] Without the index, type and name of the last command, which only errors show.
pub struct Journal {
    pub completion_index: u32,
    pub signal_index: u32,
}

impl Journal {
    pub fn next_completion_notification_id(&mut self) -> (r: u32)
        requires old(self).completion_index < u32::MAX,
        ensures r == old(self).completion_index, self.completion_index == r + 1, self.signal_index == old(self).signal_index,
    {
        let next = self.completion_index;
        self.completion_index += 1;
        next
    }

    pub fn next_signal_notification_id(&mut self) -> (r: u32)
        requires old(self).signal_index < u32::MAX,
        ensures r == old(self).signal_index, self.signal_index == r + 1, self.completion_index == old(self).completion_index,
    {
        let next = self.signal_index;
        self.signal_index += 1;
        next
    }

    // [port, T8]
    pub fn default() -> (r: Journal)
        ensures r.completion_index == 1, r.signal_index == 17,
    {
        Journal {
            // Clever trick for protobuf here
            completion_index: 1,
            // 1 to 16 are reserved!
            signal_index: 17,
        }
    }
}

/// [port, T6] The messages, where upstream buffers their octets.
pub struct Output {
    pub buffer: Queue<OutMessage>,
    pub is_closed: bool,
}

impl Output {
    // [port, T6]
    pub fn new() -> (r: Output)
        ensures r.buffer.m() == Seq::<OutMsg>::empty(), !r.is_closed,
    {
        Output { buffer: Queue::new(), is_closed: false }
    }

    // [port, T6]
    pub fn send(&mut self, msg: OutMessage)
        ensures
            self.is_closed == old(self).is_closed,
            self.buffer.m() == (if old(self).is_closed { old(self).buffer.m() } else { old(self).buffer.m().push(msg.m()) }),
    {
        if !self.is_closed {
            self.buffer.push_back(msg)
        }
    }

    pub fn send_eof(&mut self)
        ensures self.is_closed, self.buffer == old(self).buffer,
    {
        self.is_closed = true;
    }
}

pub enum EagerGetState {
    /// Means we don't have sufficient information to establish whether state is there or not, so the VM should interact with the runtime to deal with it.
    Unknown,
    Empty,
    Value(Octets),
}

pub enum EagerGetStateKeys {
    /// Means we don't have sufficient information to establish whether state is there or not, so the VM should interact with the runtime to deal with it.
    Unknown,
    Keys(List<Octets>),
}

pub struct EagerState {
    pub is_partial: bool,
    // None means Void, Value means value
    pub values: Table<Octets, Option<Octets>>,
}

impl Model for EagerState {
    type M = Eager;
    open spec fn m(&self) -> Eager { Eager { partial: self.is_partial, values: self.values.m() } }
}

/// `v` is what `e` knows of a key.
pub open spec fn says(v: EagerGetState, known: Option<Value>) -> bool {
    known == match v { EagerGetState::Unknown => None, EagerGetState::Empty => Some(Value::Void), EagerGetState::Value(b) => Some(Value::Bytes(b.m())) }
}

impl EagerState {
    // [port, T6]
    pub fn default() -> (r: EagerState)
        ensures r.m() == no_eager(),
    {
        EagerState { is_partial: true, values: Table::new() }
    }

    // [port, T3, T6]
    pub fn new(is_partial: bool, values: &List<(Octets, Octets)>) -> (r: EagerState)
        ensures r.m() == (Eager { partial: is_partial, values: state_map(values.m()) }),
    {
        let mut t: Table<Octets, Option<Octets>> = Table::new();
        let mut i = 0;
        while i < values.0.len()
            invariant i <= values.0@.len(), t.m() == state_map(values.m().take(i as int)),
            decreases values.0@.len() - i,
        {
            let e = &values.0[i];
            t.insert(e.0.dup(), Some(e.1.dup()));
            i += 1;
            proof {
                let u = values.m().take(i as int);
                assert(u.drop_last() =~= values.m().take(i - 1));
                assert(u.last() == values.m()[i - 1]);
            }
        }
        proof { assert(values.m().take(i as int) =~= values.m()); }
        EagerState { is_partial, values: t }
    }

    // [port, T6]
    pub fn get(&self, k: &Octets) -> (r: EagerGetState)
        ensures says(r, known_value(self.m(), k.m())),
    {
        match self.values.get(k) {
            Some(opt) => match opt {
                None => EagerGetState::Empty,
                Some(s) => EagerGetState::Value(s.dup()),
            },
            None => if self.is_partial { EagerGetState::Unknown } else { EagerGetState::Empty },
        }
    }

    // [port, T3, T6]
    pub fn get_keys(&self) -> (r: EagerGetStateKeys)
        ensures
            r is Unknown <==> self.is_partial,
            r matches EagerGetStateKeys::Keys(ks) ==> lists_keys(self.m(), ks.m()),
    {
        if self.is_partial {
            EagerGetStateKeys::Unknown
        } else {
            let mut keys: List<Octets> = List(Vec::new());
            let ghost vs = self.values.m();
            let n = self.values.count();
            let mut i = 0;
            while i < n
                invariant
                    n == self.values.size(), i <= n, vs == self.values.m(), sorted(keys.m()),
                    forall|k: Bytes| #[trigger] vs.dom().contains(k) ==> 0 <= self.values.place(k) < n,
                    forall|k: Bytes| #[trigger] keys.m().contains(k) <==> vs.dom().contains(k) && vs[k] is Some && self.values.place(k) < i,
                decreases n - i,
            {
                let (k, v) = self.values.entry(i);
                // [fix F6] a key that was cleared has no value
                if v.is_some() {
                    insert_sorted(&mut keys, k.dup());
                }
                i += 1;
            }
            EagerGetStateKeys::Keys(keys)
        }
    }

    // [port, T6]
    pub fn set(&mut self, k: Octets, v: Octets)
        ensures self.m() == (Eager { values: old(self).m().values.insert(k.m(), Some(v.m())), ..old(self).m() }),
    {
        self.values.insert(k, Some(v));
    }

    // [port, T6]
    pub fn clear(&mut self, k: Octets)
        ensures self.m() == (Eager { values: old(self).m().values.insert(k.m(), None), ..old(self).m() }),
    {
        self.values.insert(k, None);
    }

    pub fn clear_all(&mut self)
        ensures self.m() == (Eager { partial: false, values: Map::empty() }),
    {
        self.values.clear();
        self.is_partial = false;
    }
}

#[derive(Clone, Copy)]
pub enum AwaitingOnPolicy {
    SendAlways,
    DontSendWhenExecutingRun,
    DontSend,
}

impl Model for AwaitingOnPolicy {
    type M = Hints;
    open spec fn m(&self) -> Hints {
        match *self { AwaitingOnPolicy::SendAlways => Hints::Always, AwaitingOnPolicy::DontSendWhenExecutingRun => Hints::WhenIdle, AwaitingOnPolicy::DontSend => Hints::Never }
    }
}

/// Context of the current invocation. Holds some state across all the different FSM transitions.
pub struct Context {
    pub start_info: Option<StartInfo>,
    pub journal: Journal,
    pub negotiated_protocol_version: u32,

    pub input_is_closed: bool,
    pub output: Output,
    pub non_deterministic_checks_ignore_payload_equality: bool,
    pub awaiting_on_policy: AwaitingOnPolicy,
}

/// Times in milliseconds.
pub struct EntryRetryInfo {
    pub retry_count: u32,
    pub retry_loop_duration: u64,
}

impl Context {
    // [port, T4]
    pub fn infer_entry_retry_info(&self) -> (r: EntryRetryInfo)
        ensures
            r.retry_count == (match self.start_info { Some(s) => s.tries().count, None => 0 }),
            r.retry_loop_duration == (match self.start_info { Some(s) => if s.tries().count == 0 { 0 } else { s.tries().time }, None => 0 }),
    {
        match &self.start_info {
            // This is the first entry we try to commit after replay.
            //  ONLY in this case we re-use the StartInfo!
            Some(start_info) => EntryRetryInfo {
                retry_count: start_info.retry_count_since_last_stored_entry,
                // When the retry count is == 0, the duration_since_last_stored_entry might not be zero.
                retry_loop_duration: if start_info.retry_count_since_last_stored_entry == 0 { 0 } else { start_info.duration_since_last_stored_entry },
            },
            None => EntryRetryInfo { retry_count: 0, retry_loop_duration: 0 },
        }
    }
}

} // verus!
