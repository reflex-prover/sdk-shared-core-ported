//! Drive the Verus-compiled port and the pinned upstream crate side by side: the same random programs, against the same
//! random runtime, with replays of the journals they write, some of them by a program that changed.
//!
//! What reaches one of the port's fixes is counted and left out, or checked for the difference that the fix makes
//! (docs/ghost-log/restate/findings.md). The runtime here is a well-behaved one, apart from the messages of `wrong`.
use bytes::Bytes;
use restate_port::ports::restate as port;
use port::base::{List, Octets};
use port::calls as pc;
use port::context::EntryRetryInfo as PortRetryInfo;
use port::endpoint::{Answer, Endpoint, Frame, Syscall};
use port::messages as pm;
use port::progress::AwaitResponse as PortAwait;
use port::runs as pr;
use port::vm as pv;
use restate_sdk_shared_core::service_protocol::{messages as um, Decoder, Encoder, MessageType as T, RawMessage};
use restate_sdk_shared_core::*;
use std::collections::{BTreeMap, VecDeque};
use std::time::Duration;
use vstd::prelude::Ghost;

// ---- octets ----

fn o(s: &str) -> Octets { Octets(s.as_bytes().to_vec()) }
fn ob(b: &[u8]) -> Octets { Octets(b.to_vec()) }
fn oo(s: &Option<String>) -> Option<Octets> { s.as_ref().map(|s| o(s)) }
fn pairs(h: &[um::Header]) -> List<(Octets, Octets)> { List(h.iter().map(|h| (o(&h.key), o(&h.value))).collect()) }

// ---- upstream's messages as the port's ----

fn failure(f: um::Failure) -> pm::Failure {
    pm::Failure { code: f.code, message: o(&f.message), metadata: List(f.metadata.iter().map(|m| (o(&m.key), o(&m.value))).collect()) }
}
fn keys(k: um::StateKeys) -> List<Octets> { List(k.keys.iter().map(|k| ob(k)).collect()) }
macro_rules! res {
    ($e:expr, $m:ident: $($v:ident),*) => { $e.map(|r| match r { $(um::$m::Result::$v(x) => res!(@$v x)),* }) };
    (@Void $x:ident) => {{ let _ = $x; pm::NotificationResult::Void }};
    (@Value $x:ident) => { pm::NotificationResult::Value(ob(&$x.content)) };
    (@Failure $x:ident) => { pm::NotificationResult::Failure(failure($x)) };
}
fn target<X>(t: Option<X>, f: impl Fn(X) -> pm::Target) -> Option<pm::Target> { t.map(f) }
fn idempotent(t: um::IdempotentRequestTarget) -> pm::Target {
    pm::Target::IdempotentRequestTarget { service_name: o(&t.service_name), service_key: oo(&t.service_key), handler_name: o(&t.handler_name),
        idempotency_key: o(&t.idempotency_key), scope: oo(&t.scope) }
}
fn workflow(t: um::WorkflowTarget) -> pm::Target {
    pm::Target::WorkflowTarget { workflow_name: o(&t.workflow_name), workflow_key: o(&t.workflow_key), scope: oo(&t.scope) }
}

fn command(raw: RawMessage) -> Option<(pm::CommandType, pm::CommandMessage)> {
    use pm::{CommandMessage as C, CommandType as K};
    macro_rules! d { ($m:ident) => { raw.decode_to::<um::$m>(0).unwrap() } }
    Some(match raw.ty() {
        T::InputCommand => { let m = d!(InputCommandMessage); (K::Input, C::Input(pm::InputCommandMessage { headers: pairs(&m.headers), value: m.value.map(|v| ob(&v.content)), name: o(&m.name) })) }
        T::OutputCommand => { let m = d!(OutputCommandMessage); (K::Output, C::Output(pm::OutputCommandMessage { name: o(&m.name), result: res!(m.result, output_command_message: Value, Failure) })) }
        T::GetLazyStateCommand => { let m = d!(GetLazyStateCommandMessage); (K::GetLazyState, C::GetLazyState(pm::GetLazyStateCommandMessage { key: ob(&m.key), result_completion_id: m.result_completion_id, name: o(&m.name) })) }
        T::SetStateCommand => { let m = d!(SetStateCommandMessage); (K::SetState, C::SetState(pm::SetStateCommandMessage { key: ob(&m.key), value: m.value.map(|v| ob(&v.content)), name: o(&m.name) })) }
        T::ClearStateCommand => { let m = d!(ClearStateCommandMessage); (K::ClearState, C::ClearState(pm::ClearStateCommandMessage { key: ob(&m.key), name: o(&m.name) })) }
        T::ClearAllStateCommand => { let m = d!(ClearAllStateCommandMessage); (K::ClearAllState, C::ClearAllState(pm::ClearAllStateCommandMessage { name: o(&m.name) })) }
        T::GetLazyStateKeysCommand => { let m = d!(GetLazyStateKeysCommandMessage); (K::GetLazyStateKeys, C::GetLazyStateKeys(pm::GetLazyStateKeysCommandMessage { result_completion_id: m.result_completion_id, name: o(&m.name) })) }
        T::GetEagerStateCommand => { let m = d!(GetEagerStateCommandMessage); (K::GetEagerState, C::GetEagerState(pm::GetEagerStateCommandMessage { key: ob(&m.key), name: o(&m.name), result: res!(m.result, get_eager_state_command_message: Void, Value) })) }
        T::GetEagerStateKeysCommand => { let m = d!(GetEagerStateKeysCommandMessage); (K::GetEagerStateKeys, C::GetEagerStateKeys(pm::GetEagerStateKeysCommandMessage { value: m.value.map(keys), name: o(&m.name) })) }
        T::GetPromiseCommand => { let m = d!(GetPromiseCommandMessage); (K::GetPromise, C::GetPromise(pm::GetPromiseCommandMessage { key: o(&m.key), result_completion_id: m.result_completion_id, name: o(&m.name) })) }
        T::PeekPromiseCommand => { let m = d!(PeekPromiseCommandMessage); (K::PeekPromise, C::PeekPromise(pm::PeekPromiseCommandMessage { key: o(&m.key), result_completion_id: m.result_completion_id, name: o(&m.name) })) }
        T::CompletePromiseCommand => {
            let m = d!(CompletePromiseCommandMessage);
            let completion = m.completion.map(|c| match c {
                um::complete_promise_command_message::Completion::CompletionValue(v) => pm::NotificationResult::Value(ob(&v.content)),
                um::complete_promise_command_message::Completion::CompletionFailure(f) => pm::NotificationResult::Failure(failure(f)) });
            (K::CompletePromise, C::CompletePromise(pm::CompletePromiseCommandMessage { key: o(&m.key), result_completion_id: m.result_completion_id, name: o(&m.name), completion }))
        }
        T::SleepCommand => { let m = d!(SleepCommandMessage); (K::Sleep, C::Sleep(pm::SleepCommandMessage { wake_up_time: m.wake_up_time, result_completion_id: m.result_completion_id, name: o(&m.name) })) }
        T::CallCommand => {
            let m = d!(CallCommandMessage);
            (K::Call, C::Call(pm::CallCommandMessage { service_name: o(&m.service_name), handler_name: o(&m.handler_name), parameter: ob(&m.parameter), headers: pairs(&m.headers),
                key: o(&m.key), idempotency_key: oo(&m.idempotency_key), scope: oo(&m.scope), limit_key: oo(&m.limit_key),
                invocation_id_notification_idx: m.invocation_id_notification_idx, result_completion_id: m.result_completion_id, name: o(&m.name), affinity: m.affinity as u32 }))
        }
        T::OneWayCallCommand => {
            let m = d!(OneWayCallCommandMessage);
            (K::OneWayCall, C::OneWayCall(pm::OneWayCallCommandMessage { service_name: o(&m.service_name), handler_name: o(&m.handler_name), parameter: ob(&m.parameter),
                invoke_time: m.invoke_time, headers: pairs(&m.headers), key: o(&m.key), idempotency_key: oo(&m.idempotency_key), scope: oo(&m.scope), limit_key: oo(&m.limit_key),
                invocation_id_notification_idx: m.invocation_id_notification_idx, name: o(&m.name), affinity: m.affinity as u32 }))
        }
        T::SendSignalCommand => {
            let m = d!(SendSignalCommandMessage);
            let signal_id = m.signal_id.map(|s| match s { um::send_signal_command_message::SignalId::Idx(i) => pm::SignalId::Idx(i), um::send_signal_command_message::SignalId::Name(n) => pm::SignalId::Name(o(&n)) });
            (K::SendSignal, C::SendSignal(pm::SendSignalCommandMessage { target_invocation_id: o(&m.target_invocation_id), entry_name: o(&m.entry_name), signal_id,
                result: res!(m.result, send_signal_command_message: Void, Value, Failure) }))
        }
        T::RunCommand => { let m = d!(RunCommandMessage); (K::Run, C::Run(pm::RunCommandMessage { result_completion_id: m.result_completion_id, name: o(&m.name) })) }
        T::AttachInvocationCommand => {
            use um::attach_invocation_command_message::Target as X;
            let m = d!(AttachInvocationCommandMessage);
            (K::AttachInvocation, C::AttachInvocation(pm::AttachInvocationCommandMessage { result_completion_id: m.result_completion_id, name: o(&m.name),
                target: target(m.target, |t| match t { X::InvocationId(i) => pm::Target::InvocationId(o(&i)), X::IdempotentRequestTarget(t) => idempotent(t), X::WorkflowTarget(t) => workflow(t) }) }))
        }
        T::GetInvocationOutputCommand => {
            use um::get_invocation_output_command_message::Target as X;
            let m = d!(GetInvocationOutputCommandMessage);
            (K::GetInvocationOutput, C::GetInvocationOutput(pm::GetInvocationOutputCommandMessage { result_completion_id: m.result_completion_id, name: o(&m.name),
                target: target(m.target, |t| match t { X::InvocationId(i) => pm::Target::InvocationId(o(&i)), X::IdempotentRequestTarget(t) => idempotent(t), X::WorkflowTarget(t) => workflow(t) }) }))
        }
        T::CompleteAwakeableCommand => { let m = d!(CompleteAwakeableCommandMessage); (K::CompleteAwakeable, C::CompleteAwakeable(pm::CompleteAwakeableCommandMessage { awakeable_id: o(&m.awakeable_id), result: res!(m.result, complete_awakeable_command_message: Value, Failure), name: o(&m.name) })) }
        _ => return None,
    })
}

fn result(r: um::notification_template::Result) -> pm::NotificationResult {
    use um::notification_template::Result as R;
    match r {
        R::Void(_) => pm::NotificationResult::Void,
        R::Value(v) => pm::NotificationResult::Value(ob(&v.content)),
        R::Failure(f) => pm::NotificationResult::Failure(failure(f)),
        R::InvocationId(i) => pm::NotificationResult::InvocationId(o(&i)),
        R::StateKeys(k) => pm::NotificationResult::StateKeys(keys(k)),
    }
}

/// What the runtime sends, for the port.
fn incoming(raw: RawMessage) -> pm::Message {
    use um::notification_template::Id;
    match raw.ty() {
        T::Start => {
            let m = raw.decode_to::<um::StartMessage>(0).unwrap();
            pm::Message::Start(pm::StartMessage { known_entries: m.known_entries, partial_state: m.partial_state,
                state_map: Some(List(m.state_map.iter().map(|e| (ob(&e.key), ob(&e.value))).collect())),
                retry_count_since_last_stored_entry: m.retry_count_since_last_stored_entry, duration_since_last_stored_entry: m.duration_since_last_stored_entry })
        }
        T::ProposeRunCompletionAck => pm::Message::ProposeRunCompletionAck(Some(raw.decode_to::<um::ProposeRunCompletionAckMessage>(0).unwrap().completion_id)),
        T::GetStateEphemeralNotification => {
            let m = raw.decode_to::<um::GetStateEphemeralNotificationMessage>(0).unwrap();
            pm::Message::GetStateEphemeralNotification(Some((m.ephemeral_completion_id, res!(m.result, get_state_ephemeral_notification_message: Void, Value))))
        }
        t if t.is_command() => { let (ty, m) = command(raw).unwrap(); pm::Message::Command(pm::RawMessage { ty, body: Some(m) }) }
        t if t.is_notification() => {
            let n = raw.decode_as_notification().unwrap();
            let id = match n.id { Id::CompletionId(i) => pm::NotificationId::CompletionId(i), Id::SignalId(i) => pm::NotificationId::SignalId(i), Id::SignalName(s) => pm::NotificationId::SignalName(o(&s)) };
            pm::Message::Notification(Some(pm::Notification { id, result: result(n.result) }))
        }
        _ => pm::Message::Unexpected,
    }
}

// ---- what is compared, as text ----

trait Show { fn show(&self) -> String; }
impl Show for Octets { fn show(&self) -> String { format!("{:?}", String::from_utf8_lossy(&self.0)) } }
impl Show for u32 { fn show(&self) -> String { self.to_string() } }
impl<A: Show> Show for Option<A> { fn show(&self) -> String { match self { Some(a) => format!("Some({})", a.show()), None => "None".into() } } }
impl<A: Show> Show for List<A> { fn show(&self) -> String { format!("[{}]", self.0.iter().map(|a| a.show()).collect::<Vec<_>>().join(", ")) } }
impl<A: Show, B: Show> Show for (A, B) { fn show(&self) -> String { format!("({}, {})", self.0.show(), self.1.show()) } }
impl Show for pm::NotificationResult {
    fn show(&self) -> String {
        use pm::NotificationResult as R;
        match self {
            R::Void => "Void".into(), R::Value(v) => format!("Value({})", v.show()), R::StateKeys(k) => format!("Keys({})", k.show()), R::InvocationId(i) => format!("Id({})", i.show()),
            R::Failure(f) => format!("Failure({}, {}, {})", f.code, f.message.show(), f.metadata.show()),
        }
    }
}
impl Show for pm::Target {
    fn show(&self) -> String {
        match self {
            pm::Target::InvocationId(i) => format!("Id({})", i.show()),
            pm::Target::IdempotentRequestTarget { service_name, service_key, handler_name, idempotency_key, scope } =>
                [service_name.show(), service_key.show(), handler_name.show(), idempotency_key.show(), scope.show()].join(","),
            pm::Target::WorkflowTarget { workflow_name, workflow_key, scope } => [workflow_name.show(), workflow_key.show(), scope.show()].join(";"),
        }
    }
}
impl Show for pm::CommandMessage {
    fn show(&self) -> String {
        use pm::CommandMessage as C;
        macro_rules! f { ($n:literal, $m:ident, $($x:ident),*) => { format!(concat!($n, "{}"), [$($m.$x.show()),*].join(" ")) } }
        match self {
            C::Input(m) => f!("Input ", m, headers, value, name),
            C::Output(m) => f!("Output ", m, name, result),
            C::GetLazyState(m) => f!("GetLazyState ", m, key, result_completion_id, name),
            C::SetState(m) => f!("SetState ", m, key, value, name),
            C::ClearState(m) => f!("ClearState ", m, key, name),
            C::ClearAllState(m) => f!("ClearAllState ", m, name),
            C::GetLazyStateKeys(m) => f!("GetLazyStateKeys ", m, result_completion_id, name),
            C::GetEagerState(m) => f!("GetEagerState ", m, key, name, result),
            C::GetEagerStateKeys(m) => f!("GetEagerStateKeys ", m, value, name),
            C::GetPromise(m) => f!("GetPromise ", m, key, result_completion_id, name),
            C::PeekPromise(m) => f!("PeekPromise ", m, key, result_completion_id, name),
            C::CompletePromise(m) => f!("CompletePromise ", m, key, result_completion_id, name, completion),
            C::Sleep(m) => format!("Sleep {} {} {}", m.wake_up_time, m.result_completion_id, m.name.show()),
            C::Call(m) => f!("Call ", m, service_name, handler_name, parameter, headers, key, idempotency_key, scope, limit_key, invocation_id_notification_idx, result_completion_id, name, affinity),
            C::OneWayCall(m) => format!("{} at {}", f!("Send ", m, service_name, handler_name, parameter, headers, key, idempotency_key, scope, limit_key, invocation_id_notification_idx, name, affinity), m.invoke_time),
            C::SendSignal(m) => format!("SendSignal {} {} {} {}", m.target_invocation_id.show(), m.entry_name.show(),
                match &m.signal_id { None => "None".into(), Some(pm::SignalId::Idx(i)) => format!("#{i}"), Some(pm::SignalId::Name(n)) => n.show() }, m.result.show()),
            C::Run(m) => f!("Run ", m, result_completion_id, name),
            C::AttachInvocation(m) => f!("Attach ", m, result_completion_id, name, target),
            C::GetInvocationOutput(m) => f!("GetOutput ", m, result_completion_id, name, target),
            C::CompleteAwakeable(m) => f!("CompleteAwakeable ", m, awakeable_id, result, name),
        }
    }
}
fn tree_up(f: &um::Future) -> String {
    format!("{}{:?}{:?}{:?}({})", f.combinator_type, f.waiting_completions, f.waiting_signals, f.waiting_named_signals, f.nested_futures.iter().map(tree_up).collect::<Vec<_>>().join(","))
}
fn flat(f: &pm::Future, c: &mut Vec<u32>, s: &mut Vec<u32>, n: &mut Vec<String>) {
    c.extend(&f.waiting_completions.0); s.extend(&f.waiting_signals.0); n.extend(f.waiting_named_signals.0.iter().map(|x| String::from_utf8(x.0.clone()).unwrap()));
    for g in &f.nested_futures { flat(g, c, s, n); }
}
fn tree_port(f: &pm::Future) -> String {
    let names: Vec<String> = f.waiting_named_signals.0.iter().map(|x| String::from_utf8(x.0.clone()).unwrap()).collect();
    format!("{}{:?}{:?}{:?}({})", f.combinator_type, f.waiting_completions.0, f.waiting_signals.0, names, f.nested_futures.iter().map(tree_port).collect::<Vec<_>>().join(","))
}
#[derive(Clone, PartialEq, prost::Message)]
struct SuspensionV6 {
    #[prost(uint32, repeated, tag = "1")] c: Vec<u32>,
    #[prost(uint32, repeated, tag = "2")] s: Vec<u32>,
    #[prost(string, repeated, tag = "3")] n: Vec<String>,
}

fn sent_up(ver: u32, raw: RawMessage) -> String {
    match raw.ty() {
        T::Error => { let m = raw.decode_to::<um::ErrorMessage>(0).unwrap(); format!("Error {} {} {:?}", m.code, m.behavior, m.next_retry_delay) }
        T::End => "End".into(),
        T::ProposeRunCompletion => {
            let ack = raw.header().requested_ack();
            let m = raw.decode_to::<um::ProposeRunCompletionMessage>(0).unwrap();
            let r = m.result.map(|r| match r { um::propose_run_completion_message::Result::Value(v) => pm::NotificationResult::Value(ob(&v)), um::propose_run_completion_message::Result::Failure(f) => pm::NotificationResult::Failure(failure(f)) });
            format!("Propose {} {} {ack:?}", m.result_completion_id, r.show())
        }
        T::Suspension if ver >= 7 => format!("Suspend {}", tree_up(&raw.decode_to::<um::SuspensionMessage>(0).unwrap().awaiting_on.unwrap())),
        T::Suspension => { let m = <SuspensionV6 as prost::Message>::decode(raw.into_payload()).unwrap(); format!("Suspend {:?}{:?}{:?}", m.c, m.s, m.n) }
        T::AwaitingOn => { let m = raw.decode_to::<um::AwaitingOnMessage>(0).unwrap(); format!("AwaitingOn {} {}", tree_up(&m.awaiting_on.unwrap()), m.executing_side_effects) }
        T::GetStateEphemeralCommand => { let m = raw.decode_to::<um::GetStateEphemeralCommandMessage>(0).unwrap(); format!("Read {} {}", m.ephemeral_completion_id, ob(&m.key).show()) }
        _ => command(raw).unwrap().1.show(),
    }
}
fn sent_port(ver: u32, m: &pm::OutMessage) -> String {
    use pm::OutMessage as M;
    match m {
        M::Command(c) => c.show(),
        M::End => "End".into(),
        M::Error { code, behavior, next_retry_delay } => format!("Error {code} {} {next_retry_delay:?}", behavior_number(behavior)),
        M::ProposeRunCompletion { result_completion_id, result, requested_ack } => format!("Propose {result_completion_id} Some({}) {:?}", result.show(), Some(*requested_ack)),
        M::Suspension { awaiting_on } if ver >= 7 => format!("Suspend {}", tree_port(awaiting_on)),
        M::Suspension { awaiting_on } => { let (mut c, mut s, mut n) = (vec![], vec![], vec![]); flat(awaiting_on, &mut c, &mut s, &mut n); format!("Suspend {c:?}{s:?}{n:?}") }
        M::AwaitingOn { awaiting_on, executing_side_effects } => format!("AwaitingOn {} {executing_side_effects}", tree_port(awaiting_on)),
        M::GetStateEphemeralCommand { ephemeral_completion_id, key } => format!("Read {ephemeral_completion_id} {}", key.show()),
    }
}
fn behavior_number(b: &pm::ErrorBehavior) -> i32 {
    use um::ErrorBehavior as B;
    match b { pm::ErrorBehavior::Retry => i32::from(B::Retry), pm::ErrorBehavior::Pause => i32::from(B::Pause), pm::ErrorBehavior::Fail => i32::from(B::Fail) }
}

fn value_up(v: Value) -> String {
    match v {
        Value::Void => "Void".into(), Value::Success(b) => format!("Value({})", ob(&b).show()), Value::StateKeys(k) => format!("Keys({})", List(k.iter().map(|k| o(k)).collect()).show()),
        Value::InvocationId(i) => format!("Id({})", o(&i).show()),
        Value::Failure(f) => format!("Failure({}, {}, {})", f.code, o(&f.message).show(), List(f.metadata.iter().map(|(k, v)| (o(k), o(v))).collect()).show()),
    }
}

// ---- random choices ----

#[derive(Clone)]
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn chance(&mut self, p: usize) -> bool { self.below(100) < p }
    fn word(&mut self) -> String { ["a", "b", "c", "dd", "e1"][self.below(5)].into() }
    fn maybe(&mut self) -> Option<String> { if self.chance(30) { Some(self.word()) } else { None } }
}

/// What a completion id stands for: which results the runtime may give it.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind { LazyState, LazyKeys, Promise, Peek, Complete, Sleep, Id, Result, Run, Output }

// ---- one attempt on both sides ----

struct Pair { version: Version, up: CoreVM, port: Endpoint, enc: Encoder, dec: Decoder, dec_in: Decoder, ver: u32, log: Vec<String>, closed: bool }

struct Config { ver: Version, implicit: Option<(bool, bool)>, lax: bool, policy: u8, mismatch: u8 }

impl Config {
    fn random(r: &mut Rng) -> Self {
        Config { ver: [Version::V5, Version::V6, Version::V7, Version::V8, Version::V9][r.below(5)], implicit: if r.chance(75) { Some((r.chance(70), r.chance(40))) } else { None },
            lax: r.chance(15), policy: r.below(3) as u8, mismatch: r.below(3) as u8 }
    }
    fn up(&self) -> CoreVM {
        let options = VMOptions {
            implicit_cancellation: match self.implicit { Some((a, b)) => ImplicitCancellationOption::Enabled { cancel_children_calls: a, cancel_children_one_way_calls: b }, None => ImplicitCancellationOption::Disabled },
            non_determinism_checks: if self.lax { NonDeterministicChecksOption::PayloadChecksDisabled } else { NonDeterministicChecksOption::Enabled },
            awaiting_on_policy: [AwaitingOnPolicy::SendAlways, AwaitingOnPolicy::DontSendWhenExecutingRun, AwaitingOnPolicy::DontSend][self.policy as usize],
            journal_mismatch_retry_behavior: match self.mismatch { 0 => JournalMismatchRetryBehavior::Pause, 1 => JournalMismatchRetryBehavior::FailTerminally, _ => JournalMismatchRetryBehavior::FollowRetryPolicy },
            signal_delivery: SignalDelivery::Queued,
        };
        CoreVM::new(vec![("content-type".to_owned(), self.ver.to_string())], options).unwrap()
    }
    fn port(&self) -> Endpoint {
        use port::context::AwaitingOnPolicy as P;
        let options = pv::VMOptions {
            implicit_cancellation: match self.implicit { Some((a, b)) => pv::ImplicitCancellationOption::Enabled { cancel_children_calls: a, cancel_children_one_way_calls: b }, None => pv::ImplicitCancellationOption::Disabled },
            journal_mismatch_retry_behavior: match self.mismatch { 0 => pv::JournalMismatchRetryBehavior::Pause, 1 => pv::JournalMismatchRetryBehavior::FailTerminally, _ => pv::JournalMismatchRetryBehavior::FollowRetryPolicy },
        };
        let policy = [P::SendAlways, P::DontSendWhenExecutingRun, P::DontSend];
        let p = policy.into_iter().nth(self.policy as usize).unwrap();
        Endpoint::new(self.ver as u32, options, self.lax, p, Ghost::assume_new())
    }
}

/// The host's side of a retry policy: upstream's own arithmetic for the policies used here.
struct Policy { max: Option<u32>, pause: bool, interval: Option<u64> }
impl pr::RetryPolicy for Policy {
    fn next_retry(&self, i: PortRetryInfo) -> pr::NextRetry {
        if self.max.is_some_and(|m| m <= i.retry_count) { if self.pause { pr::NextRetry::Pause } else { pr::NextRetry::FailAsTerminal } } else { pr::NextRetry::Retry(self.interval) }
    }
    fn should_pause_on_max_attempts(&self) -> bool { self.pause }
    // what the proof speaks of; never called
    fn decides(&self, _: PortRetryInfo) -> pr::NextRetry { unreachable!() }
    fn pauses(&self) -> bool { unreachable!() }
}

#[derive(Default)]
struct Stats { replayed: u64, ops: BTreeMap<&'static str, u64>, errors: BTreeMap<u16, u64>, runs: u64, replays: u64, changed: u64, left_out: BTreeMap<&'static str, u64>, fixed: BTreeMap<&'static str, u64>, outputs: u64 }

impl Pair {
    fn new(c: &Config) -> Self {
        Pair { version: c.ver, up: c.up(), port: c.port(), enc: Encoder::new(c.ver), dec: Decoder::new(c.ver), dec_in: Decoder::new(c.ver), ver: c.ver as u32, log: vec![], closed: false }
    }
    fn check(&mut self, what: String, up: String, port: String) {
        self.log.push(format!("{what} -> {up}"));
        assert!(up == port, "{}\nupstream: {up}\nport:     {port}", self.log.join("\n"));
    }
    /// Whether the program can start, or how the attempt ended; and the state.
    fn ready(&mut self) {
        let up = match self.up.is_ready_to_execute() { Ok(b) => b.to_string(), Err(e) => format!("error {}", e.code()) };
        let port = match self.port.is_ready_to_execute() { Ok(b) => b.to_string(), Err(e) => format!("error {}", e.code) };
        self.check("ready".into(), up, port);
        let port = match self.port.state() { pv::VmState::WaitingPreFlight => State::WaitingPreFlight, pv::VmState::Replaying => State::Replaying, pv::VmState::Processing => State::Processing, pv::VmState::Closed => State::Closed };
        let up = self.up.state();
        self.check("state".into(), format!("{up:?}"), format!("{port:?}"));
    }
    fn feed(&mut self, what: &str, b: Bytes) {
        self.dec_in.push(b.clone());
        let mut frames = VecDeque::new();
        while let Some(raw) = self.dec_in.consume_next().unwrap() { frames.push_back(Frame::Message(incoming(raw))); }
        let up = self.up.notify_input(b);
        let port = self.port.notify_input(frames);
        self.check(format!("input {what}"), up.to_string(), port.to_string());
        self.ready();
    }
    /// A message that no runtime may send here.
    fn wrong(&mut self, r: &mut Rng) {
        let (what, b) = match r.below(5) {
            0 => ("a type that does not exist", Bytes::from_static(&[0x01, 0x23, 0, 0, 0, 0, 0, 0])),
            1 => ("octets that are no message", Bytes::from_static(&[0x80, 0x0C, 0, 0, 0, 0, 0, 2, 0xFF, 0xFF])),
            2 => ("a command after the journal", self.enc.encode(&um::ClearAllStateCommandMessage::default())),
            3 => ("a message only an SDK sends", self.enc.encode(&um::EndMessage::default())),
            _ => ("the ack of no run", self.enc.encode(&um::ProposeRunCompletionAckMessage { completion_id: 1000 })),
        };
        let frame = if !what.starts_with("octets") { let mut d = Decoder::new(self.version); d.push(b.clone()); match d.consume_next() { Ok(Some(raw)) => Frame::Message(incoming(raw)), _ => Frame::Malformed(port::errors::Error::new(500)) } }
            else { Frame::Message(pm::Message::Notification(None)) };
        let up = self.up.notify_input(b);
        let port = self.port.notify_input(VecDeque::from([frame]));
        self.check(format!("input: {what}"), up.to_string(), port.to_string());
    }
    /// What both wrote, the same; the raw messages for the runtime.
    fn output(&mut self, stats: &mut Stats) -> Vec<Bytes> {
        let b = self.up.take_output();
        let mut raw = vec![];
        let mut rest = b.clone();
        while !rest.is_empty() { let n = 8 + u32::from_be_bytes(rest[4..8].try_into().unwrap()) as usize; raw.push(rest.split_to(n)); }
        self.dec.push(b);
        let mut up = vec![];
        while let Some(m) = self.dec.consume_next().unwrap() { up.push(sent_up(self.ver, m)); }
        let port: Vec<String> = self.port.take_output().0.iter().map(|m| sent_port(self.ver, m)).collect();
        stats.outputs += up.len() as u64;
        self.check("output".into(), up.join(" | "), port.join(" | "));
        raw
    }
}

fn code<X>(r: &Result<X, Error>, s: &mut Stats) -> String { match r { Ok(_) => "ok".into(), Err(e) => { *s.errors.entry(e.code()).or_default() += 1; format!("error {}", e.code()) } } }

type Fut = UnresolvedFuture;
fn future(r: &mut Rng, hs: &[(u32, Option<Kind>)], depth: usize) -> Fut {
    if depth == 0 || r.chance(35) { return Fut::Single(hs[r.below(hs.len())].0.into()); }
    let n = if r.chance(5) { 0 } else { 1 + r.below(3) };
    let v = (0..n).map(|_| future(r, hs, depth - 1)).collect();
    match r.below(5) { 0 => Fut::FirstCompleted(v), 1 => Fut::AllCompleted(v), 2 => Fut::FirstSucceededOrAllFailed(v), 3 => Fut::AllSucceededOrFirstFailed(v), _ => Fut::Unknown(v) }
}
fn future_port(f: &Fut) -> pm::UnresolvedFuture {
    use pm::UnresolvedFuture as P;
    let all = |v: &[Fut]| v.iter().map(future_port).collect();
    match f { Fut::Single(h) => P::Single((*h).into()), Fut::FirstCompleted(v) => P::FirstCompleted(all(v)), Fut::AllCompleted(v) => P::AllCompleted(all(v)),
        Fut::FirstSucceededOrAllFailed(v) => P::FirstSucceededOrAllFailed(all(v)), Fut::AllSucceededOrFirstFailed(v) => P::AllSucceededOrFirstFailed(all(v)), Fut::Unknown(v) => P::Unknown(all(v)), _ => unreachable!() }
}

// ---- the runtime ----

struct Runtime { journal: Vec<Bytes>, open: Vec<(u32, Kind)>, runs: BTreeMap<u32, Bytes>, reads: Vec<u32>, state: Vec<(String, String)>, partial: bool, next_signal: u32 }

impl Runtime {
    fn wrote(&mut self, raw: Vec<Bytes>, c: &Config) {
        for b in raw {
            let mut d = Decoder::new(c.ver);
            d.push(b.clone());
            let m = d.consume_next().unwrap().unwrap();
            let id = |m: &pm::CommandMessage| -> Vec<(u32, Kind)> {
                use pm::CommandMessage as C;
                match m {
                    C::GetLazyState(m) => vec![(m.result_completion_id, Kind::LazyState)], C::GetLazyStateKeys(m) => vec![(m.result_completion_id, Kind::LazyKeys)],
                    C::GetPromise(m) => vec![(m.result_completion_id, Kind::Promise)], C::PeekPromise(m) => vec![(m.result_completion_id, Kind::Peek)],
                    C::CompletePromise(m) => vec![(m.result_completion_id, Kind::Complete)], C::Sleep(m) => vec![(m.result_completion_id, Kind::Sleep)],
                    C::Call(m) => vec![(m.invocation_id_notification_idx, Kind::Id), (m.result_completion_id, Kind::Result)], C::OneWayCall(m) => vec![(m.invocation_id_notification_idx, Kind::Id)],
                    C::Run(m) => vec![(m.result_completion_id, Kind::Run)], C::AttachInvocation(m) => vec![(m.result_completion_id, Kind::Result)],
                    C::GetInvocationOutput(m) => vec![(m.result_completion_id, Kind::Output)], _ => vec![],
                }
            };
            match m.ty() {
                T::ProposeRunCompletion => {
                    let p = m.decode_to::<um::ProposeRunCompletionMessage>(0).unwrap();
                    use um::{propose_run_completion_message::Result as P, run_completion_notification_message::Result as R};
                    let result = p.result.map(|r| match r { P::Value(v) => R::Value(v.into()), P::Failure(f) => R::Failure(f) });
                    self.runs.insert(p.result_completion_id, Encoder::new(c.ver).encode(&um::RunCompletionNotificationMessage { completion_id: p.result_completion_id, result }));
                }
                T::GetStateEphemeralCommand => self.reads.push(m.decode_to::<um::GetStateEphemeralCommandMessage>(0).unwrap().ephemeral_completion_id),
                t if t.is_command() => { self.journal.push(b); self.open.extend(id(&command(m).unwrap().1)); }
                _ => {}
            }
        }
    }
    /// One thing the runtime does: a notification that it journals and sends.
    fn event(&mut self, r: &mut Rng, p: &mut Pair, _c: &Config) {
        if r.below(400) == 0 { p.wrong(r); return; }
        let value = |r: &mut Rng| um::Value { content: Bytes::from(r.word()) };
        let fail = |r: &mut Rng| um::Failure { code: 400 + r.below(200) as u32, message: r.word(), metadata: if r.chance(20) { vec![um::FailureMetadata { key: r.word(), value: r.word() }] } else { vec![] } };
        if !self.runs.is_empty() && r.chance(50) {
            let id = *self.runs.keys().nth(r.below(self.runs.len())).unwrap();
            let b = self.runs.remove(&id).unwrap();
            self.open.retain(|x| x.0 != id);
            self.journal.push(b.clone());
            if p.ver >= 7 { let ack = p.enc.encode(&um::ProposeRunCompletionAckMessage { completion_id: id }); p.feed("ack", ack); } else { p.feed("run completion", b); }
            return;
        }
        if !self.reads.is_empty() && r.chance(60) {
            let id = self.reads.remove(r.below(self.reads.len()));
            use um::get_state_ephemeral_notification_message::Result as R;
            let result = Some(if r.chance(50) { R::Void(Default::default()) } else { R::Value(value(r)) });
            let b = p.enc.encode(&um::GetStateEphemeralNotificationMessage { ephemeral_completion_id: id, result });
            p.feed("ephemeral", b);
            return;
        }
        let ready: Vec<usize> = (0..self.open.len()).filter(|i| self.open[*i].1 != Kind::Run).collect();
        if !ready.is_empty() && r.chance(75) {
            let (completion_id, kind) = self.open.remove(ready[r.below(ready.len())]);
            macro_rules! vf { ($m:ident, $e:ident, $v:expr) => {{ use um::$e::Result as R; let result = Some($v(R::Value as fn(um::Value) -> R, R::Failure as fn(um::Failure) -> R)); p.enc.encode(&um::$m { completion_id, result }) }} }
            let ok = r.chance(70);
            let b = match kind {
                Kind::LazyState => { use um::get_lazy_state_completion_notification_message::Result as R; p.enc.encode(&um::GetLazyStateCompletionNotificationMessage { completion_id, result: Some(if ok { R::Value(value(r)) } else { R::Void(Default::default()) }) }) }
                Kind::LazyKeys => p.enc.encode(&um::GetLazyStateKeysCompletionNotificationMessage { completion_id, state_keys: Some(um::StateKeys { keys: vec![Bytes::from(r.word())] }) }),
                Kind::Promise => vf!(GetPromiseCompletionNotificationMessage, get_promise_completion_notification_message, |v: fn(_) -> R, f: fn(_) -> R| if ok { v(value(r)) } else { f(fail(r)) }),
                Kind::Peek => { use um::peek_promise_completion_notification_message::Result as R; p.enc.encode(&um::PeekPromiseCompletionNotificationMessage { completion_id, result: Some(match r.below(3) { 0 => R::Void(Default::default()), 1 => R::Value(value(r)), _ => R::Failure(fail(r)) }) }) }
                Kind::Complete => { use um::complete_promise_completion_notification_message::Result as R; p.enc.encode(&um::CompletePromiseCompletionNotificationMessage { completion_id, result: Some(if ok { R::Void(Default::default()) } else { R::Failure(fail(r)) }) }) }
                Kind::Sleep => p.enc.encode(&um::SleepCompletionNotificationMessage { completion_id, void: Some(Default::default()) }),
                Kind::Id => p.enc.encode(&um::CallInvocationIdCompletionNotificationMessage { completion_id, invocation_id: format!("inv{completion_id}") }),
                Kind::Result => vf!(CallCompletionNotificationMessage, call_completion_notification_message, |v: fn(_) -> R, f: fn(_) -> R| if ok { v(value(r)) } else { f(fail(r)) }),
                Kind::Output => { use um::get_invocation_output_completion_notification_message::Result as R; p.enc.encode(&um::GetInvocationOutputCompletionNotificationMessage { completion_id, result: Some(match r.below(3) { 0 => R::Void(Default::default()), 1 => R::Value(value(r)), _ => R::Failure(fail(r)) }) }) }
                Kind::Run => unreachable!(),
            };
            self.journal.push(b.clone());
            p.feed(&format!("completion {completion_id} {kind:?}"), b);
            return;
        }
        use um::signal_notification_message::{Result as R, SignalId as S};
        let (signal_id, name) = match r.below(6) { 0 => (S::Idx(1), "cancel".to_string()), 1 | 2 => { let i = 17 + r.below(4) as u32; (S::Idx(i), i.to_string()) }, _ => { let w = r.word(); (S::Name(w.clone()), w) } };
        let result = if signal_id == S::Idx(1) || r.chance(30) { R::Void(Default::default()) } else if r.chance(70) { R::Value(value(r)) } else { R::Failure(fail(r)) };
        self.next_signal += 1;
        let b = p.enc.encode(&um::SignalNotificationMessage { signal_id: Some(signal_id), result: Some(result) });
        self.journal.push(b.clone());
        p.feed(&format!("signal {name}"), b);
    }
    fn start(&self, r: &mut Rng, p: &mut Pair) {
        let m = um::StartMessage { id: Bytes::from_static(b"inv"), debug_id: "inv".into(), known_entries: self.journal.len() as u32, partial_state: self.partial,
            state_map: self.state.iter().map(|(k, v)| um::start_message::StateEntry { key: Bytes::from(k.clone()), value: Bytes::from(v.clone()) }).collect(),
            retry_count_since_last_stored_entry: r.below(4) as u32, duration_since_last_stored_entry: r.below(5000) as u64, ..Default::default() };
        let b = p.enc.encode(&m);
        p.feed("start", b);
        let all: Vec<u8> = self.journal.iter().flat_map(|b| b.to_vec()).collect();
        // in pieces of any size
        let cut = if r.chance(50) { r.below(all.len() + 1) } else { all.len() };
        let (a, b) = all.split_at(cut);
        for (i, x) in [a, b].into_iter().enumerate() { if !x.is_empty() { p.feed_part(i, x); } }
    }
}

impl Pair {
    /// Octets that may end inside a message. The port's transport hands over whole messages.
    fn feed_part(&mut self, i: usize, x: &[u8]) {
        let b = Bytes::copy_from_slice(x);
        self.dec_in.push(b.clone());
        let mut frames = VecDeque::new();
        while let Some(raw) = self.dec_in.consume_next().unwrap() { frames.push_back(Frame::Message(incoming(raw))); }
        let (up, port) = (self.up.notify_input(b), self.port.notify_input(frames));
        self.check(format!("journal part {i}"), up.to_string(), port.to_string());
    }
}

// ---- the program ----

/// Run one attempt. `prog` decides what the program does, `env` what the runtime does.
///
/// `turn`: from this step on, it does something else; `stop`: it ends before this step.
fn attempt(c: &Config, rt: &mut Runtime, prog: &mut Rng, env: &mut Rng, s: &mut Stats, turn: (u64, usize), stop: usize) {
    let mut p = Pair::new(c);
    rt.reads.clear();
    // a run that was proposed and not journaled is lost with its attempt
    rt.runs.clear();
    rt.start(env, &mut p);
    let before = p.port.vm.commands.0.len();
    p.ready();
    if over(&p.port) { after(&mut p, s, &[], env); return; }
    let (u, q) = (p.up.sys_input(), p.port.sys_input());
    let (u, q) = (match u { Ok(i) => ob(&i.input).show(), Err(e) => format!("error {}", e.code()) }, match q { Ok(pm::CommandMessage::Input(m)) => m.value.unwrap().show(), Ok(_) => "?".into(), Err(e) => format!("error {}", e.code) });
    p.check("sys_input".into(), u, q);
    let mut hs: Vec<(u32, Option<Kind>)> = vec![(1, None)];
    let mut running: Vec<u32> = vec![];
    let mut reads: Vec<u32> = vec![];
    let mut keys_known = rt.state.clone();
    let mut cleared = false;
    let steps = 3 + prog.below(25);
    // a program whose codec gives other octets each time that it runs
    let anew = before > 1 && env.chance(25);
    let mut wait_for: Option<Fut> = None;
    for step in 0..steps {
        if step == turn.1 { *prog = Rng(turn.0); }
        if step >= stop { break; }
        while env.chance(35) && !p.closed { rt.event(env, &mut p, c); }
        if !p.closed && env.chance(4) { p.up.notify_input_closed(); p.port.notify_input_closed(); p.log.push("input closed".into()); p.closed = true; }
        let call = |p: &mut Pair, s: &mut Stats, hs: &mut Vec<(u32, Option<Kind>)>, what: String, name: &'static str, up: Result<Vec<(u32, Kind)>, Error>, x: Syscall| {
            *s.ops.entry(name).or_default() += 1;
            let q = p.port.call(x);
            let su = match &up { Ok(v) => format!("{:?}", v.iter().map(|x| x.0).collect::<Vec<_>>()), Err(_) => code(&up, s) };
            let sq = match &q { Ok(Answer::Done) => "[]".into(), Ok(Answer::Handle(h)) => format!("[{h}]"), Ok(Answer::Handles(a, b)) => format!("[{a}, {b}]"), Ok(Answer::Run(h)) => format!("[{}]", h.handle), Err(e) => format!("error {}", e.code) };
            p.check(what, su, sq);
            if let Ok(v) = up { hs.extend(v.into_iter().map(|(h, k)| (h, Some(k)))); }
        };
        let unstable = prog.chance(10);
        let po = || if unstable { PayloadOptions::unstable_serialization() } else { PayloadOptions::stable_serialization() };
        let one = |r: Result<NotificationHandle, Error>, k: Kind| r.map(|h| vec![(u32::from(h), k)]);
        // whether this call brings another payload than the program that wrote the journal: mostly if nobody checks it
        let waived = c.lax || unstable;
        let other = |p: &Pair, s: &mut Stats, env: &mut Rng| {
            let yes = anew && !p.port.vm.commands.0.is_empty() && (waived || env.chance(2));
            if yes { *s.ops.entry(if waived { "another payload in a replay, its check waived" } else { "another payload in a replay" }).or_default() += 1; }
            yes
        };
        let nonempty = |r: &mut Rng| -> (NonEmptyValue, pc::NonEmptyValue) {
            if r.chance(70) { let w = r.word(); (NonEmptyValue::Success(Bytes::from(w.clone())), pc::NonEmptyValue::Success(o(&w))) } else {
                let (m, k) = (r.word(), r.word());
                let meta = r.chance(20);
                (NonEmptyValue::Failure(TerminalFailure { code: 409, message: m.clone(), metadata: if meta { vec![(k.clone(), k.clone())] } else { vec![] } }),
                 pc::NonEmptyValue::Failure(pm::Failure { code: 409, message: o(&m), metadata: List(if meta { vec![(o(&k), o(&k))] } else { vec![] }) }))
            }
        };
        let tgt = |r: &mut Rng| -> (Target, pc::CallTarget) {
            let e = |r: &mut Rng, p: usize| if r.chance(p) { Some(if r.chance(5) { String::new() } else { r.word() }) } else { None };
            let (sv, h, key, ik) = (r.word(), r.word(), r.maybe(), e(r, 20));
            let (scope, lk, af) = (e(r, 3), e(r, 2), if r.chance(3) { 1 + r.below(2) as u32 } else { 0 });
            let hd = if r.chance(20) { vec![(r.word(), r.word())] } else { vec![] };
            (Target { service: sv.clone(), handler: h.clone(), key: key.clone(), idempotency_key: ik.clone(), scope: scope.clone(), limit_key: lk.clone(),
                headers: hd.iter().map(|(k, v)| Header { key: k.clone().into(), value: v.clone().into() }).collect(), affinity: [DeploymentAffinity::None, DeploymentAffinity::Preferred, DeploymentAffinity::Required][af as usize] },
             pc::CallTarget { service: o(&sv), handler: o(&h), key: oo(&key), idempotency_key: oo(&ik), scope: oo(&scope), limit_key: oo(&lk), affinity: af, headers: List(hd.iter().map(|(k, v)| (o(k), o(v))).collect()) })
        };
        let attach = |r: &mut Rng| -> (AttachInvocationTarget, pm::Target) {
            let scope = if r.chance(5) { Some(if r.chance(10) { String::new() } else { r.word() }) } else { None };
            let (a, b, k, i) = (r.word(), r.word(), r.maybe(), r.word());
            match r.below(3) {
                0 => (AttachInvocationTarget::InvocationId(a.clone()), pm::Target::InvocationId(o(&a))),
                1 => (AttachInvocationTarget::WorkflowId { name: a.clone(), key: b.clone(), scope: scope.clone() }, pm::Target::WorkflowTarget { workflow_name: o(&a), workflow_key: o(&b), scope: oo(&scope) }),
                _ => (AttachInvocationTarget::IdempotencyId { service_name: a.clone(), service_key: k.clone(), handler_name: b.clone(), idempotency_key: i.clone(), scope: scope.clone() },
                      pm::Target::IdempotentRequestTarget { service_name: o(&a), service_key: oo(&k), handler_name: o(&b), idempotency_key: o(&i), scope: oo(&scope) }),
            }
        };
        match if wait_for.is_some() { 29 } else { prog.below(30) } {
            0 => { let (k, v, n) = (prog.word(), prog.word(), prog.maybe()); let v = octets(v, other(&p, s, env)); let up = p.up.sys_state_set(k.clone(), Bytes::from(v.clone()), n.clone(), po()).map(|_| vec![]);
                keys_known.push((k.clone(), v.clone()));
                call(&mut p, s, &mut hs, format!("set {k} {v}"), "set", up, Syscall::SetState { key: o(&k), value: o(&v), name: oo(&n), unstable }) }
            1 => { let (k, n) = (prog.word(), prog.maybe()); let up = p.up.sys_state_clear(k.clone(), n.clone()).map(|_| vec![]); cleared = true; call(&mut p, s, &mut hs, format!("clear {k}"), "clear", up, Syscall::ClearState { key: o(&k), name: oo(&n) }) }
            2 => { let n = prog.maybe(); let up = p.up.sys_state_clear_all(n.clone()).map(|_| vec![]); cleared = false; call(&mut p, s, &mut hs, "clear all".into(), "clear_all", up, Syscall::ClearAllState { name: oo(&n) }) }
            3 | 4 => { let (k, n) = (prog.word(), prog.maybe()); let up = one(p.up.sys_state_get(k.clone(), n.clone(), po()), Kind::LazyState); call(&mut p, s, &mut hs, format!("get {k}"), "get", up, Syscall::GetState { key: o(&k), name: oo(&n), unstable }) }
            5 => {
                let n = prog.maybe();
                // F6: upstream lists cleared keys
                if cleared { *s.left_out.entry("F6: the keys after a clear").or_default() += 1; } else {
                    let up = one(p.up.sys_state_get_keys(n.clone()), Kind::LazyKeys); call(&mut p, s, &mut hs, "get keys".into(), "get_keys", up, Syscall::GetStateKeys { name: oo(&n) })
                }
            }
            6 | 7 => { let (n, t) = (prog.word(), if prog.chance(2) { Duration::MAX } else { Duration::from_millis(prog.below(9000) as u64) }); let up = one(p.up.sys_sleep(n.clone(), t, None), Kind::Sleep);
                call(&mut p, s, &mut hs, format!("sleep {t:?}"), "sleep", up, Syscall::Sleep { name: o(&n), wake_up_time: t.as_millis() }) }
            8 | 9 => { let ((tu, tp), i, n) = (tgt(prog), prog.word(), prog.maybe()); let i = octets(i, other(&p, s, env));
                let up = p.up.sys_call(tu, Bytes::from(i.clone()), n.clone(), po()).map(|h| vec![(h.invocation_id_notification_handle.into(), Kind::Id), (h.call_notification_handle.into(), Kind::Result)]);
                call(&mut p, s, &mut hs, format!("call {i}"), "call", up, Syscall::Call { target: tp, input: o(&i), name: oo(&n), unstable }) }
            10 => { let ((tu, tp), i, n, d) = (tgt(prog), prog.word(), prog.maybe(), if prog.chance(40) { Some(Duration::from_millis(prog.below(99) as u64)) } else { None }); let i = octets(i, other(&p, s, env));
                let up = p.up.sys_send(tu, Bytes::from(i.clone()), d, n.clone(), po()).map(|h| vec![(h.invocation_id_notification_handle.into(), Kind::Id)]);
                call(&mut p, s, &mut hs, format!("send {i} {d:?}"), "send", up, Syscall::Send { target: tp, input: o(&i), delay: d.map(|d| d.as_millis()), name: oo(&n), unstable }) }
            11 => { let (i, v) = (prog.word(), nonempty(prog)); let (vu, vp) = outcome(v, other(&p, s, env), env); let up = p.up.sys_complete_awakeable(i.clone(), vu, po()).map(|_| vec![]); call(&mut p, s, &mut hs, format!("complete awakeable {i}"), "complete_awakeable", up, Syscall::CompleteAwakeable { id: o(&i), value: vp, unstable }) }
            12 => { let (i, n, v) = (prog.word(), prog.word(), nonempty(prog)); let (vu, vp) = outcome(v, other(&p, s, env), env);
                // F7: upstream compares the value of a signal though the payload checks are off. It is given the journal's
                let vu = match unlike(&p, c.lax, &i, &n, &vu) { Some(b) => { *s.fixed.entry("F7: another value of a signal, its check waived").or_default() += 1; NonEmptyValue::Success(b) } None => vu };
                let up = p.up.sys_complete_signal(i.clone(), n.clone(), vu).map(|_| vec![]); call(&mut p, s, &mut hs, format!("complete signal {i} {n}"), "complete_signal", up, Syscall::CompleteSignal { target: o(&i), name: o(&n), value: vp }) }
            13 => { let k = prog.word(); let up = one(p.up.sys_get_promise(k.clone()), Kind::Promise); call(&mut p, s, &mut hs, format!("get promise {k}"), "get_promise", up, Syscall::GetPromise { key: o(&k) }) }
            14 => { let k = prog.word(); let up = one(p.up.sys_peek_promise(k.clone()), Kind::Peek); call(&mut p, s, &mut hs, format!("peek promise {k}"), "peek_promise", up, Syscall::PeekPromise { key: o(&k) }) }
            15 => { let (k, v) = (prog.word(), nonempty(prog)); let (vu, vp) = outcome(v, other(&p, s, env), env); let up = one(p.up.sys_complete_promise(k.clone(), vu, po()), Kind::Complete); call(&mut p, s, &mut hs, format!("complete promise {k}"), "complete_promise", up, Syscall::CompletePromise { key: o(&k), value: vp, unstable }) }
            16 => { let i = prog.word(); let up = p.up.sys_cancel_invocation(i.clone()).map(|_| vec![]); call(&mut p, s, &mut hs, format!("cancel {i}"), "cancel", up, Syscall::CancelInvocation { target: o(&i) }) }
            17 => { let (tu, tp) = attach(prog); let up = one(p.up.sys_attach_invocation(tu), Kind::Result); call(&mut p, s, &mut hs, "attach".into(), "attach", up, Syscall::AttachInvocation { target: tp }) }
            18 => { let (tu, tp) = attach(prog); let up = one(p.up.sys_get_invocation_output(tu), Kind::Output); call(&mut p, s, &mut hs, "get output".into(), "get_output", up, Syscall::GetInvocationOutput { target: tp }) }
            19 => { let v = nonempty(prog); let (vu, vp) = outcome(v, other(&p, s, env), env); let up = p.up.sys_write_output(vu, po()).map(|_| vec![]); call(&mut p, s, &mut hs, "write output".into(), "write_output", up, Syscall::WriteOutput { value: vp, unstable }) }
            20 | 21 => { let n = prog.word(); let up = p.up.sys_run(n.clone()).map(|h| vec![(h.handle.into(), Kind::Run)]); call(&mut p, s, &mut hs, format!("run {n}"), "run", up, Syscall::Run { name: o(&n) });
                if prog.chance(70) { wait_for = Some(Fut::Single(hs.last().unwrap().0.into())); } }
            22 => {
                *s.ops.entry("signal_handle").or_default() += 1;
                let (up, q) = if prog.chance(50) {
                    (p.up.sys_awakeable().map(|h| u32::from(h.handle)), p.port.sys_awakeable().map(|h| h.1))
                } else { let n = prog.word(); (p.up.create_signal_handle(n.clone()).map(u32::from), p.port.create_signal_handle(o(&n))) };
                let su = match &up { Ok(h) => h.to_string(), Err(_) => code(&up, s) };
                p.check("signal handle".into(), su, match q { Ok(h) => h.to_string(), Err(e) => format!("error {}", e.code) });
                if let Ok(h) = up { hs.push((h, None)); }
            }
            23 => {
                *s.ops.entry("ephemeral_get").or_default() += 1;
                let k = prog.word();
                let (up, q) = (p.up.ephemeral_state_get(k.clone()).map(u32::from), p.port.ephemeral_state_get(o(&k)));
                let su = match &up { Ok(h) => h.to_string(), Err(_) => code(&up, s) };
                p.check(format!("ephemeral get {k}"), su, match q { Ok(h) => h.to_string(), Err(e) => format!("error {}", e.code) });
                if let Ok(i) = up { reads.push(i); }
            }
            24 => { take(&mut p, s, hs[prog.below(hs.len())].0); }
            _ => {
                let f = wait_for.take().unwrap_or_else(|| future(prog, &hs, 3));
                let mut open = false;
                for turn in 0..12 {
                    *s.ops.entry("await").or_default() += 1;
                    let up = p.up.do_await(f.clone());
                    let q = p.port.do_await(future_port(&f));
                    let su = match &up {
                        Ok(AwaitResponse::AnyCompleted) => "completed".to_string(), Ok(AwaitResponse::CancelSignalReceived) => "cancelled".into(), Ok(AwaitResponse::ExecuteRun(_)) => "run".into(),
                        Ok(AwaitResponse::WaitingExternalProgress { waiting_input, waiting_run_proposal }) => format!("wait {waiting_input} {waiting_run_proposal}"),
                        Ok(AwaitResponse::EphemeralNotificationReady(_)) => "read".into(), Err(_) => code(&up, s),
                    };
                    // upstream picks any ephemeral notification (the order of a hash map), and so does the contract
                    let other = match &q { Ok(PortAwait::EphemeralNotificationReady(i)) => Some(*i), _ => None };
                    if let (Ok(AwaitResponse::ExecuteRun(h)), Ok(PortAwait::ExecuteRun(i))) = (&up, &q) { choose_run(&mut p.port, (*h).into(), *i); }
                    let sq = match q {
                        Ok(PortAwait::AnyCompleted) => "completed".to_string(), Ok(PortAwait::CancelSignalReceived) => "cancelled".into(), Ok(PortAwait::ExecuteRun(_)) => "run".into(),
                        Ok(PortAwait::WaitingExternalProgress { waiting_input, waiting_run_proposal }) => format!("wait {waiting_input} {waiting_run_proposal}"),
                        Ok(PortAwait::EphemeralNotificationReady(_)) => "read".into(), Err(e) => format!("error {}", e.code),
                    };
                    p.check(format!("await {f:?}"), su, sq);
                    // an ephemeral answer comes before the await is looked at: it does not say that the await is open
                    open |= matches!(up, Ok(AwaitResponse::ExecuteRun(_) | AwaitResponse::WaitingExternalProgress { .. }));
                    match up {
                        Ok(AwaitResponse::ExecuteRun(h)) => running.push(h.into()),
                        Ok(AwaitResponse::EphemeralNotificationReady(i)) => {
                            for i in [u32::from(i), other.unwrap()] {
                                *s.ops.entry("ephemeral_take").or_default() += 1;
                                let (up, q) = (p.up.take_ephemeral_notification(i.into()), p.port.take_ephemeral_notification(i));
                                let su = match up { Ok(v) => v.map(value_up).unwrap_or("None".into()), Err(e) => format!("error {}", e.code()) };
                                p.check(format!("take ephemeral {i}"), su, match q { Ok(v) => v.map(|v| v.show()).unwrap_or("None".into()), Err(e) => format!("error {}", e.code) });
                            }
                        }
                        Ok(AwaitResponse::WaitingExternalProgress { waiting_input, waiting_run_proposal }) => {
                            if waiting_run_proposal || !running.is_empty() && env.chance(50) { if !running.is_empty() { let h = running.remove(env.below(running.len())); propose(&mut p, s, h, env); } else { break; } }
                            else if waiting_input && !p.closed { if turn < 9 { rt.event(env, &mut p, c); } else { p.up.notify_input_closed(); p.port.notify_input_closed(); p.log.push("input closed".into()); p.closed = true; } }
                        }
                        _ => break,
                    }
                    let raw = p.output(s);
                    rt.wrote(raw, c);
                    // the next round of the progress loop in upstream's guide begins with a question about the handle that is awaited
                    let mut asked = vec![];
                    settling(&f, &mut asked);
                    for h in asked { if env.chance(50) { ask(&mut p, s, h, open); } }
                }
                let mut leaves = vec![];
                fn walk(f: &Fut, v: &mut Vec<u32>) { match f { Fut::Single(h) => v.push((*h).into()), Fut::FirstCompleted(x) | Fut::AllCompleted(x) | Fut::FirstSucceededOrAllFailed(x) | Fut::AllSucceededOrFirstFailed(x) | Fut::Unknown(x) => x.iter().for_each(|g| walk(g, v)), _ => unreachable!() } }
                walk(&f, &mut leaves);
                for h in leaves { if prog.chance(70) { take(&mut p, s, h); } }
            }
        }
        let raw = p.output(s);
        rt.wrote(raw, c);
        if p.up.is_ready_to_execute().is_err() { break; }
    }
    s.replayed += (before - p.port.vm.commands.0.len()) as u64;
    if p.up.is_ready_to_execute().is_err() { after(&mut p, s, &hs, env); return; }
    if prog.chance(50) {
        *s.ops.entry("end").or_default() += 1;
        let left = p.port.vm.commands.0.len();
        let (up, q) = (p.up.sys_end(), p.port.sys_end());
        if left > 0 {
            // F2: upstream says 571, the contract 570
            assert_eq!((up.unwrap_err().code(), q.unwrap_err().code), (571, 570));
            *s.fixed.entry("F2: the end while the journal goes on, 571 and 570").or_default() += 1;
            return;
        }
        let su = code(&up, s);
        p.check("end".into(), su, match q { Ok(()) => "ok".into(), Err(e) => format!("error {}", e.code) });
        p.output(s);
        after(&mut p, s, &hs, env);
    } else if prog.chance(30) {
        *s.ops.entry("notify_error").or_default() += 1;
        let pause = prog.chance(30);
        let c = error_code(prog, 512);
        notify_error(&mut p, c, pause);
        p.output(s);
        after(&mut p, s, &hs, env);
    }
    let _ = (reads, keys_known);
}

/// `w`, or if it is another payload, other octets.
fn octets(w: String, other: bool) -> String { if other { format!("{w}, again") } else { w } }

/// The outcome `v`, or another: of a value other octets, and now and then a failure in its place, which every check tells apart.
fn outcome(v: (NonEmptyValue, pc::NonEmptyValue), other: bool, r: &mut Rng) -> (NonEmptyValue, pc::NonEmptyValue) {
    match v.0 {
        NonEmptyValue::Success(b) if other => {
            let w = octets(String::from_utf8(b.to_vec()).unwrap(), true);
            if r.chance(5) { (NonEmptyValue::Failure(TerminalFailure { code: 409, message: w.clone(), metadata: vec![] }), pc::NonEmptyValue::Failure(pm::Failure { code: 409, message: o(&w), metadata: List(vec![]) })) }
            else { (NonEmptyValue::Success(Bytes::from(w.clone())), pc::NonEmptyValue::Success(o(&w))) }
        }
        up => (up, v.1),
    }
}

/// The value that the journal's next command has, if that completes the same signal with another one and no payload is to be checked.
fn unlike(p: &Pair, lax: bool, target: &str, name: &str, v: &NonEmptyValue) -> Option<Bytes> {
    match (p.port.vm.commands.0.front()?.body.as_ref()?, v) {
        (pm::CommandMessage::SendSignal(pm::SendSignalCommandMessage { target_invocation_id, entry_name, signal_id: Some(pm::SignalId::Name(n)), result: Some(pm::NotificationResult::Value(x)) }), NonEmptyValue::Success(b))
            if lax && target_invocation_id.0 == target.as_bytes() && entry_name.0.is_empty() && n.0 == name.as_bytes() && x.0[..] != b[..] => Some(Bytes::from(x.0.clone())),
        _ => None,
    }
}

fn behavior(pause: bool) -> pm::ErrorBehavior { if pause { pm::ErrorBehavior::Pause } else { pm::ErrorBehavior::Retry } }

/// The code of an error of the host's own: mostly `usual`, else one that the machine gives a meaning.
fn error_code(r: &mut Rng, usual: u16) -> u16 { if r.chance(30) { [570, 570, 571, 573, 598, 599][r.below(6)] } else { usual } }

/// `pause`: "Requires service protocol V7 or newer", so an older version refuses it.
fn notify_error(p: &mut Pair, code: u16, pause: bool) {
    p.up.notify_error(Error::new(code, "x").with_should_pause(pause), None);
    p.port.notify_error(port::errors::Error { code, message: o("x"), metadata: List(vec![]), next_retry_delay: None, behavior: behavior(pause) });
}

/// Frames that the runtime may have sent before it knew of the end, and maybe a command among them, which it may not send.
fn late(p: &mut Pair, r: &mut Rng) {
    let mut all = vec![];
    let mut what = vec![];
    for _ in 0..1 + r.below(3) {
        let (name, b) = match r.below(4) {
            0 => ("ack", p.enc.encode(&um::ProposeRunCompletionAckMessage { completion_id: 1 + r.below(3) as u32 })),
            1 => ("ephemeral", p.enc.encode(&um::GetStateEphemeralNotificationMessage { ephemeral_completion_id: 1, result: None })),
            2 if r.chance(30) => ("command", p.enc.encode(&um::ClearAllStateCommandMessage::default())),
            _ => ("signal", p.enc.encode(&um::SignalNotificationMessage { signal_id: Some(um::signal_notification_message::SignalId::Idx(1 + r.below(20) as u32)), result: Some(um::signal_notification_message::Result::Void(Default::default())) })),
        };
        all.extend_from_slice(&b);
        what.push(name);
    }
    p.feed(&format!("late: {}", what.join(", ")), Bytes::from(all));
}

/// The attempt is over, and the program goes on: what each call says then.
fn after(p: &mut Pair, s: &mut Stats, hs: &[(u32, Option<Kind>)], r: &mut Rng) {
    assert!(over(&p.port));
    *s.ops.entry("after the end").or_default() += 1;
    for _ in 0..r.below(8) {
        let h = if hs.is_empty() { 17 } else { hs[r.below(hs.len())].0 };
        let port = |q: Result<(), port::errors::Error>| match q { Ok(()) => "ok".to_string(), Err(e) => format!("error {}", e.code) };
        let t = CancelledTarget { idempotency_key: if r.chance(30) { Some(String::new()) } else { None }, affinity: if r.chance(30) { 1 } else { 0 } };
        let (what, up, q) = match r.below(15) {
            0 => ("end", code(&p.up.sys_end(), s), port(p.port.sys_end())),
            1 => ("propose", String::new(), { propose(p, s, h, r); String::new() }),
            2 => ("await", code(&p.up.do_await(Fut::Single(h.into())), s), port(p.port.do_await(pm::UnresolvedFuture::Single(h)).map(|_| ()))),
            3 => ("take", code(&p.up.take_notification(h.into()), s), port(p.port.take_notification(h).map(|_| ()))),
            4 => ("sleep", code(&p.up.sys_sleep("a".into(), Duration::MAX, None), s), port(p.port.call(Syscall::Sleep { name: o("a"), wake_up_time: Duration::MAX.as_millis() }).map(|_| ()))),
            5 => ("call", code(&p.up.sys_call(t.up(), Bytes::new(), None, PayloadOptions::stable_serialization()), s),
                port(p.port.call(Syscall::Call { target: t.port(), input: o(""), name: None, unstable: false }).map(|_| ()))),
            6 => ("signal handle", code(&p.up.create_signal_handle("a".into()), s), port(p.port.create_signal_handle(o("a")).map(|_| ()))),
            7 => ("ephemeral get", code(&p.up.ephemeral_state_get("a".into()), s), port(p.port.ephemeral_state_get(o("a")).map(|_| ()))),
            8 => ("take ephemeral", code(&p.up.take_ephemeral_notification(1.into()), s), port(p.port.take_ephemeral_notification(1).map(|_| ()))),
            9 => ("input", code(&p.up.sys_input(), s), port(p.port.sys_input().map(|_| ()))),
            10 => ("is completed", p.up.is_completed(h.into()).to_string(), p.port.is_completed(h).to_string()),
            11 => { p.up.notify_input_closed(); p.port.notify_input_closed(); ("input closed", String::new(), String::new()) }
            12 => { late(p, r); ("late frames", String::new(), String::new()) }
            13 => { p.wrong(r); ("a frame that no runtime sends", String::new(), String::new()) }
            _ => ("notify error", String::new(), { let pause = r.chance(30); let c = error_code(r, 513); notify_error(p, c, pause); String::new() }),
        };
        p.check(format!("after the end: {what}"), up, q);
        p.ready();
        p.output(s);
    }
}

/// The target of a call that is refused, for its arguments or for the version.
struct CancelledTarget { idempotency_key: Option<String>, affinity: u32 }
impl CancelledTarget {
    fn up(&self) -> Target {
        Target { service: "a".into(), handler: "b".into(), key: None, idempotency_key: self.idempotency_key.clone(), scope: None, limit_key: None, headers: vec![],
            affinity: if self.affinity == 0 { DeploymentAffinity::None } else { DeploymentAffinity::Preferred } }
    }
    fn port(&self) -> pc::CallTarget {
        pc::CallTarget { service: o("a"), handler: o("b"), key: None, idempotency_key: oo(&self.idempotency_key), scope: None, limit_key: None, affinity: self.affinity, headers: List(vec![]) }
    }
}

/// Upstream picks any run that waits (the order of a hash map), and so does the contract. The port follows upstream's choice.
fn choose_run(e: &mut Endpoint, up: u32, port: u32) {
    use port::run_state::RunStateInner as R;
    e.vm.run_state.0.insert(port, R::ToExecute);
    assert!(matches!(e.vm.run_state.0.get(&up), Some(R::ToExecute)));
    e.vm.run_state.0.insert(up, R::Executing);
}

fn over(e: &Endpoint) -> bool { matches!(e.vm.last_transition, Ok(pv::State::Closed) | Err(_)) }

/// The handles of which each one settles the await of `f` (`settles` in the model): `f` itself, or the children of a race.
fn settling(f: &Fut, v: &mut Vec<u32>) {
    match f { Fut::Single(h) => v.push((*h).into()), Fut::FirstCompleted(x) | Fut::Unknown(x) => x.iter().for_each(|g| settling(g, v)), _ => {} }
}

/// `h` settles the await. If the await is `open`, neither side says that `h` is completed, whatever has arrived.
fn ask(p: &mut Pair, s: &mut Stats, h: u32, open: bool) {
    // F1: while a cancellation is owed, upstream announces results
    if p.port.vm.has_cancel_pending() { *s.left_out.entry("F1: a question while a cancellation is owed").or_default() += 1; return; }
    *s.ops.entry(if open { "ask about an open await" } else { "ask before the await is looked at" }).or_default() += 1;
    let (up, q) = (p.up.is_completed(h.into()), p.port.is_completed(h));
    p.check(format!("is_completed {h} while it is awaited"), up.to_string(), q.to_string());
    assert!(!open || !up, "{h} is completed, and its await is open\n{}", p.log.join("\n"));
}

fn take(p: &mut Pair, s: &mut Stats, h: u32) {
    // F1: while a cancellation is owed, upstream hands out results
    if p.port.vm.has_cancel_pending() { *s.left_out.entry("F1: a result while a cancellation is owed").or_default() += 1; return; }
    *s.ops.entry("take").or_default() += 1;
    let (up, q) = (p.up.is_completed(h.into()), p.port.is_completed(h));
    p.check(format!("is_completed {h}"), up.to_string(), q.to_string());
    let (up, q) = (p.up.take_notification(h.into()), p.port.take_notification(h));
    let su = match up { Ok(v) => v.map(value_up).unwrap_or("None".into()), Err(e) => format!("error {}", e.code()) };
    p.check(format!("take {h}"), su, match q { Ok(v) => v.map(|v| v.show()).unwrap_or("None".into()), Err(e) => format!("error {}", e.code) });
}

fn propose(p: &mut Pair, s: &mut Stats, h: u32, r: &mut Rng) {
    *s.ops.entry("propose").or_default() += 1;
    let w = r.word();
    let (max, pause, interval) = (if r.chance(80) { Some(r.below(5) as u32) } else { None }, r.chance(15), if r.chance(50) { Some(r.below(100) as u64) } else { None });
    let policy = RetryPolicy::FixedDelay { interval: interval.map(Duration::from_millis), max_attempts: max, max_duration: None, on_max_attempts: if pause { OnMaxAttempts::Pause } else { OnMaxAttempts::FailAsTerminal } };
    let meta = r.chance(20);
    let mut paused_mismatch = false;
    let (vu, vp) = match r.below(3) {
        0 => (RunExitResult::Success(Bytes::from(w.clone())), pr::RunExitResult::Success(o(&w))),
        1 => (RunExitResult::TerminalFailure(TerminalFailure { code: 410, message: w.clone(), metadata: if meta { vec![(w.clone(), w.clone())] } else { vec![] } }),
              pr::RunExitResult::TerminalFailure(pm::Failure { code: 410, message: o(&w), metadata: List(if meta { vec![(o(&w), o(&w))] } else { vec![] }) })),
        _ => {
            let d = r.below(3000) as u64;
            // the closure's own error may ask for a pause, in any version, and have any code
            let own = r.chance(20);
            let c = error_code(r, 500);
            paused_mismatch = own && c == 570;
            let e = Error::new(c, w.clone()).with_should_pause(own);
            let e = if meta { e.with_metadata(vec![(w.clone(), w.clone())]) } else { e };
            (RunExitResult::RetryableFailure { attempt_duration: Duration::from_millis(d), error: e },
             pr::RunExitResult::RetryableFailure { attempt_duration: d, error: port::errors::Error { code: c, message: o(&w), metadata: List(if meta { vec![(o(&w), o(&w))] } else { vec![] }), next_retry_delay: None, behavior: behavior(own) } })
        }
    };
    let up = p.up.propose_run_completion(h.into(), vu, policy);
    let q = p.port.propose_run_completion(h, vp, &Policy { max, pause, interval });
    // before version 7 such an error keeps its pause; from then on the options decide
    if paused_mismatch && p.ver < 7 && matches!(&up, Err(e) if e.code() == 570) { *s.ops.entry("a closure's 570 that asks for a pause, before version 7").or_default() += 1; }
    let su = code(&up, s);
    p.check(format!("propose {h} {w} max {max:?} pause {pause}"), su, match q { Ok(()) => "ok".into(), Err(e) => format!("error {}", e.code) });
}

fn main() {
    let n: u64 = std::env::var("RUNS").ok().map_or(60_000, |s| s.parse().unwrap());
    let seed: u64 = std::env::var("SEED").ok().map_or(1, |s| s.parse().unwrap());
    let mut s = Stats::default();
    std::panic::set_hook(Box::new(|i| eprintln!("{i}")));
    for i in 0..n {
        let mut env = Rng(seed.wrapping_mul(1_000_003).wrapping_add(i));
        let c = Config::random(&mut env);
        let state = (0..env.below(4)).map(|j| (["a", "b", "c", "dd"][j].to_string(), env.word())).collect();
        let input = Encoder::new(c.ver).encode(&um::InputCommandMessage { value: Some(Bytes::from_static(b"in").into()), ..Default::default() });
        let mut rt = Runtime { journal: vec![input], open: vec![], runs: BTreeMap::new(), reads: vec![], state, partial: env.chance(50), next_signal: 0 };
        let prog = env.next();
        s.runs += 1;
        for k in 0..1 + env.below(4) {
            // the same program again, or one that changed
            let changed = k > 0 && env.chance(25);
            if k > 0 { s.replays += 1; }
            if changed { s.changed += 1; }
            let turn = (env.next(), if changed { env.below(20) } else { usize::MAX });
            let stop = if env.chance(12) { env.below(12) } else { usize::MAX };
            let mut pr = Rng(prog);
            if std::env::var("TRACE").is_ok() { eprintln!("run {i} attempt {k}"); }
            attempt(&c, &mut rt, &mut pr, &mut env, &mut s, turn, stop);
        }
    }
    println!("{} invocations, {} replays ({} by a changed program), {} commands replayed, {} messages written: all the same", s.runs, s.replays, s.changed, s.replayed, s.outputs);
    println!("calls: {:?}", s.ops);
    println!("errors, on both sides: {:?}", s.errors);
    println!("the port's fixes, as expected: {:?}", s.fixed);
    println!("left out: {:?}", s.left_out);
}
