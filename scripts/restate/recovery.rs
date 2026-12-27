//! Recovery-path witnesses: unmodified sdk-shared-core against scripted runtime streams, independent of the Verus port.
//! Each prints what upstream does. `--expect-fixed F1` is for a commit that has the fix of upstream's pull request 134, `--expect-fixed F7` for one that
//! has that of 136.
use bytes::Bytes;
use restate_sdk_shared_core::service_protocol::{messages::*, Decoder, Encoder, MessageType};
use restate_sdk_shared_core::*;
use restate_sdk_shared_core::{DeploymentAffinity, Value};
use restate_sdk_shared_core_8_1 as old;
use std::panic::{self, AssertUnwindSafe};

pub const V: Version = Version::V7;

/// What one attempt wrote: message types, and the code of an ErrorMessage.
#[derive(Debug, Clone, PartialEq)]
pub enum Out { Msg(MessageType), Error(u32) }

pub struct Attempt { pub vm: CoreVM, enc: Encoder, dec: Decoder }

impl Attempt {
    pub fn blank(v: Version) -> Self { Self::with(v, VMOptions::default()) }
    fn with(v: Version, options: VMOptions) -> Self {
        let vm = CoreVM::new(vec![("content-type".to_owned(), v.to_string())], options).unwrap();
        Attempt { vm, enc: Encoder::new(v), dec: Decoder::new(v) }
    }
    pub fn new(known: u32) -> Self { Self::at(V, known) }
    pub fn at(v: Version, known: u32) -> Self { Self::blank(v).begin(known) }
    fn begin(self, known: u32) -> Self {
        let mut a = self;
        a.feed(StartMessage { id: Bytes::from_static(b"inv"), debug_id: "inv".into(), known_entries: known, partial_state: true, ..Default::default() });
        a.feed(InputCommandMessage { value: Some(Bytes::from_static(b"in").into()), ..Default::default() });
        a
    }
    pub fn feed<M: RestateEncodableMessage>(&mut self, m: M) { self.vm.notify_input(self.enc.encode(&m)); }
    pub fn out(&mut self) -> Vec<Out> {
        let b = self.vm.take_output();
        self.dec.push(b);
        let mut r = vec![];
        while let Some(m) = self.dec.consume_next().unwrap() {
            r.push(match m.ty() { MessageType::Error => Out::Error(m.decode_to::<ErrorMessage>(0).unwrap().code), t => Out::Msg(t) });
        }
        r
    }
    pub fn call(&mut self) -> CallHandle {
        let t = Target { service: "S".into(), handler: "h".into(), key: None, idempotency_key: None, scope: None, limit_key: None,
            headers: vec![], affinity: DeploymentAffinity::None };
        self.vm.sys_call(t, Bytes::new(), None, PayloadOptions::default()).unwrap()
    }
    pub fn sleep(&mut self) -> NotificationHandle { self.vm.sys_sleep("t".into(), std::time::Duration::from_secs(1), None).unwrap() }
}

#[derive(Debug, PartialEq)]
pub enum Turn { Value(Value), Cancelled, Waiting, Failed(u16) }

/// One turn of the documented progress loop (docs/sdk-integration.md, section 5) for one handle.
pub fn turn(vm: &mut CoreVM, h: NotificationHandle) -> Turn {
    loop {
        if vm.is_completed(h) {
            if let Some(v) = vm.take_notification(h).unwrap() { return Turn::Value(v); }
        }
        match vm.do_await(UnresolvedFuture::Single(h)) {
            Ok(AwaitResponse::AnyCompleted) => {}
            Ok(AwaitResponse::CancelSignalReceived) => return Turn::Cancelled,
            Ok(_) => return Turn::Waiting,
            Err(e) => return Turn::Failed(e.code()),
        }
    }
}

pub fn cancel() -> SignalNotificationMessage {
    SignalNotificationMessage { signal_id: Some(signal_notification_message::SignalId::Idx(1)),
        result: Some(signal_notification_message::Result::Void(Default::default())) }
}
pub fn slept(id: u32) -> SleepCompletionNotificationMessage {
    SleepCompletionNotificationMessage { completion_id: id, void: Some(Default::default()) }
}
fn invocation_id(id: u32) -> CallInvocationIdCompletionNotificationMessage {
    CallInvocationIdCompletionNotificationMessage { completion_id: id, invocation_id: "child".into() }
}

/// F1 (upstream #132). A cancel signal arrives while the invocation id of a call is outstanding, then the timer the
/// program waits for. Returns what the live run and two replays of its journal tell the program.
fn cancel_while_id_pending() -> (Turn, Turn, Turn) {
    let mut live = Attempt::new(1);
    live.vm.sys_input().unwrap();
    live.call();
    let h = live.sleep();
    assert_eq!(turn(&mut live.vm, h), Turn::Waiting);
    live.feed(cancel());
    live.feed(slept(3));
    let mut seen = turn(&mut live.vm, h);
    if seen == Turn::Waiting { seen = turn(&mut live.vm, h); }
    if seen == Turn::Waiting { live.feed(invocation_id(1)); seen = turn(&mut live.vm, h); }
    let wrote_set = matches!(seen, Turn::Value(_));
    if wrote_set { live.vm.sys_state_set("k".into(), Bytes::from_static(b"v"), None, PayloadOptions::default()).unwrap(); }
    // The journal the runtime holds: input, call, sleep, cancel, timer, and what the live run wrote next.
    let replay = |with_id: bool| {
        let mut r = Attempt::new(6 + with_id as u32);
        r.feed(CallCommandMessage { service_name: "S".into(), handler_name: "h".into(), invocation_id_notification_idx: 1, result_completion_id: 2, ..Default::default() });
        r.feed(SleepCommandMessage { wake_up_time: 1000, result_completion_id: 3, name: "t".into() });
        r.feed(cancel());
        r.feed(slept(3));
        r.feed(SetStateCommandMessage { key: Bytes::from_static(b"k"), value: Some(Bytes::from_static(b"v").into()), name: "".into() });
        if with_id { r.feed(invocation_id(1)); }
        r.vm.sys_input().unwrap();
        r.call();
        let h = r.sleep();
        let t = turn(&mut r.vm, h);
        println!("    replay (invocation id {}): {t:?}, wrote {:?}", if with_id { "in the journal" } else { "still out" }, r.out());
        t
    };
    println!("  F1 live: {seen:?}");
    (seen, replay(false), replay(true))
}

/// F2. The program ends while the journal still holds a command it did not issue: its code changed.
fn end_before_the_journal() -> (u16, Vec<Out>) {
    let mut r = Attempt::new(2);
    r.feed(SleepCommandMessage { wake_up_time: 1000, result_completion_id: 1, name: "t".into() });
    r.vm.sys_input().unwrap();
    let e = r.vm.sys_end().unwrap_err();
    let out = r.out();
    println!("  F2 sys_end with a command left to replay: {} {out:?}", e.code());
    (e.code(), out)
}

/// P7. The other ways a replay can diverge, for comparison with F2: each ends with 570.
fn other_divergences() {
    let journal = |ty: bool| {
        let mut r = Attempt::new(2);
        if ty { r.feed(ClearAllStateCommandMessage::default()); } else { r.feed(SleepCommandMessage { wake_up_time: 1, result_completion_id: 1, name: "other".into() }); }
        r.vm.sys_input().unwrap();
        r
    };
    for ty in [true, false] {
        let mut r = journal(ty);
        let e = r.vm.sys_sleep("t".into(), std::time::Duration::from_secs(1), None).unwrap_err();
        assert_eq!((e.code(), r.out()), (570, vec![Out::Error(570)]));
    }
    let mut r = Attempt::new(3);
    r.feed(SleepCommandMessage { wake_up_time: 1, result_completion_id: 1, name: "t".into() });
    r.feed(ClearAllStateCommandMessage::default());
    r.vm.sys_input().unwrap();
    let h = r.sleep();
    assert_eq!(turn(&mut r.vm, h), Turn::Failed(570));
    assert_eq!(r.out(), vec![Out::Error(570)]);
    println!("  P7 another type, another header, an added await: 570, nothing else written");
}

const VOID_ID: &str = "Expecting an invocation id here, but got Void";

/// Catch only the turn under test. Check the panic text so an unrelated panic cannot pass.
fn expect_panic(label: &str, a: &mut Attempt, h: NotificationHandle, expected: &str) {
    // This binary runs the streams one at a time. Keep the expected panic out of the error log.
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let result = panic::catch_unwind(AssertUnwindSafe(|| turn(&mut a.vm, h)));
    panic::set_hook(hook);
    let payload = result.expect_err(label);
    let message = payload.downcast_ref::<&str>().copied()
        .or_else(|| payload.downcast_ref::<String>().map(String::as_str));
    assert_eq!(message, Some(expected), "{label}");
    println!("  {label} caught panic: {expected}");
}

/// F3. A timer completion uses the completion id reserved for the child's invocation id.
fn wrong_invocation_id() {
    let mut a = Attempt::new(1);
    a.vm.sys_input().unwrap();
    let c = a.call();
    a.feed(slept(1));
    expect_panic("F3 take_notification", &mut a, c.invocation_id_notification_handle, VOID_ID);

    let mut a = Attempt::new(1);
    a.vm.sys_input().unwrap();
    a.call();
    let h = a.sleep();
    a.feed(cancel());
    a.feed(slept(1));
    expect_panic("F3 do_await during cancellation", &mut a, h,
        "Unexpected variant! If the id handle is completed, it must be an invocation id handle!");
}

/// F4. A second start discards the queued timer completion but leaves a tracked child behind.
fn second_start() {
    let mut a = Attempt::new(1);
    a.vm.sys_input().unwrap();
    let h = a.sleep();
    a.feed(slept(1));
    assert_eq!(a.vm.state(), State::Processing);
    assert_eq!(a.out(), vec![Out::Msg(MessageType::SleepCommand)]);
    a.feed(start(1));
    assert_eq!(a.vm.state(), State::WaitingPreFlight);
    assert!(a.out().is_empty());
    a.feed(InputCommandMessage::default());
    assert_eq!(a.vm.state(), State::Replaying);
    let seen = turn(&mut a.vm, h);
    println!("  F4 second start: Processing -> WaitingPreFlight, then Replaying after input, fired timer: {seen:?}");
    assert_eq!(seen, Turn::Failed(570));

    let mut a = Attempt::new(1);
    a.vm.sys_input().unwrap();
    let child = a.call();
    a.feed(start(1));
    a.feed(InputCommandMessage::default());
    a.vm.sys_input().unwrap();
    let h = a.sleep();
    assert_eq!(h, child.invocation_id_notification_handle);
    a.sleep();
    a.feed(slept(3));
    a.feed(cancel());
    expect_panic("F4 timer after a second start with a tracked child", &mut a, h, VOID_ID);
}

/// F5. A second completion for one id arrives before the first is taken, and replaces it. The live run awaits after each
/// notification: once the second (a success) has replaced the first (a failure), the wait ends. The replay looks at all
/// in one go, has already set the failed branch aside, and waits for the timer too. Returns whether the timer has
/// completed when the await returns.
fn two_completions() -> (bool, bool) {
    let failed = || CallCompletionNotificationMessage { completion_id: 2,
        result: Some(call_completion_notification_message::Result::Failure(Failure { code: 500, message: "no".into(), ..Default::default() })) };
    let done = || CallCompletionNotificationMessage { completion_id: 2,
        result: Some(call_completion_notification_message::Result::Value(Bytes::from_static(b"yes").into())) };
    let any = |a: NotificationHandle, b: NotificationHandle| UnresolvedFuture::FirstSucceededOrAllFailed(vec![UnresolvedFuture::Single(a), UnresolvedFuture::Single(b)]);
    let mut live = Attempt::new(1);
    live.vm.sys_input().unwrap();
    let (c, t) = (live.call().call_notification_handle, live.sleep());
    for m in [failed(), done()] {
        live.feed(m);
        assert!(matches!(live.vm.do_await(any(c, t)), Ok(AwaitResponse::WaitingExternalProgress { .. })));
    }
    live.feed(invocation_id(1));
    assert_eq!(live.vm.do_await(any(c, t)).unwrap(), AwaitResponse::AnyCompleted);
    let first = live.vm.is_completed(t);
    let mut r = Attempt::new(8);
    r.feed(CallCommandMessage { service_name: "S".into(), handler_name: "h".into(), invocation_id_notification_idx: 1, result_completion_id: 2, ..Default::default() });
    r.feed(SleepCommandMessage { wake_up_time: 1000, result_completion_id: 3, name: "t".into() });
    r.feed(failed());
    r.feed(done());
    r.feed(invocation_id(1));
    r.feed(slept(3));
    r.feed(ClearAllStateCommandMessage::default());
    r.vm.sys_input().unwrap();
    let (c, t) = (r.call().call_notification_handle, r.sleep());
    assert_eq!(r.vm.do_await(any(c, t)).unwrap(), AwaitResponse::AnyCompleted);
    let second = r.vm.is_completed(t);
    println!("  F5 timer completed when the await returns: live {first}, replay {second}");
    (first, second)
}

/// F6. The keys the program sees after it cleared one.
fn keys_after_clear() -> Value {
    let mut a = Attempt::blank(V);
    let entry = |k: &'static str| start_message::StateEntry { key: Bytes::from_static(k.as_bytes()), value: Bytes::from_static(b"v") };
    a.feed(StartMessage { id: Bytes::from_static(b"inv"), debug_id: "inv".into(), known_entries: 1, partial_state: false, state_map: vec![entry("a"), entry("b")], ..Default::default() });
    a.feed(InputCommandMessage { value: Some(Bytes::from_static(b"in").into()), ..Default::default() });
    a.vm.sys_input().unwrap();
    a.vm.sys_state_clear("a".into(), None).unwrap();
    let h = a.vm.sys_state_get_keys(None).unwrap();
    let v = a.vm.take_notification(h).unwrap().unwrap();
    println!("  F6 keys a, b; a is cleared; the program then sees {v:?}");
    v
}

/// F7 (upstream pull request 136). A program whose payloads are other octets each time that it runs, because its codec encrypts them for example. With
/// the payload checks off, its replay passes over every value but that of a signal. Returns the codes of a replay that brings another value: of a state,
/// an awakeable, a promise, the output and a signal.
fn other_payloads(checked: bool) -> [u16; 5] {
    let options = || VMOptions { non_determinism_checks: if checked { NonDeterministicChecksOption::Enabled } else { NonDeterministicChecksOption::PayloadChecksDisabled }, ..VMOptions::default() };
    let issue = |a: &mut Attempt, which: usize, octets: &'static [u8]| {
        let (octets, options) = (Bytes::from_static(octets), PayloadOptions::default());
        a.vm.sys_input().unwrap();
        match which {
            0 => a.vm.sys_state_set("k".into(), octets, None, options),
            1 => a.vm.sys_complete_awakeable("sign_1".into(), NonEmptyValue::Success(octets), options),
            2 => a.vm.sys_complete_promise("k".into(), NonEmptyValue::Success(octets), options).map(|_| ()),
            3 => a.vm.sys_write_output(NonEmptyValue::Success(octets), options),
            _ => a.vm.sys_complete_signal("other".into(), "s".into(), NonEmptyValue::Success(octets)),
        }
    };
    let codes = [0, 1, 2, 3, 4].map(|which| {
        let mut live = Attempt::with(V, options()).begin(1);
        issue(&mut live, which, b"123").unwrap();
        // what it wrote is what the journal has
        let wrote = live.vm.take_output();
        for (octets, same) in [(b"123", true), (b"456", false)] {
            let mut again = Attempt::with(V, options()).begin(2);
            again.vm.notify_input(wrote.clone());
            let r = issue(&mut again, which, octets);
            let code = r.map_or_else(|e| e.code(), |_| 0);
            assert_eq!(again.out(), if code == 0 { vec![] } else { vec![Out::Error(code as u32)] });
            if same { assert_eq!(code, 0); } else { return code; }
        }
        unreachable!()
    });
    println!("  F7 payload checks {}: another value of a state, an awakeable, a promise, the output, a signal: {codes:?}", if checked { "on " } else { "off" });
    codes
}

/// Upstream #99 on the unmodified release 8.1.0: two deliveries of one named signal before the first is taken.
fn named_signal_twice() -> (Option<old::Value>, Option<old::Value>) {
    use old::VM as _;
    let named = |v: &'static str| SignalNotificationMessage { signal_id: Some(signal_notification_message::SignalId::Name("s".into())),
        result: Some(signal_notification_message::Result::Value(Bytes::from_static(v.as_bytes()).into())) };
    let mut vm = old::CoreVM::new(vec![("content-type".to_owned(), V.to_string())], old::VMOptions::default()).unwrap();
    let enc = Encoder::new(V);
    vm.notify_input(enc.encode(&StartMessage { id: Bytes::from_static(b"inv"), debug_id: "inv".into(), known_entries: 1, partial_state: true, ..Default::default() }));
    vm.notify_input(enc.encode(&InputCommandMessage { value: Some(Bytes::from_static(b"in").into()), ..Default::default() }));
    vm.sys_input().unwrap();
    let (a, b) = (vm.create_signal_handle("s".into()).unwrap(), vm.create_signal_handle("s".into()).unwrap());
    let t = vm.sys_sleep("t".into(), std::time::Duration::from_secs(1), None).unwrap();
    vm.notify_input(enc.encode(&named("1")));
    vm.notify_input(enc.encode(&named("2")));
    vm.notify_input(enc.encode(&slept(1)));
    vm.do_await(old::UnresolvedFuture::Single(t)).unwrap();
    let r = (vm.take_notification(a).unwrap(), vm.take_notification(b).unwrap());
    println!("  #99 (8.1.0) signal s delivered with 1, then 2; its two handles give {r:?}");
    r
}

fn start(known: u32) -> StartMessage {
    StartMessage { id: Bytes::from_static(b"inv"), debug_id: "inv".into(), known_entries: known, partial_state: true, ..Default::default() }
}
fn run_command() -> RunCommandMessage { RunCommandMessage { result_completion_id: 1, name: "r".into() } }
fn ran(v: &'static str) -> RunCompletionNotificationMessage {
    RunCompletionNotificationMessage { completion_id: 1, result: Some(run_completion_notification_message::Result::Value(Bytes::from_static(v.as_bytes()).into())) }
}

/// P1. The journal does not arrive as announced.
fn broken_journal() {
    let mut r = Attempt::new(2);
    r.vm.notify_input_closed();
    assert_eq!(r.out(), vec![Out::Error(571)], "the input closes inside the journal");
    let mut r = Attempt::blank(V);
    r.vm.notify_input_closed();
    assert_eq!(r.out(), vec![Out::Error(571)], "the input closes before the start");
    let mut r = Attempt::blank(V);
    r.feed(slept(1));
    assert_eq!(r.out(), vec![Out::Error(571)], "a notification before the start");
    let mut r = Attempt::blank(V);
    r.feed(start(0));
    assert_eq!(r.out(), vec![Out::Error(500)], "a journal without an input");
    let mut r = Attempt::blank(V);
    r.feed(StartMessage { state_map: vec![start_message::StateEntry { key: Bytes::from_static(&[0xff]), value: Bytes::new() }], ..start(1) });
    assert_eq!(r.out(), vec![Out::Error(500)], "a state key that is no text");
    let mut r = Attempt::new(1);
    r.feed(run_command());
    assert_eq!(r.out(), vec![Out::Error(571)], "a command after the journal");
    let mut r = Attempt::new(1);
    r.feed(SleepCompletionNotificationMessage { completion_id: 1, void: None });
    let none = r.out();
    println!("  P1 an incomplete or malformed journal: 571, or 500; a completion without a result: {none:?}");
    assert_eq!(none, vec![Out::Error(500)]);
}

/// P2. The program suspends, and the next attempt goes on from the journal.
fn suspend_and_resume() {
    let mut a = Attempt::new(1);
    a.vm.sys_input().unwrap();
    let h = a.sleep();
    assert_eq!(turn(&mut a.vm, h), Turn::Waiting);
    a.vm.notify_input_closed();
    assert_eq!(turn(&mut a.vm, h), Turn::Failed(599));
    assert_eq!(a.out(), vec![Out::Msg(MessageType::SleepCommand), Out::Msg(MessageType::AwaitingOn), Out::Msg(MessageType::Suspension)]);
    a.feed(slept(1));
    assert_eq!(a.out(), vec![], "what comes after the end is ignored");
    let mut r = Attempt::new(3);
    r.feed(SleepCommandMessage { wake_up_time: 7, result_completion_id: 1, name: "t".into() });
    r.feed(slept(1));
    r.vm.sys_input().unwrap();
    let h = r.sleep();
    assert_eq!(turn(&mut r.vm, h), Turn::Value(Value::Void));
    r.vm.sys_end().unwrap();
    assert_eq!(r.out(), vec![Out::Msg(MessageType::End)]);
    println!("  P2 suspended with the input closed; the next attempt reads the timer from the journal and writes nothing twice");
}

/// P3. A run whose closure fails: the attempt ends and the closure runs again, or the failure is proposed; the ack stands for the
/// value, and the completion in the journal for the ack.
fn runs() {
    let begin = |known: u32| { let mut a = Attempt::new(known); if known > 1 { a.feed(run_command()); } a };
    let retryable = || RunExitResult::RetryableFailure { attempt_duration: std::time::Duration::from_millis(1), error: Error::new(500u16, "again") };
    let mut a = begin(1);
    a.vm.sys_input().unwrap();
    let h = a.vm.sys_run("r".into()).unwrap();
    assert!(!h.replayed);
    assert_eq!(a.vm.do_await(UnresolvedFuture::Single(h.handle)).unwrap(), AwaitResponse::ExecuteRun(h.handle));
    a.vm.propose_run_completion(h.handle, retryable(), RetryPolicy::Infinite).unwrap_err();
    assert_eq!(a.out(), vec![Out::Msg(MessageType::RunCommand), Out::Error(500)]);
    // the journal has the command and no result
    let mut b = begin(2);
    b.vm.sys_input().unwrap();
    let h = b.vm.sys_run("r".into()).unwrap();
    assert!(!h.replayed);
    assert_eq!(b.vm.do_await(UnresolvedFuture::Single(h.handle)).unwrap(), AwaitResponse::ExecuteRun(h.handle));
    b.vm.propose_run_completion(h.handle, retryable(), RetryPolicy::None).unwrap();
    assert_eq!(b.out(), vec![Out::Msg(MessageType::ProposeRunCompletion)], "the last failure is the result");
    assert_eq!(turn(&mut b.vm, h.handle), Turn::Waiting);
    b.feed(ProposeRunCompletionAckMessage { completion_id: 1 });
    assert!(matches!(turn(&mut b.vm, h.handle), Turn::Value(Value::Failure(_))));
    b.feed(ProposeRunCompletionAckMessage { completion_id: 1 });
    assert_eq!(b.out().last(), Some(&Out::Error(571)), "a second ack");
    // the journal has the result
    let mut c = Attempt::new(3);
    c.feed(run_command());
    c.feed(ran("v"));
    c.vm.sys_input().unwrap();
    let h = c.vm.sys_run("r".into()).unwrap();
    assert!(h.replayed);
    assert_eq!(turn(&mut c.vm, h.handle), Turn::Value(Value::Success(Bytes::from_static(b"v"))));
    assert_eq!(c.out(), vec![]);
    println!("  P3 a failed closure ends the attempt, or its last failure is proposed; it runs again only without a result; an ack of nothing: 571");
}

/// P4. The host ends the attempt, or calls after its end.
fn after_the_end() {
    let mut a = Attempt::new(1);
    a.vm.sys_input().unwrap();
    a.vm.notify_error(Error::new(503u16, "host"), None);
    a.vm.notify_error(Error::new(504u16, "again"), None);
    let e = a.vm.sys_sleep("t".into(), std::time::Duration::from_secs(1), None).unwrap_err();
    assert_eq!((a.out(), e.code()), (vec![Out::Error(503)], 503));
    let mut a = Attempt::new(1);
    a.vm.sys_input().unwrap();
    a.vm.sys_end().unwrap();
    a.vm.sys_end().unwrap();
    let e = a.vm.sys_sleep("t".into(), std::time::Duration::from_secs(1), None).unwrap_err();
    println!("  P4 the first error is the only one written; a call after the end: {}", e.code());
    assert_eq!(a.out(), vec![Out::Msg(MessageType::End)]);
}

/// P5. Arguments that are refused.
fn refused_arguments() {
    let empty = |f: fn(&mut Target)| {
        let mut t = Target { service: "S".into(), handler: "h".into(), key: None, idempotency_key: None, scope: None, limit_key: None, headers: vec![], affinity: DeploymentAffinity::None };
        f(&mut t);
        let mut a = Attempt::new(1);
        a.vm.sys_input().unwrap();
        let e = a.vm.sys_call(t, Bytes::new(), None, PayloadOptions::default()).unwrap_err();
        assert_eq!(a.out(), vec![Out::Error(e.code() as u32)]);
        e.code()
    };
    let codes = [empty(|t| t.idempotency_key = Some("".into())), empty(|t| t.scope = Some("".into())), empty(|t| t.limit_key = Some("".into()))];
    // an ephemeral read needs version 8
    let mut a = Attempt::new(1);
    a.vm.sys_input().unwrap();
    let e = a.vm.ephemeral_state_get("k".into()).unwrap_err();
    assert_eq!(a.out(), vec![Out::Error(e.code() as u32)]);
    println!("  P5 a feature of a later version: {}", e.code());
    println!("  P5 an empty idempotency key, scope or limit key: {codes:?}");
    assert!(codes.iter().all(|c| *c != 570));
}

/// P6. Ephemeral reads.
fn ephemeral_reads() {
    let mut a = Attempt::at(Version::V8, 1);
    a.vm.sys_input().unwrap();
    a.vm.notify_input_closed();
    let e = a.vm.ephemeral_state_get("k".into()).unwrap_err();
    assert_eq!((e.code(), a.out()), (500, vec![Out::Error(500)]));
    let mut a = Attempt::at(Version::V8, 1);
    a.vm.sys_input().unwrap();
    a.vm.ephemeral_state_get("k".into()).unwrap();
    a.vm.notify_input_closed();
    let e = a.vm.do_await(UnresolvedFuture::FirstCompleted(vec![])).unwrap_err();
    assert_eq!((e.code(), a.out().last()), (500, Some(&Out::Error(500))));
    let mut a = Attempt::at(Version::V8, 2);
    a.feed(run_command());
    a.vm.sys_input().unwrap();
    let e = a.vm.ephemeral_state_get("k".into()).unwrap_err();
    assert_eq!((e.code(), a.out()), (570, vec![Out::Error(570)]));
    println!("  P6 a read with the input closed: 500; during a replay: 570");
    let mut a = Attempt::at(Version::V8, 2);
    a.feed(run_command());
    a.vm.sys_input().unwrap();
    let e = a.vm.take_ephemeral_notification(1.into()).unwrap_err();
    assert_eq!((e.code(), a.out()), (571, vec![Out::Error(571)]));
    let mut a = Attempt::at(Version::V8, 2);
    a.feed(run_command());
    let answer = || GetStateEphemeralNotificationMessage { ephemeral_completion_id: 1, result: Some(get_state_ephemeral_notification_message::Result::Void(Default::default())) };
    a.feed(answer());
    assert_eq!(a.out(), vec![Out::Error(571)]);
    println!("  P6 an answer that arrives, or is taken, during a replay: 571");
    // One program that keeps to its awaits, live and then replayed, unchanged, at the journal it wrote.
    let set = || SetStateCommandMessage { key: Bytes::from_static(b"x"), value: Some(Bytes::from_static(b"v").into()), name: "".into() };
    let program = |a: &mut Attempt| -> Result<(), Error> {
        a.vm.sys_input()?;
        a.vm.ephemeral_state_get("k".into())?;
        a.vm.sys_state_set("x".into(), Bytes::from_static(b"v"), None, PayloadOptions::default())
    };
    let mut live = Attempt::at(Version::V8, 1);
    program(&mut live).unwrap();
    assert_eq!(live.out(), vec![Out::Msg(MessageType::GetStateEphemeralCommand), Out::Msg(MessageType::SetStateCommand)]);
    let mut again = Attempt::at(Version::V8, 2);
    again.feed(set());
    assert_eq!(program(&mut again).unwrap_err().code(), 570);
    assert_eq!(again.out(), vec![Out::Error(570)]);
    // The read in the closure of a run, as the documents ask. The closure is executed only once the journal has no command left.
    let program = |a: &mut Attempt| {
        a.vm.sys_input().unwrap();
        let h = a.vm.sys_run("r".into()).unwrap().handle;
        let mut read = false;
        if a.vm.do_await(UnresolvedFuture::Single(h)).unwrap() == AwaitResponse::ExecuteRun(h) {
            let id = a.vm.ephemeral_state_get("k".into()).unwrap();
            a.feed(answer());
            assert_eq!(a.vm.do_await(UnresolvedFuture::Single(h)).unwrap(), AwaitResponse::EphemeralNotificationReady(id));
            read = a.vm.take_ephemeral_notification(id).unwrap() == Some(Value::Void);
            a.vm.propose_run_completion(h, RunExitResult::Success(Bytes::from_static(b"v")), RetryPolicy::None).unwrap();
            a.feed(ProposeRunCompletionAckMessage { completion_id: 1 });
        }
        assert_eq!(turn(&mut a.vm, h), Turn::Value(Value::Success(Bytes::from_static(b"v"))));
        a.vm.sys_state_set("x".into(), Bytes::from_static(b"v"), None, PayloadOptions::default()).unwrap();
        a.vm.sys_end().unwrap();
        (read, a.out())
    };
    let (read, wrote) = program(&mut Attempt::at(Version::V8, 1));
    assert!(read && wrote.contains(&Out::Msg(MessageType::RunCommand)) && wrote.contains(&Out::Msg(MessageType::SetStateCommand)));
    let mut again = Attempt::at(Version::V8, 2);
    again.feed(run_command());
    assert!(program(&mut again).0, "no result in the journal: the closure runs again");
    let mut again = Attempt::at(Version::V8, 4);
    again.feed(run_command());
    again.feed(ran("v"));
    again.feed(set());
    assert_eq!(program(&mut again), (false, vec![Out::Msg(MessageType::End)]));
    println!("  P6 a program that reads and then sets state, replayed unchanged: 570; with the read in a run's closure it is replayed to its end");
}

/// P8. Calls in the wrong state.
fn out_of_place() {
    let mut codes = vec![];
    let mut a = Attempt::blank(V);
    codes.push(a.vm.sys_sleep("t".into(), std::time::Duration::from_secs(1), None).unwrap_err().code() as u32);
    assert_eq!(a.out(), vec![Out::Error(codes[0])], "a call before the journal has come");
    let mut a = Attempt::new(2);
    codes.push(a.vm.do_await(UnresolvedFuture::FirstCompleted(vec![])).unwrap_err().code() as u32);
    assert_eq!(a.out(), vec![Out::Error(codes[1])], "an await inside the journal");
    let mut a = Attempt::new(1);
    a.vm.sys_input().unwrap();
    codes.push(a.vm.sys_input().unwrap_err().code() as u32);
    assert_eq!(a.out(), vec![Out::Error(codes[2])], "a second sys_input");
    println!("  P8 a call before the journal has come, an await inside it, a second sys_input: {codes:?}");
    assert_eq!(codes, vec![571; 3]);
}

/// P9. A program that goes on past an await that has not settled. Unchanged, and replayed at the journal it wrote, it ends with 570 at the
/// await: upstream takes it that no program does this (the comment at this error in `transitions/async_results.rs`).
fn goes_past_an_await() {
    for run in [false, true] {
        let program = |a: &mut Attempt| {
            a.vm.sys_input().unwrap();
            let h = if run { a.vm.sys_run("r".into()).unwrap().handle } else { a.sleep() };
            let r = a.vm.do_await(UnresolvedFuture::Single(h));
            if r.is_ok() { a.vm.sys_state_set("k".into(), Bytes::from_static(b"v"), None, PayloadOptions::default()).unwrap(); }
            r
        };
        let mut live = Attempt::new(1);
        let r = program(&mut live).unwrap();
        assert!(if run { matches!(r, AwaitResponse::ExecuteRun(_)) } else { matches!(r, AwaitResponse::WaitingExternalProgress { .. }) });
        let mut again = Attempt::new(3);
        if run { again.feed(run_command()); } else { again.feed(SleepCommandMessage { wake_up_time: 7, result_completion_id: 1, name: "t".into() }); }
        again.feed(SetStateCommandMessage { key: Bytes::from_static(b"k"), value: Some(Bytes::from_static(b"v").into()), name: "".into() });
        assert_eq!(program(&mut again).unwrap_err().code(), 570);
        assert_eq!(again.out(), vec![Out::Error(570)]);
    }
    println!("  P9 a program that goes on past an open await, replayed unchanged: 570");
}

/// P10. Two handles are awaited together, and the program asks about one of them while it waits (`is_completed` is allowed at any time). What it is
/// told says which result had arrived by then. The journal does not hold that, so a replay tells it something else.
fn asks_about_a_part() {
    let awaits = |a: &mut Attempt, x, y| {
        let r = a.vm.do_await(UnresolvedFuture::AllCompleted(vec![UnresolvedFuture::Single(x), UnresolvedFuture::Single(y)])).unwrap();
        (matches!(r, AwaitResponse::AnyCompleted), a.vm.is_completed(x), a.vm.is_completed(y))
    };
    let mut live = Attempt::new(1);
    live.vm.sys_input().unwrap();
    let (x, y) = (live.sleep(), live.sleep());
    live.feed(slept(1));
    assert_eq!(awaits(&mut live, x, y), (false, true, false));
    live.feed(slept(2));
    let mut again = Attempt::new(3);
    for i in [1, 2] { again.feed(SleepCommandMessage { wake_up_time: 7, result_completion_id: i, name: "t".into() }); }
    again.feed(slept(1));
    again.feed(slept(2));
    again.vm.sys_input().unwrap();
    let (x, y) = (again.sleep(), again.sleep());
    assert_eq!(awaits(&mut again, x, y), (true, true, true));
    println!("  P10 a question about one of two awaited handles: the answer depends on what had arrived, and the replay gives another");
}

fn main() {
    let fixed = |f: &str| std::env::args().skip_while(|a| a != "--expect-fixed").any(|a| a == f);
    let (live, short, full) = cancel_while_id_pending();
    if fixed("F1") {
        assert_eq!(live, Turn::Cancelled);
    } else {
        assert!(matches!(live, Turn::Value(_)));
        assert_eq!(short, Turn::Failed(570));
        // The cancellation is seen now, and its command meets the one the live run wrote.
        assert_eq!(full, Turn::Failed(570));
    }
    assert_eq!(end_before_the_journal(), (571, vec![Out::Error(571)]));
    other_divergences();
    wrong_invocation_id();
    second_start();
    assert_eq!(two_completions(), (false, true));
    assert_eq!(keys_after_clear(), Value::StateKeys(vec!["a".into(), "b".into()]));
    assert_eq!(other_payloads(true), [570; 5]);
    assert_eq!(other_payloads(false), [0, 0, 0, 0, if fixed("F7") { 0 } else { 570 }]);
    assert_eq!(named_signal_twice(), (Some(old::Value::Success(Bytes::from_static(b"2"))), None));
    broken_journal();
    suspend_and_resume();
    runs();
    after_the_end();
    refused_arguments();
    ephemeral_reads();
    out_of_place();
    goes_past_an_await();
    asks_about_a_part();
    println!("recovery: every scripted stream behaved as recorded");
}
