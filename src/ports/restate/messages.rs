//! [port, T5, T6] The messages of `service_protocol/messages.rs` that the state machine handles, as plain data, and the
//! comparison of a command with the journal's. Encoding and decoding are the host's.
use vstd::prelude::*;
use super::base::*;
use crate::protocol::Restate::types::{Arg, Bytes, Cmd, CmdTy, Fut, Held, InMsg, Note, NoteId, OutMsg, Tree, Tries, Value};
use crate::protocol::Restate::types as ty;
use crate::protocol::Restate::core::agrees;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub struct Failure {
    pub code: u32,
    pub message: Octets,
    pub metadata: List<(Octets, Octets)>,
}

impl Model for Failure {
    type M = ty::Failure;
    open spec fn m(&self) -> ty::Failure { ty::Failure { code: self.code as nat, message: self.message.m(), metadata: self.metadata.m() } }
}
impl Key for Failure {
    // [port, T6]
    fn same(&self, other: &Failure) -> (r: bool) {
        self.code == other.code && self.message.same(&other.message) && self.metadata.same(&other.metadata)
    }
}
impl Dup for Failure {
    // [port, T6]
    fn dup(&self) -> (r: Failure) { Failure { code: self.code, message: self.message.dup(), metadata: self.metadata.dup() } }
}

/// The `result` of a notification, or of a command that carries one.
pub enum NotificationResult {
    Void,
    Value(Octets),
    Failure(Failure),
    StateKeys(List<Octets>),
    InvocationId(Octets),
}

impl Model for NotificationResult {
    type M = Value;
    open spec fn m(&self) -> Value {
        match *self {
            NotificationResult::Void => Value::Void,
            NotificationResult::Value(v) => Value::Bytes(v.m()),
            NotificationResult::Failure(f) => Value::Failure(f.m()),
            NotificationResult::StateKeys(ks) => Value::StateKeys(ks.m()),
            NotificationResult::InvocationId(i) => Value::InvocationId(i.m()),
        }
    }
}
impl Key for NotificationResult {
    // [port, T6]
    fn same(&self, other: &NotificationResult) -> (r: bool) {
        match (self, other) {
            (NotificationResult::Void, NotificationResult::Void) => true,
            (NotificationResult::Value(a), NotificationResult::Value(b)) => a.same(b),
            (NotificationResult::Failure(a), NotificationResult::Failure(b)) => a.same(b),
            (NotificationResult::StateKeys(a), NotificationResult::StateKeys(b)) => a.same(b),
            (NotificationResult::InvocationId(a), NotificationResult::InvocationId(b)) => a.same(b),
            _ => false,
        }
    }
}
impl Dup for NotificationResult {
    // [port, T6]
    fn dup(&self) -> (r: NotificationResult) {
        match self {
            NotificationResult::Void => NotificationResult::Void,
            NotificationResult::Value(v) => NotificationResult::Value(v.dup()),
            NotificationResult::Failure(f) => NotificationResult::Failure(f.dup()),
            NotificationResult::StateKeys(ks) => NotificationResult::StateKeys(ks.dup()),
            NotificationResult::InvocationId(i) => NotificationResult::InvocationId(i.dup()),
        }
    }
}
impl NotificationResult {
    // [port, T7]
    pub fn is_failure(&self) -> (r: bool)
        ensures r == (self.m() is Failure),
    {
        matches!(self, NotificationResult::Failure(_))
    }
}

pub enum NotificationId {
    CompletionId(u32),
    SignalId(u32),
    SignalName(Octets),
}

impl Model for NotificationId {
    type M = NoteId;
    open spec fn m(&self) -> NoteId {
        match *self {
            NotificationId::CompletionId(i) => NoteId::Completion(i as nat),
            NotificationId::SignalId(i) => NoteId::Signal(i as nat),
            NotificationId::SignalName(n) => NoteId::Named(n.m()),
        }
    }
}
impl Key for NotificationId {
    // [port, T6]
    fn same(&self, other: &NotificationId) -> (r: bool) {
        match (self, other) {
            (NotificationId::CompletionId(a), NotificationId::CompletionId(b)) => *a == *b,
            (NotificationId::SignalId(a), NotificationId::SignalId(b)) => *a == *b,
            (NotificationId::SignalName(a), NotificationId::SignalName(b)) => a.same(b),
            _ => false,
        }
    }
}
impl Dup for NotificationId {
    // [port, T6]
    fn dup(&self) -> (r: NotificationId) {
        match self {
            NotificationId::CompletionId(i) => NotificationId::CompletionId(*i),
            NotificationId::SignalId(i) => NotificationId::SignalId(*i),
            NotificationId::SignalName(n) => NotificationId::SignalName(n.dup()),
        }
    }
}

pub struct Notification {
    pub id: NotificationId,
    pub result: NotificationResult,
}

impl Model for Notification {
    type M = Note;
    open spec fn m(&self) -> Note { Note { id: self.id.m(), value: self.result.m() } }
}

/// The type of a command message.
#[derive(Clone, Copy)]
pub enum CommandType {
    Input,
    Output,
    GetLazyState,
    SetState,
    ClearState,
    ClearAllState,
    GetLazyStateKeys,
    GetEagerState,
    GetEagerStateKeys,
    GetPromise,
    PeekPromise,
    CompletePromise,
    Sleep,
    Call,
    OneWayCall,
    SendSignal,
    Run,
    AttachInvocation,
    GetInvocationOutput,
    CompleteAwakeable,
}

impl Model for CommandType {
    type M = CmdTy;
    open spec fn m(&self) -> CmdTy {
        match *self {
            CommandType::Input => CmdTy::Input,
            CommandType::Output => CmdTy::Output,
            CommandType::GetLazyState => CmdTy::GetLazyState,
            CommandType::SetState => CmdTy::SetState,
            CommandType::ClearState => CmdTy::ClearState,
            CommandType::ClearAllState => CmdTy::ClearAllState,
            CommandType::GetLazyStateKeys => CmdTy::GetLazyStateKeys,
            CommandType::GetEagerState => CmdTy::GetEagerState,
            CommandType::GetEagerStateKeys => CmdTy::GetEagerStateKeys,
            CommandType::GetPromise => CmdTy::GetPromise,
            CommandType::PeekPromise => CmdTy::PeekPromise,
            CommandType::CompletePromise => CmdTy::CompletePromise,
            CommandType::Sleep => CmdTy::Sleep,
            CommandType::Call => CmdTy::Call,
            CommandType::OneWayCall => CmdTy::OneWayCall,
            CommandType::SendSignal => CmdTy::SendSignal,
            CommandType::Run => CmdTy::Run,
            CommandType::AttachInvocation => CmdTy::AttachInvocation,
            CommandType::GetInvocationOutput => CmdTy::GetInvocationOutput,
            CommandType::CompleteAwakeable => CmdTy::CompleteAwakeable,
        }
    }
}
impl Key for CommandType {
    // [port, T6]
    fn same(&self, other: &CommandType) -> (r: bool) {
        match (self, other) {
            (CommandType::Input, CommandType::Input) => true,
            (CommandType::Output, CommandType::Output) => true,
            (CommandType::GetLazyState, CommandType::GetLazyState) => true,
            (CommandType::SetState, CommandType::SetState) => true,
            (CommandType::ClearState, CommandType::ClearState) => true,
            (CommandType::ClearAllState, CommandType::ClearAllState) => true,
            (CommandType::GetLazyStateKeys, CommandType::GetLazyStateKeys) => true,
            (CommandType::GetEagerState, CommandType::GetEagerState) => true,
            (CommandType::GetEagerStateKeys, CommandType::GetEagerStateKeys) => true,
            (CommandType::GetPromise, CommandType::GetPromise) => true,
            (CommandType::PeekPromise, CommandType::PeekPromise) => true,
            (CommandType::CompletePromise, CommandType::CompletePromise) => true,
            (CommandType::Sleep, CommandType::Sleep) => true,
            (CommandType::Call, CommandType::Call) => true,
            (CommandType::OneWayCall, CommandType::OneWayCall) => true,
            (CommandType::SendSignal, CommandType::SendSignal) => true,
            (CommandType::Run, CommandType::Run) => true,
            (CommandType::AttachInvocation, CommandType::AttachInvocation) => true,
            (CommandType::GetInvocationOutput, CommandType::GetInvocationOutput) => true,
            (CommandType::CompleteAwakeable, CommandType::CompleteAwakeable) => true,
            _ => false,
        }
    }
}
/// The `signal_id` of a `SendSignalCommandMessage`.
pub enum SignalId {
    Idx(u32),
    Name(Octets),
}

impl Key for SignalId {
    // [port, T6]
    fn same(&self, other: &SignalId) -> (r: bool) {
        match (self, other) { (SignalId::Idx(a), SignalId::Idx(b)) => *a == *b, (SignalId::Name(a), SignalId::Name(b)) => a.same(b), _ => false }
    }
}
impl Model for SignalId {
    type M = Arg;
    open spec fn m(&self) -> Arg { match *self { SignalId::Idx(i) => Arg::Num(i as nat), SignalId::Name(n) => Arg::Text(n.m()) } }
}

pub open spec fn signal_arg(s: Option<SignalId>) -> Arg { match s { Some(i) => i.m(), None => Arg::Opt(None) } }

proof fn lemma_signal_arg(a: Option<SignalId>, b: Option<SignalId>)
    ensures signal_arg(a) == signal_arg(b) <==> a.m() == b.m(),
{}

/// The target of an attach.
pub enum Target {
    InvocationId(Octets),
    IdempotentRequestTarget { service_name: Octets, service_key: Option<Octets>, handler_name: Octets, idempotency_key: Octets, scope: Option<Octets> },
    WorkflowTarget { workflow_name: Octets, workflow_key: Octets, scope: Option<Octets> },
}

impl Model for Target {
    type M = Seq<Arg>;
    open spec fn m(&self) -> Seq<Arg> {
        match *self {
            Target::InvocationId(t) => seq![Arg::Num(0), Arg::Text(t.m())],
            Target::IdempotentRequestTarget { service_name, service_key, handler_name, idempotency_key, scope } =>
                seq![Arg::Num(1), Arg::Text(service_name.m()), Arg::Opt(service_key.m()), Arg::Text(handler_name.m()), Arg::Text(idempotency_key.m()), Arg::Opt(scope.m())],
            Target::WorkflowTarget { workflow_name, workflow_key, scope } =>
                seq![Arg::Num(2), Arg::Text(workflow_name.m()), Arg::Text(workflow_key.m()), Arg::Opt(scope.m())],
        }
    }
}
impl Key for Target {
    // [port, T6]
    fn same(&self, other: &Target) -> (r: bool) {
        proof {
            let (a, b) = (self.m(), other.m());
            assert(a == b ==> a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3] && a[4] == b[4] && a[5] == b[5]);
            assert(a.len() == b.len() && a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3] && a[4] == b[4] && a[5] == b[5] ==> a =~= b);
        }
        match (self, other) {
            (Target::InvocationId(a), Target::InvocationId(b)) => a.same(b),
            (Target::IdempotentRequestTarget { service_name, service_key, handler_name, idempotency_key, scope },
                Target::IdempotentRequestTarget { service_name: n, service_key: k, handler_name: h, idempotency_key: i, scope: s }) =>
                service_name.same(n) && service_key.same(k) && handler_name.same(h) && idempotency_key.same(i) && scope.same(s),
            (Target::WorkflowTarget { workflow_name, workflow_key, scope }, Target::WorkflowTarget { workflow_name: n, workflow_key: k, scope: s }) =>
                workflow_name.same(n) && workflow_key.same(k) && scope.same(s),
            _ => false,
        }
    }
}

pub open spec fn target_args(t: Option<Target>) -> Seq<Arg> { match t { Some(x) => x.m(), None => seq![] } }

proof fn lemma_target_args(a: Option<Target>, b: Option<Target>)
    ensures target_args(a) == target_args(b) <==> a.m() == b.m(),
{
    if a is None != b is None { assert(target_args(a).len() != target_args(b).len()); }
}

pub open spec fn octets(v: Option<Bytes>) -> Option<Value> { match v { Some(b) => Some(Value::Bytes(b)), None => None } }

pub open spec fn keys(v: Option<Seq<Bytes>>) -> Option<Value> { match v { Some(ks) => Some(Value::StateKeys(ks)), None => None } }

pub struct InputCommandMessage {
    pub headers: List<(Octets, Octets)>,
    pub value: Option<Octets>,
    pub name: Octets,
}

impl InputCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::Input, name: self.name.m(), args: seq![Arg::Pairs(self.headers.m())], ids: seq![], payload: octets(self.value.m()), time: 0 }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        true
    }
}

pub struct OutputCommandMessage {
    pub name: Octets,
    pub result: Option<NotificationResult>,
}

impl OutputCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::Output, name: self.name.m(), args: seq![], ids: seq![], payload: self.result.m(), time: 0 }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
        }
        if ignore_payload_equality {
            self.name.same(&other.name)
                && match (&self.result, &other.result) {
                    (Some(NotificationResult::Value(_)), Some(NotificationResult::Value(_))) => true,
                    (x, y) => x.same(y),
                }
        } else {
            self.name.same(&other.name)
            && self.result.same(&other.result)
        }
    }
}

pub struct GetLazyStateCommandMessage {
    pub key: Octets,
    pub result_completion_id: u32,
    pub name: Octets,
}

impl GetLazyStateCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::GetLazyState, name: self.name.m(), args: seq![Arg::Text(self.key.m())], ids: seq![self.result_completion_id.m()], payload: None, time: 0 }
    }

    // [port, T5, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0]);
            assert(a.args[0] == b.args[0] ==> a.args =~= b.args);
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        self.key.same(&other.key) && self.result_completion_id.same(&other.result_completion_id) && self.name.same(&other.name)
    }
}

pub struct SetStateCommandMessage {
    pub key: Octets,
    pub value: Option<Octets>,
    pub name: Octets,
}

impl SetStateCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::SetState, name: self.name.m(), args: seq![Arg::Text(self.key.m())], ids: seq![], payload: octets(self.value.m()), time: 0 }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0]);
            assert(a.args[0] == b.args[0] ==> a.args =~= b.args);
        }
        if ignore_payload_equality {
            self.key.same(&other.key)
                && self.name.same(&other.name)
                && match (&self.value, &other.value) {
                    (Some(_), Some(_)) => true,
                    (x, y) => x.same(y),
                }
        } else {
            self.key.same(&other.key)
            && self.value.same(&other.value)
            && self.name.same(&other.name)
        }
    }
}

pub struct ClearStateCommandMessage {
    pub key: Octets,
    pub name: Octets,
}

impl ClearStateCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::ClearState, name: self.name.m(), args: seq![Arg::Text(self.key.m())], ids: seq![], payload: None, time: 0 }
    }

    // [port, T5, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0]);
            assert(a.args[0] == b.args[0] ==> a.args =~= b.args);
        }
        self.key.same(&other.key) && self.name.same(&other.name)
    }
}

pub struct ClearAllStateCommandMessage {
    pub name: Octets,
}

impl ClearAllStateCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::ClearAllState, name: self.name.m(), args: seq![], ids: seq![], payload: None, time: 0 }
    }

    // [port, T5, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
        }
        self.name.same(&other.name)
    }
}

pub struct GetLazyStateKeysCommandMessage {
    pub result_completion_id: u32,
    pub name: Octets,
}

impl GetLazyStateKeysCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::GetLazyStateKeys, name: self.name.m(), args: seq![], ids: seq![self.result_completion_id.m()], payload: None, time: 0 }
    }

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

pub struct GetEagerStateCommandMessage {
    pub key: Octets,
    pub name: Octets,
    pub result: Option<NotificationResult>,
}

impl GetEagerStateCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::GetEagerState, name: self.name.m(), args: seq![Arg::Text(self.key.m())], ids: seq![], payload: self.result.m(), time: 0 }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0]);
            assert(a.args[0] == b.args[0] ==> a.args =~= b.args);
        }
        if ignore_payload_equality {
            self.key.same(&other.key)
                && self.name.same(&other.name)
                && match (&self.result, &other.result) {
                    (Some(NotificationResult::Value(_)), Some(NotificationResult::Value(_))) => true,
                    (x, y) => x.same(y),
                }
        } else {
            self.key.same(&other.key)
            && self.name.same(&other.name)
            && self.result.same(&other.result)
        }
    }
}

pub struct GetEagerStateKeysCommandMessage {
    pub value: Option<List<Octets>>,
    pub name: Octets,
}

impl GetEagerStateKeysCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::GetEagerStateKeys, name: self.name.m(), args: seq![], ids: seq![], payload: keys(self.value.m()), time: 0 }
    }

    // [port, T5, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
        }
        self.value.same(&other.value) && self.name.same(&other.name)
    }
}

pub struct GetPromiseCommandMessage {
    pub key: Octets,
    pub result_completion_id: u32,
    pub name: Octets,
}

impl GetPromiseCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::GetPromise, name: self.name.m(), args: seq![Arg::Text(self.key.m())], ids: seq![self.result_completion_id.m()], payload: None, time: 0 }
    }

    // [port, T5, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0]);
            assert(a.args[0] == b.args[0] ==> a.args =~= b.args);
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        self.key.same(&other.key) && self.result_completion_id.same(&other.result_completion_id) && self.name.same(&other.name)
    }
}

pub struct PeekPromiseCommandMessage {
    pub key: Octets,
    pub result_completion_id: u32,
    pub name: Octets,
}

impl PeekPromiseCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::PeekPromise, name: self.name.m(), args: seq![Arg::Text(self.key.m())], ids: seq![self.result_completion_id.m()], payload: None, time: 0 }
    }

    // [port, T5, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0]);
            assert(a.args[0] == b.args[0] ==> a.args =~= b.args);
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        self.key.same(&other.key) && self.result_completion_id.same(&other.result_completion_id) && self.name.same(&other.name)
    }
}

pub struct CompletePromiseCommandMessage {
    pub key: Octets,
    pub result_completion_id: u32,
    pub name: Octets,
    pub completion: Option<NotificationResult>,
}

impl CompletePromiseCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::CompletePromise, name: self.name.m(), args: seq![Arg::Text(self.key.m())], ids: seq![self.result_completion_id.m()], payload: self.completion.m(), time: 0 }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0]);
            assert(a.args[0] == b.args[0] ==> a.args =~= b.args);
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        if ignore_payload_equality {
            self.key.same(&other.key)
                && self.result_completion_id.same(&other.result_completion_id)
                && self.name.same(&other.name)
                && match (&self.completion, &other.completion) {
                    (Some(NotificationResult::Value(_)), Some(NotificationResult::Value(_))) => true,
                    (x, y) => x.same(y),
                }
        } else {
            self.key.same(&other.key)
            && self.result_completion_id.same(&other.result_completion_id)
            && self.name.same(&other.name)
            && self.completion.same(&other.completion)
        }
    }
}

pub struct SleepCommandMessage {
    pub wake_up_time: u64,
    pub result_completion_id: u32,
    pub name: Octets,
}

impl SleepCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::Sleep, name: self.name.m(), args: seq![], ids: seq![self.result_completion_id.m()], payload: None, time: self.wake_up_time as nat }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        self.name.same(&other.name)
    }
}

pub struct CallCommandMessage {
    pub service_name: Octets,
    pub handler_name: Octets,
    pub parameter: Octets,
    pub headers: List<(Octets, Octets)>,
    pub key: Octets,
    pub idempotency_key: Option<Octets>,
    pub scope: Option<Octets>,
    pub limit_key: Option<Octets>,
    pub invocation_id_notification_idx: u32,
    pub result_completion_id: u32,
    pub name: Octets,
    pub affinity: u32,
}

impl CallCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::Call, name: self.name.m(), args: seq![Arg::Text(self.service_name.m()), Arg::Text(self.handler_name.m()), Arg::Pairs(self.headers.m()), Arg::Text(self.key.m()), Arg::Opt(self.idempotency_key.m()), Arg::Opt(self.scope.m()), Arg::Opt(self.limit_key.m()), Arg::Num(self.affinity.m())], ids: seq![self.invocation_id_notification_idx.m(), self.result_completion_id.m()], payload: Some(Value::Bytes(self.parameter.m())), time: 0 }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0] && a.args[1] == b.args[1] && a.args[2] == b.args[2] && a.args[3] == b.args[3] && a.args[4] == b.args[4] && a.args[5] == b.args[5] && a.args[6] == b.args[6] && a.args[7] == b.args[7]);
            assert(a.args[0] == b.args[0] && a.args[1] == b.args[1] && a.args[2] == b.args[2] && a.args[3] == b.args[3] && a.args[4] == b.args[4] && a.args[5] == b.args[5] && a.args[6] == b.args[6] && a.args[7] == b.args[7] ==> a.args =~= b.args);
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0] && a.ids[1] == b.ids[1]);
            assert(a.ids[0] == b.ids[0] && a.ids[1] == b.ids[1] ==> a.ids =~= b.ids);
        }
        self.service_name.same(&other.service_name)
            && self.handler_name.same(&other.handler_name)
            && (ignore_payload_equality || self.parameter.same(&other.parameter))
            && self.headers.same(&other.headers)
            && self.key.same(&other.key)
            && self.idempotency_key.same(&other.idempotency_key)
            && self.scope.same(&other.scope)
            && self.limit_key.same(&other.limit_key)
            && self.affinity.same(&other.affinity)
            && self.invocation_id_notification_idx.same(&other.invocation_id_notification_idx)
            && self.result_completion_id.same(&other.result_completion_id)
            && self.name.same(&other.name)
    }
}

pub struct OneWayCallCommandMessage {
    pub service_name: Octets,
    pub handler_name: Octets,
    pub parameter: Octets,
    pub invoke_time: u64,
    pub headers: List<(Octets, Octets)>,
    pub key: Octets,
    pub idempotency_key: Option<Octets>,
    pub scope: Option<Octets>,
    pub limit_key: Option<Octets>,
    pub invocation_id_notification_idx: u32,
    pub name: Octets,
    pub affinity: u32,
}

impl OneWayCallCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::OneWayCall, name: self.name.m(), args: seq![Arg::Text(self.service_name.m()), Arg::Text(self.handler_name.m()), Arg::Pairs(self.headers.m()), Arg::Text(self.key.m()), Arg::Opt(self.idempotency_key.m()), Arg::Opt(self.scope.m()), Arg::Opt(self.limit_key.m()), Arg::Num(self.affinity.m())], ids: seq![self.invocation_id_notification_idx.m()], payload: Some(Value::Bytes(self.parameter.m())), time: self.invoke_time as nat }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0] && a.args[1] == b.args[1] && a.args[2] == b.args[2] && a.args[3] == b.args[3] && a.args[4] == b.args[4] && a.args[5] == b.args[5] && a.args[6] == b.args[6] && a.args[7] == b.args[7]);
            assert(a.args[0] == b.args[0] && a.args[1] == b.args[1] && a.args[2] == b.args[2] && a.args[3] == b.args[3] && a.args[4] == b.args[4] && a.args[5] == b.args[5] && a.args[6] == b.args[6] && a.args[7] == b.args[7] ==> a.args =~= b.args);
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        self.service_name.same(&other.service_name)
            && self.handler_name.same(&other.handler_name)
            && (ignore_payload_equality || self.parameter.same(&other.parameter))
            && self.headers.same(&other.headers)
            && self.key.same(&other.key)
            && self.idempotency_key.same(&other.idempotency_key)
            && self.scope.same(&other.scope)
            && self.limit_key.same(&other.limit_key)
            && self.affinity.same(&other.affinity)
            && self.invocation_id_notification_idx.same(&other.invocation_id_notification_idx)
            && self.name.same(&other.name)
    }
}

pub struct SendSignalCommandMessage {
    pub target_invocation_id: Octets,
    pub entry_name: Octets,
    pub signal_id: Option<SignalId>,
    pub result: Option<NotificationResult>,
}

impl SendSignalCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::SendSignal, name: self.entry_name.m(), args: seq![Arg::Text(self.target_invocation_id.m()), signal_arg(self.signal_id)], ids: seq![], payload: self.result.m(), time: 0 }
    }

    // [port, T5, T6]
    // [fix F7] upstream compares the value whether or not payloads are to be compared
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0] && a.args[1] == b.args[1]);
            assert(a.args[0] == b.args[0] && a.args[1] == b.args[1] ==> a.args =~= b.args);
            lemma_signal_arg(self.signal_id, other.signal_id);
        }
        self.target_invocation_id.same(&other.target_invocation_id) && self.entry_name.same(&other.entry_name) && self.signal_id.same(&other.signal_id)
            && match (&self.result, &other.result) {
                (Some(NotificationResult::Value(_)), Some(NotificationResult::Value(_))) if ignore_payload_equality => true,
                (x, y) => x.same(y),
            }
    }
}

pub struct RunCommandMessage {
    pub result_completion_id: u32,
    pub name: Octets,
}

impl RunCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::Run, name: self.name.m(), args: seq![], ids: seq![self.result_completion_id.m()], payload: None, time: 0 }
    }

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
    pub result_completion_id: u32,
    pub name: Octets,
    pub target: Option<Target>,
}

impl AttachInvocationCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::AttachInvocation, name: self.name.m(), args: target_args(self.target), ids: seq![self.result_completion_id.m()], payload: None, time: 0 }
    }

    // [port, T5, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            lemma_target_args(self.target, other.target);
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        self.result_completion_id.same(&other.result_completion_id) && self.name.same(&other.name) && self.target.same(&other.target)
    }
}

pub struct GetInvocationOutputCommandMessage {
    pub result_completion_id: u32,
    pub name: Octets,
    pub target: Option<Target>,
}

impl GetInvocationOutputCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::GetInvocationOutput, name: self.name.m(), args: target_args(self.target), ids: seq![self.result_completion_id.m()], payload: None, time: 0 }
    }

    // [port, T5, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            lemma_target_args(self.target, other.target);
            assert(a.ids == b.ids ==> a.ids[0] == b.ids[0]);
            assert(a.ids[0] == b.ids[0] ==> a.ids =~= b.ids);
        }
        self.result_completion_id.same(&other.result_completion_id) && self.name.same(&other.name) && self.target.same(&other.target)
    }
}

pub struct CompleteAwakeableCommandMessage {
    pub awakeable_id: Octets,
    pub result: Option<NotificationResult>,
    pub name: Octets,
}

impl CompleteAwakeableCommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        Cmd { ty: CmdTy::CompleteAwakeable, name: self.name.m(), args: seq![Arg::Text(self.awakeable_id.m())], ids: seq![], payload: self.result.m(), time: 0 }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0]);
            assert(a.args[0] == b.args[0] ==> a.args =~= b.args);
        }
        if ignore_payload_equality {
            self.awakeable_id.same(&other.awakeable_id)
                && self.name.same(&other.name)
                && match (&self.result, &other.result) {
                    (Some(NotificationResult::Value(_)), Some(NotificationResult::Value(_))) => true,
                    (x, y) => x.same(y),
                }
        } else {
            self.awakeable_id.same(&other.awakeable_id)
            && self.result.same(&other.result)
            && self.name.same(&other.name)
        }
    }
}

/// A command, whatever its type.
pub enum CommandMessage {
    Input(InputCommandMessage),
    Output(OutputCommandMessage),
    GetLazyState(GetLazyStateCommandMessage),
    SetState(SetStateCommandMessage),
    ClearState(ClearStateCommandMessage),
    ClearAllState(ClearAllStateCommandMessage),
    GetLazyStateKeys(GetLazyStateKeysCommandMessage),
    GetEagerState(GetEagerStateCommandMessage),
    GetEagerStateKeys(GetEagerStateKeysCommandMessage),
    GetPromise(GetPromiseCommandMessage),
    PeekPromise(PeekPromiseCommandMessage),
    CompletePromise(CompletePromiseCommandMessage),
    Sleep(SleepCommandMessage),
    Call(CallCommandMessage),
    OneWayCall(OneWayCallCommandMessage),
    SendSignal(SendSignalCommandMessage),
    Run(RunCommandMessage),
    AttachInvocation(AttachInvocationCommandMessage),
    GetInvocationOutput(GetInvocationOutputCommandMessage),
    CompleteAwakeable(CompleteAwakeableCommandMessage),
}

impl CommandMessage {
    pub open spec fn cmd(&self) -> Cmd {
        match *self {
            CommandMessage::Input(m) => m.cmd(),
            CommandMessage::Output(m) => m.cmd(),
            CommandMessage::GetLazyState(m) => m.cmd(),
            CommandMessage::SetState(m) => m.cmd(),
            CommandMessage::ClearState(m) => m.cmd(),
            CommandMessage::ClearAllState(m) => m.cmd(),
            CommandMessage::GetLazyStateKeys(m) => m.cmd(),
            CommandMessage::GetEagerState(m) => m.cmd(),
            CommandMessage::GetEagerStateKeys(m) => m.cmd(),
            CommandMessage::GetPromise(m) => m.cmd(),
            CommandMessage::PeekPromise(m) => m.cmd(),
            CommandMessage::CompletePromise(m) => m.cmd(),
            CommandMessage::Sleep(m) => m.cmd(),
            CommandMessage::Call(m) => m.cmd(),
            CommandMessage::OneWayCall(m) => m.cmd(),
            CommandMessage::SendSignal(m) => m.cmd(),
            CommandMessage::Run(m) => m.cmd(),
            CommandMessage::AttachInvocation(m) => m.cmd(),
            CommandMessage::GetInvocationOutput(m) => m.cmd(),
            CommandMessage::CompleteAwakeable(m) => m.cmd(),
        }
    }

    // [port, T5]
    pub fn ty(&self) -> (r: CommandType)
        ensures r.m() == self.cmd().ty,
    {
        match self {
            CommandMessage::Input(_) => CommandType::Input,
            CommandMessage::Output(_) => CommandType::Output,
            CommandMessage::GetLazyState(_) => CommandType::GetLazyState,
            CommandMessage::SetState(_) => CommandType::SetState,
            CommandMessage::ClearState(_) => CommandType::ClearState,
            CommandMessage::ClearAllState(_) => CommandType::ClearAllState,
            CommandMessage::GetLazyStateKeys(_) => CommandType::GetLazyStateKeys,
            CommandMessage::GetEagerState(_) => CommandType::GetEagerState,
            CommandMessage::GetEagerStateKeys(_) => CommandType::GetEagerStateKeys,
            CommandMessage::GetPromise(_) => CommandType::GetPromise,
            CommandMessage::PeekPromise(_) => CommandType::PeekPromise,
            CommandMessage::CompletePromise(_) => CommandType::CompletePromise,
            CommandMessage::Sleep(_) => CommandType::Sleep,
            CommandMessage::Call(_) => CommandType::Call,
            CommandMessage::OneWayCall(_) => CommandType::OneWayCall,
            CommandMessage::SendSignal(_) => CommandType::SendSignal,
            CommandMessage::Run(_) => CommandType::Run,
            CommandMessage::AttachInvocation(_) => CommandType::AttachInvocation,
            CommandMessage::GetInvocationOutput(_) => CommandType::GetInvocationOutput,
            CommandMessage::CompleteAwakeable(_) => CommandType::CompleteAwakeable,
        }
    }

    // [port, T5]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        match (self, other) {
            (CommandMessage::Input(a), CommandMessage::Input(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::Output(a), CommandMessage::Output(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::GetLazyState(a), CommandMessage::GetLazyState(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::SetState(a), CommandMessage::SetState(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::ClearState(a), CommandMessage::ClearState(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::ClearAllState(a), CommandMessage::ClearAllState(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::GetLazyStateKeys(a), CommandMessage::GetLazyStateKeys(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::GetEagerState(a), CommandMessage::GetEagerState(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::GetEagerStateKeys(a), CommandMessage::GetEagerStateKeys(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::GetPromise(a), CommandMessage::GetPromise(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::PeekPromise(a), CommandMessage::PeekPromise(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::CompletePromise(a), CommandMessage::CompletePromise(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::Sleep(a), CommandMessage::Sleep(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::Call(a), CommandMessage::Call(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::OneWayCall(a), CommandMessage::OneWayCall(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::SendSignal(a), CommandMessage::SendSignal(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::Run(a), CommandMessage::Run(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::AttachInvocation(a), CommandMessage::AttachInvocation(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::GetInvocationOutput(a), CommandMessage::GetInvocationOutput(b)) => a.header_eq(b, ignore_payload_equality),
            (CommandMessage::CompleteAwakeable(a), CommandMessage::CompleteAwakeable(b)) => a.header_eq(b, ignore_payload_equality),
            _ => false,
        }
    }
}

/// A command of the journal: its type, and its body if it decodes.
pub struct RawMessage {
    pub ty: CommandType,
    pub body: Option<CommandMessage>,
}

impl Model for RawMessage {
    type M = Held;
    open spec fn m(&self) -> Held {
        Held { ty: self.ty.m(), cmd: match self.body { Some(c) => if c.cmd().ty == self.ty.m() { Some(c.cmd()) } else { None }, None => None } }
    }
}

/// The message with which the runtime opens an attempt. `state_map` is `None` if a key is not UTF-8.
pub struct StartMessage {
    pub known_entries: u32,
    pub partial_state: bool,
    pub state_map: Option<List<(Octets, Octets)>>,
    pub retry_count_since_last_stored_entry: u32,
    pub duration_since_last_stored_entry: u64,
}

/// What the decoder makes of the runtime's octets. A body that does not decode is `None`.
pub enum Message {
    Start(StartMessage),
    Command(RawMessage),
    Notification(Option<Notification>),
    ProposeRunCompletionAck(Option<u32>),
    GetStateEphemeralNotification(Option<(u32, Option<NotificationResult>)>),
    /// A type that only the service sends.
    Unexpected,
    /// The decoder failed.
    DecodingError,
}

impl Model for Message {
    type M = InMsg;
    open spec fn m(&self) -> InMsg {
        match *self {
            Message::Start(s) => InMsg::Start { known: s.known_entries as nat, partial: s.partial_state, values: s.state_map.m(),
                tries: Tries { count: s.retry_count_since_last_stored_entry as nat, time: s.duration_since_last_stored_entry as nat } },
            Message::Command(c) => InMsg::Cmd(c.m()),
            Message::Notification(n) => InMsg::Note(n.m()),
            Message::ProposeRunCompletionAck(i) => InMsg::RunAck(i.m()),
            Message::GetStateEphemeralNotification(a) => InMsg::Ephemeral(a.m()),
            Message::Unexpected => InMsg::Other,
            Message::DecodingError => InMsg::Broken,
        }
    }
}

#[derive(Clone, Copy)]
pub enum ErrorBehavior {
    Retry,
    Pause,
    Fail,
}

impl Model for ErrorBehavior {
    type M = ty::Behavior;
    open spec fn m(&self) -> ty::Behavior {
        match *self { ErrorBehavior::Retry => ty::Behavior::Retry, ErrorBehavior::Pause => ty::Behavior::Pause, ErrorBehavior::Fail => ty::Behavior::Fail }
    }
}

/// The tree of a `SuspensionMessage` or an `AwaitingOnMessage`.
pub struct Future {
    pub combinator_type: u32,
    pub waiting_completions: List<u32>,
    pub waiting_signals: List<u32>,
    pub waiting_named_signals: List<Octets>,
    pub nested_futures: Vec<Future>,
}

pub open spec fn tree(f: Future) -> Tree
    decreases f,
{
    Tree {
        kind: f.combinator_type as nat, completions: f.waiting_completions.m(), signals: f.waiting_signals.m(), names: f.waiting_named_signals.m(),
        nested: Seq::new(f.nested_futures@.len(), |i: int| if 0 <= i < f.nested_futures@.len() { tree(f.nested_futures@[i]) } else { arbitrary() }),
    }
}

/// What the state machine sends.
pub enum OutMessage {
    Command(CommandMessage),
    ProposeRunCompletion { result_completion_id: u32, result: NotificationResult, requested_ack: bool },
    Error { code: u32, behavior: ErrorBehavior, next_retry_delay: Option<u64> },
    End,
    Suspension { awaiting_on: Future },
    AwaitingOn { awaiting_on: Future, executing_side_effects: bool },
    GetStateEphemeralCommand { ephemeral_completion_id: u32, key: Octets },
}

impl Model for OutMessage {
    type M = OutMsg;
    open spec fn m(&self) -> OutMsg {
        match *self {
            OutMessage::Command(c) => OutMsg::Cmd(c.cmd()),
            OutMessage::ProposeRunCompletion { result_completion_id, result, requested_ack } =>
                OutMsg::Propose { id: result_completion_id as nat, value: result.m(), ack: requested_ack },
            OutMessage::Error { code, behavior, next_retry_delay } => OutMsg::Error { code: code as nat, behavior: behavior.m(),
                delay: match next_retry_delay { Some(d) => Some(d as nat), None => None } },
            OutMessage::End => OutMsg::End,
            OutMessage::Suspension { awaiting_on } => OutMsg::Suspend(tree(awaiting_on)),
            OutMessage::AwaitingOn { awaiting_on, executing_side_effects } => OutMsg::AwaitingOn(tree(awaiting_on), executing_side_effects),
            OutMessage::GetStateEphemeralCommand { ephemeral_completion_id, key } => OutMsg::EphemeralGet { id: ephemeral_completion_id as nat, key: key.m() },
        }
    }
}

/// What an await point waits for.
pub enum UnresolvedFuture {
    Single(u32),
    FirstCompleted(Vec<UnresolvedFuture>),
    AllCompleted(Vec<UnresolvedFuture>),
    FirstSucceededOrAllFailed(Vec<UnresolvedFuture>),
    AllSucceededOrFirstFailed(Vec<UnresolvedFuture>),
    Unknown(Vec<UnresolvedFuture>),
}

pub open spec fn fut(f: UnresolvedFuture) -> Fut
    decreases f,
{
    match f {
        UnresolvedFuture::Single(h) => Fut::One(h as nat),
        UnresolvedFuture::FirstCompleted(v) => Fut::First(Seq::new(v@.len(), |i: int| if 0 <= i < v@.len() { fut(v@[i]) } else { arbitrary() })),
        UnresolvedFuture::AllCompleted(v) => Fut::All(Seq::new(v@.len(), |i: int| if 0 <= i < v@.len() { fut(v@[i]) } else { arbitrary() })),
        UnresolvedFuture::FirstSucceededOrAllFailed(v) => Fut::Any(Seq::new(v@.len(), |i: int| if 0 <= i < v@.len() { fut(v@[i]) } else { arbitrary() })),
        UnresolvedFuture::AllSucceededOrFirstFailed(v) => Fut::Every(Seq::new(v@.len(), |i: int| if 0 <= i < v@.len() { fut(v@[i]) } else { arbitrary() })),
        UnresolvedFuture::Unknown(v) => Fut::Unknown(Seq::new(v@.len(), |i: int| if 0 <= i < v@.len() { fut(v@[i]) } else { arbitrary() })),
    }
}

} // verus!
