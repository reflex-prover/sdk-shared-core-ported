//! The messages of the protocol (upstream `docs/service-invocation-protocol.md` and `protocol.proto`), as values.
use vstd::prelude::*;

verus! {

pub type Bytes = Seq<u8>;

pub struct Failure {
    pub code: nat,
    pub message: Bytes,
    pub metadata: Seq<(Bytes, Bytes)>,
}

/// The `result` of a notification.
pub enum Value {
    Void,
    Bytes(Bytes),
    Failure(Failure),
    StateKeys(Seq<Bytes>),
    InvocationId(Bytes),
}

/// The `id` of a notification: the completion of a command, or a signal by index or by name.
pub enum NoteId {
    Completion(nat),
    Signal(nat),
    Named(Bytes),
}

pub open spec fn is_signal(id: NoteId) -> bool { !(id is Completion) }

pub struct Note {
    pub id: NoteId,
    pub value: Value,
}

/// The built-in signal `CANCEL`.
pub open spec fn cancel_id() -> NoteId { NoteId::Signal(1) }

/// The handle that always stands for it.
pub open spec fn cancel_handle() -> nat { 1 }

pub enum CmdTy {
    Input, Output, GetLazyState, SetState, ClearState, ClearAllState, GetLazyStateKeys, GetEagerState,
    GetEagerStateKeys, GetPromise, PeekPromise, CompletePromise, Sleep, Call, OneWayCall, SendSignal, Run,
    AttachInvocation, GetInvocationOutput, CompleteAwakeable,
}

/// One field of a command.
pub enum Arg {
    Text(Bytes),
    Opt(Option<Bytes>),
    Pairs(Seq<(Bytes, Bytes)>),
    Num(nat),
}

/// A command message.
pub struct Cmd {
    pub ty: CmdTy,
    pub name: Bytes,
    /// Every field that is none of the others.
    pub args: Seq<Arg>,
    /// The completion ids it carries.
    pub ids: Seq<nat>,
    /// The value it carries.
    pub payload: Option<Value>,
    /// A time computed from the clock (`wake_up_time`, `invoke_time`).
    pub time: nat,
}

/// A command as a replay delivers it: its type, and its fields if they decode.
pub struct Held {
    pub ty: CmdTy,
    pub cmd: Option<Cmd>,
}

/// What an await point waits for: a tree of handles.
pub enum Fut {
    One(nat),
    /// The first child to complete, whatever its outcome.
    First(Seq<Fut>),
    /// Every child, whatever its outcome.
    All(Seq<Fut>),
    /// The first success; fails only if all fail.
    Any(Seq<Fut>),
    /// Every success; the first failure ends it.
    Every(Seq<Fut>),
    /// Only the SDK can tell: it is asked at every completion.
    Unknown(Seq<Fut>),
}

/// The `Future` of a `SuspensionMessage` or an `AwaitingOnMessage`.
pub struct Tree {
    pub kind: nat,
    pub completions: Seq<nat>,
    pub signals: Seq<nat>,
    pub names: Seq<Bytes>,
    pub nested: Seq<Tree>,
}

/// How often something was tried, and for how many milliseconds.
pub struct Tries {
    pub count: nat,
    pub time: nat,
}

/// What the runtime sends. `None` stands for a body that does not decode.
pub enum InMsg {
    /// `known`: the entries of the journal that follow. `values`: the eager state (`None`: a key is not UTF-8). `tries`: "Retry count
    /// since the last stored entry", and the time since then.
    Start { known: nat, partial: bool, values: Option<Seq<(Bytes, Bytes)>>, tries: Tries },
    Cmd(Held),
    Note(Option<Note>),
    RunAck(Option<nat>),
    /// The answer to an ephemeral read: its id and its value.
    Ephemeral(Option<(nat, Option<Value>)>),
    /// A message that a runtime never sends.
    Other,
    /// Octets that are no message.
    Broken,
}

/// What the runtime should do after an `ErrorMessage`.
pub enum Behavior { Retry, Pause, Fail }

/// What the SDK sends.
pub enum OutMsg {
    Cmd(Cmd),
    Propose { id: nat, value: Value, ack: bool },
    /// `delay`: the milliseconds until the next attempt, if the SDK asks for a time (`next_retry_delay`).
    Error { code: nat, behavior: Behavior, delay: Option<nat> },
    End,
    Suspend(Tree),
    AwaitingOn(Tree, bool),
    EphemeralGet { id: nat, key: Bytes },
}

/// 570: "the SDK cannot replay the journal because its contents diverge from what user code expects".
pub open spec fn mismatch() -> nat { 570 }
/// 571: "the SDK received an unexpected message given its current state".
pub open spec fn violation() -> nat { 571 }
pub open spec fn internal() -> nat { 500 }

/// The options an SDK runs with. Signals are always queued (`SignalDelivery::Queued`).
pub struct Opts {
    /// The negotiated protocol version.
    pub ver: nat,
    /// Implicit cancellation, and what it cancels besides the invocation itself.
    pub implicit: bool,
    pub cancel_calls: bool,
    pub cancel_sends: bool,
    /// Payloads are not compared on replay.
    pub lax: bool,
    /// What a mismatch asks the runtime to do.
    pub on_mismatch: Behavior,
    /// When the runtime is told what an await waits for.
    pub hints: Hints,
}

pub enum Hints {
    Always,
    /// Not while the SDK is at work itself on what may settle the await.
    WhenIdle,
    Never,
}

/// The default `VMOptions`, at version `ver`.
pub open spec fn default_opts(ver: nat) -> Opts {
    Opts { ver, implicit: true, cancel_calls: true, cancel_sends: false, lax: false, on_mismatch: Behavior::Retry, hints: Hints::WhenIdle }
}

} // verus!
