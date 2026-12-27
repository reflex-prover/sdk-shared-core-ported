//! What one attempt holds, and what every message and every call does to it.
use vstd::prelude::*;
use super::types::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub enum Phase {
    /// No `StartMessage` yet.
    Start,
    /// The journal is arriving: this many entries are still to come.
    Loading(nat),
    /// Commands are answered from the journal.
    Replay,
    /// The journal is exhausted: commands extend it.
    Live,
    /// Ended, suspended or failed.
    Over,
}

/// A call whose callee is cancelled with the invocation: the handle of its invocation id, and the id once known.
pub struct Child {
    pub handle: nat,
    pub id: Option<Bytes>,
}

/// The state the SDK knows without asking (`None`: known to be empty).
pub struct Eager {
    pub partial: bool,
    pub values: Map<Bytes, Option<Bytes>>,
}

pub struct Core {
    pub phase: Phase,
    /// The journal's commands that no call has matched yet.
    pub replay: Seq<Held>,
    /// The notifications past the await point, in the order they arrived.
    pub queue: Seq<Note>,
    /// The deliveries before the await point that no one has taken, by id.
    pub ready: Map<NoteId, Seq<Value>>,
    pub handles: Map<nat, NoteId>,
    pub next_handle: nat,
    pub next_cid: nat,
    pub next_sid: nat,
    pub children: Seq<Child>,
    pub eager: Eager,
    /// The results of runs sent to the runtime and not acknowledged.
    pub proposed: Map<nat, Value>,
    /// The runs whose closure has not finished: whether it has started.
    pub runs: Map<nat, bool>,
    /// Ephemeral reads: their answers.
    pub reads: Map<nat, Option<Value>>,
    pub next_read: nat,
    pub input_closed: bool,
    /// How often the runtime had to try the entry that comes next: what the start said, until the attempt adds an entry of its own.
    pub tried: Tries,
}

pub open spec fn untried() -> Tries { Tries { count: 0, time: 0 } }

pub open spec fn no_eager() -> Eager { Eager { partial: true, values: Map::empty() } }

pub open spec fn fresh() -> Core {
    Core {
        phase: Phase::Start, replay: seq![], queue: seq![], ready: Map::empty(),
        handles: Map::empty().insert(cancel_handle(), cancel_id()),
        // 1 to 16 are reserved for built-in signals
        next_handle: 17, next_cid: 1, next_sid: 17, children: seq![], eager: no_eager(), proposed: Map::empty(),
        runs: Map::empty(), reads: Map::empty(), next_read: 1, input_closed: false, tried: untried(),
    }
}

/// Nothing of an attempt that is over can be seen again.
pub open spec fn over(c: Core) -> Core {
    Core { phase: Phase::Over, input_closed: c.input_closed, ..fresh() }
}

pub open spec fn runs_code(c: Core) -> bool { c.phase is Replay || c.phase is Live }

// ---------------------------------------------------------------
// Errors
// ---------------------------------------------------------------

pub open spec fn behavior(o: Opts, code: nat) -> Behavior {
    if code == mismatch() && o.ver >= 7 { o.on_mismatch } else { Behavior::Retry }
}

pub open spec fn error(o: Opts, code: nat) -> Seq<OutMsg> {
    seq![OutMsg::Error { code, behavior: behavior(o, code), delay: None }]
}

// ---------------------------------------------------------------
// What the runtime sends
// ---------------------------------------------------------------

/// The state map of a `StartMessage`.
pub open spec fn state_map(values: Seq<(Bytes, Bytes)>) -> Map<Bytes, Option<Bytes>>
    decreases values.len(),
{
    if values.len() == 0 { Map::empty() } else { state_map(values.drop_last()).insert(values.last().0, Some(values.last().1)) }
}

/// One more entry of the journal has arrived.
pub open spec fn counted(c: Core) -> Core {
    match c.phase {
        Phase::Loading(n) => Core { phase: if n == 1 { Phase::Replay } else { Phase::Loading((n - 1) as nat) }, ..c },
        _ => c,
    }
}

/// Whether `m` is refused, and with which code.
pub open spec fn refused(c: Core, m: InMsg) -> Option<nat> {
    let loading = c.phase is Loading;
    match m {
        _ if c.phase is Over => None,
        InMsg::Start { known, values, .. } =>
            if !(c.phase is Start) { Some(violation()) } else if values is None || known == 0 { Some(internal()) } else { None },
        InMsg::Cmd(_) => if loading { None } else { Some(violation()) },
        InMsg::Note(n) => if c.phase is Start { Some(violation()) } else if n is None { Some(internal()) } else { None },
        InMsg::RunAck(id) => if !(c.phase is Live) { Some(violation()) } else {
            match id { None => Some(internal()), Some(i) => if c.proposed.dom().contains(i) { None } else { Some(violation()) } }
        },
        InMsg::Ephemeral(a) => if !(c.phase is Live) { Some(violation()) } else {
            match a { None => Some(internal()), Some((_, None)) => Some(violation()), _ => None }
        },
        InMsg::Other => Some(violation()),
        InMsg::Broken => Some(internal()),
    }
}

/// The notification `m` brings, if any. An acknowledgement stands for the result it acknowledges: "the position
/// previously occupied by the ack is now filled by the `RunCompletionNotificationMessage`".
pub open spec fn note_of(c: Core, m: InMsg) -> Option<Note> {
    if c.phase is Over || refused(c, m) is Some { None } else {
        match m {
            InMsg::Note(Some(n)) => Some(n),
            InMsg::RunAck(Some(i)) => Some(Note { id: NoteId::Completion(i), value: c.proposed[i] }),
            _ => None,
        }
    }
}

/// A message that is not refused.
pub open spec fn accept(c: Core, m: InMsg) -> Core {
    match m {
        _ if c.phase is Over => c,
        InMsg::Start { known, partial, values: Some(vs), tries } =>
            Core { phase: Phase::Loading(known), eager: Eager { partial, values: state_map(vs) }, tried: tries, ..c },
        InMsg::Cmd(h) => counted(Core { replay: c.replay.push(h), ..c }),
        InMsg::Note(Some(n)) => counted(Core { queue: c.queue.push(n), ..c }),
        InMsg::RunAck(Some(i)) => Core {
            queue: c.queue.push(Note { id: NoteId::Completion(i), value: c.proposed[i] }), proposed: c.proposed.remove(i), ..c },
        InMsg::Ephemeral(Some((i, Some(v)))) =>
            if c.reads.dom().contains(i) { Core { reads: c.reads.insert(i, Some(v)), ..c } } else { c },
        _ => c,
    }
}

pub open spec fn receive(c: Core, m: InMsg) -> Core {
    if refused(c, m) is Some { over(c) } else { accept(c, m) }
}

pub open spec fn receive_out(o: Opts, c: Core, m: InMsg) -> Seq<OutMsg> {
    match refused(c, m) { Some(code) => error(o, code), None => seq![] }
}

/// The runtime closes the request stream.
pub open spec fn close(c: Core) -> Core {
    let d = Core { input_closed: true, ..c };
    if c.phase is Start || c.phase is Loading { over(d) } else { d }
}

pub open spec fn close_out(o: Opts, c: Core) -> Seq<OutMsg> {
    if c.phase is Start || c.phase is Loading { error(o, violation()) } else { seq![] }
}

// ---------------------------------------------------------------
// Commands
// ---------------------------------------------------------------

/// What a call asks for. Completion ids are not the caller's: the attempt numbers them.
pub enum Ask {
    /// The input of the invocation.
    Input,
    /// The command `cmd`, with `count` results.
    Issue { cmd: Cmd, count: nat },
    /// A state read: answered at once if the value is known, by a completion otherwise.
    Get { key: Bytes, name: Bytes },
    GetKeys { name: Bytes },
}

/// How many results a command of type `ty` has.
pub open spec fn results(ty: CmdTy) -> nat {
    match ty {
        // the invocation id, then the response
        CmdTy::Call => 2,
        CmdTy::OneWayCall | CmdTy::Sleep | CmdTy::GetPromise | CmdTy::PeekPromise | CmdTy::CompletePromise | CmdTy::Run
        | CmdTy::AttachInvocation | CmdTy::GetInvocationOutput => 1,
        _ => 0,
    }
}

/// A command the program can ask for. The input and the state reads are calls of their own.
pub open spec fn issuable(ask: Ask) -> bool {
    match ask {
        Ask::Issue { cmd, count } => count == results(cmd.ty) && !(cmd.ty is Input) && !eager_ty(cmd.ty)
            && !(cmd.ty is GetLazyState) && !(cmd.ty is GetLazyStateKeys),
        _ => true,
    }
}

pub open spec fn numbered(from: nat, count: nat) -> Seq<nat> {
    Seq::new(count, |i: int| (from + i) as nat)
}

pub open spec fn read_now(key: Bytes, name: Bytes, v: Option<Value>) -> Cmd {
    Cmd { ty: CmdTy::GetEagerState, name, args: seq![Arg::Text(key)], ids: seq![], payload: v, time: 0 }
}
pub open spec fn read_later(key: Bytes, name: Bytes, id: nat) -> Cmd {
    Cmd { ty: CmdTy::GetLazyState, name, args: seq![Arg::Text(key)], ids: seq![id], payload: None, time: 0 }
}
pub open spec fn keys_now(name: Bytes, v: Option<Value>) -> Cmd {
    Cmd { ty: CmdTy::GetEagerStateKeys, name, args: seq![], ids: seq![], payload: v, time: 0 }
}
pub open spec fn keys_later(name: Bytes, id: nat) -> Cmd {
    Cmd { ty: CmdTy::GetLazyStateKeys, name, args: seq![], ids: seq![id], payload: None, time: 0 }
}

/// The cancellation of the invocation `target`.
pub open spec fn cancel_cmd(target: Bytes) -> Cmd {
    Cmd { ty: CmdTy::SendSignal, name: seq![], args: seq![Arg::Text(target), Arg::Num(1)], ids: seq![], payload: Some(Value::Void), time: 0 }
}

pub open spec fn eager_ty(ty: CmdTy) -> bool { ty is GetEagerState || ty is GetEagerStateKeys }

/// Whether a command of type `ty` can stand for the call.
pub open spec fn type_fits(ask: Ask, ty: CmdTy) -> bool {
    match ask {
        Ask::Input => ty is Input,
        Ask::Issue { cmd, .. } => ty == cmd.ty,
        Ask::Get { .. } => ty is GetEagerState || ty is GetLazyState,
        Ask::GetKeys { .. } => ty is GetEagerStateKeys || ty is GetLazyStateKeys,
    }
}

/// The command the call stands for, in the form `held` has.
pub open spec fn wanted(c: Core, ask: Ask, held: Cmd) -> Cmd {
    match ask {
        Ask::Input => Cmd { ty: CmdTy::Input, ..held },
        Ask::Issue { cmd, count } => Cmd { ids: numbered(c.next_cid, count), ..cmd },
        Ask::Get { key, name } => if held.ty is GetEagerState { read_now(key, name, held.payload) } else { read_later(key, name, c.next_cid) },
        Ask::GetKeys { name } => if held.ty is GetEagerStateKeys { keys_now(name, held.payload) } else { keys_later(name, c.next_cid) },
    }
}

/// Two values a replay does not tell apart.
pub open spec fn same_payload(a: Option<Value>, b: Option<Value>, lax: bool) -> bool {
    a == b || (lax && is_octets(a) && is_octets(b))
}

pub open spec fn is_octets(v: Option<Value>) -> bool { v is Some && v->Some_0 is Bytes }

/// Whether the journal's `held` is what the code expects. Which fields count is upstream's `header_eq` (source: code):
/// all but the times, which are read from the clock; for a sleep the name alone; for the input nothing. If payloads are not to be compared, one value
/// passes for another in every command that carries one ("This will disable checking payloads", `NonDeterministicChecksOption`), in a signal too (F7).
pub open spec fn agrees(want: Cmd, held: Cmd, lax: bool) -> bool {
    &&& want.ty == held.ty
    &&& match want.ty {
        CmdTy::Input => true,
        CmdTy::Sleep => want.name == held.name,
        _ => want.name == held.name && want.args == held.args && want.ids == held.ids && same_payload(want.payload, held.payload, lax),
    }
}

/// Why the journal's next command does not answer the call.
pub open spec fn verdict(o: Opts, c: Core, ask: Ask, lax: bool) -> Option<nat> {
    if c.phase is Replay {
        if c.replay.len() == 0 { Some(violation()) }
        else if !type_fits(ask, c.replay[0].ty) { Some(mismatch()) }
        else { match c.replay[0].cmd {
            None => Some(internal()),
            Some(held) =>
                if !agrees(wanted(c, ask, held), held, lax || o.lax) { Some(mismatch()) }
                else if eager_ty(held.ty) && held.payload is None { Some(violation()) }
                else { None },
        } }
    } else if c.phase is Live && !(ask is Input) { None } else { Some(violation()) }
}

/// What the attempt knows of `key` ("Eager state").
pub open spec fn known_value(e: Eager, key: Bytes) -> Option<Value> {
    if e.values.dom().contains(key) {
        match e.values[key] { Some(b) => Some(Value::Bytes(b)), None => Some(Value::Void) }
    } else if e.partial { None } else { Some(Value::Void) }
}

/// `ks` lists the keys that have a value, in order.
pub open spec fn lists_keys(e: Eager, ks: Seq<Bytes>) -> bool {
    &&& forall|k: Bytes| #![trigger ks.contains(k)] ks.contains(k) <==> e.values.dom().contains(k) && e.values[k] is Some
    &&& forall|i: int, j: int| #![trigger ks[i], ks[j]] 0 <= i < j < ks.len() ==> before(ks[i], ks[j])
}

/// The order of octet strings.
pub open spec fn before(a: Bytes, b: Bytes) -> bool
    decreases a.len(),
{
    if b.len() == 0 { false } else if a.len() == 0 { true } else if a[0] != b[0] { a[0] < b[0] } else { before(a.drop_first(), b.drop_first()) }
}

/// The command a call writes once the journal is exhausted.
pub open spec fn writes(c: Core, ask: Ask, used: Cmd) -> bool {
    match ask {
        Ask::Input => false,
        Ask::Issue { .. } => used == wanted(c, ask, used),
        Ask::Get { key, name } => match known_value(c.eager, key) {
            Some(v) => used == read_now(key, name, Some(v)),
            None => used == read_later(key, name, c.next_cid),
        },
        Ask::GetKeys { name } => if c.eager.partial { used == keys_later(name, c.next_cid) }
            else { used == keys_now(name, used.payload) && match used.payload { Some(Value::StateKeys(ks)) => lists_keys(c.eager, ks), _ => false } },
    }
}

/// `used` answers the call: the journal's next command, or the one it writes.
pub open spec fn answers(o: Opts, c: Core, ask: Ask, lax: bool, used: Cmd) -> bool {
    &&& verdict(o, c, ask, lax) is None
    &&& if c.phase is Replay { c.replay[0].cmd == Some(used) } else { writes(c, ask, used) }
}

pub open spec fn result_count(ask: Ask) -> nat {
    match ask { Ask::Input => 0, Ask::Issue { count, .. } => count, _ => 1 }
}

/// The deliveries of `id` with `v` behind them. A second result for a completion id is no completion of a command.
pub open spec fn pushed(ready: Map<NoteId, Seq<Value>>, id: NoteId, v: Value) -> Map<NoteId, Seq<Value>> {
    if !ready.dom().contains(id) { ready.insert(id, seq![v]) } else if is_signal(id) { ready.insert(id, ready[id].push(v)) } else { ready }
}

/// `count` handles more, for the completion ids from `cid`.
pub open spec fn with_handles(m: Map<nat, NoteId>, h: nat, cid: nat, count: nat) -> Map<nat, NoteId>
    decreases count,
{
    if count == 0 { m } else { with_handles(m, h, cid, (count - 1) as nat).insert((h + count - 1) as nat, NoteId::Completion((cid + count - 1) as nat)) }
}

pub open spec fn eager_after(e: Eager, ask: Ask) -> Eager {
    match ask {
        Ask::Issue { cmd, .. } => match cmd.ty {
            CmdTy::SetState => match (cmd.args[0], cmd.payload) {
                (Arg::Text(k), Some(Value::Bytes(v))) => Eager { values: e.values.insert(k, Some(v)), ..e },
                _ => e,
            },
            CmdTy::ClearState => match cmd.args[0] { Arg::Text(k) => Eager { values: e.values.insert(k, None), ..e }, _ => e },
            CmdTy::ClearAllState => Eager { partial: false, values: Map::empty() },
            _ => e,
        },
        _ => e,
    }
}

/// Whether the callee of `ask` is cancelled with the invocation.
pub open spec fn cancels_callee(o: Opts, ask: Ask) -> bool {
    o.implicit && match ask { Ask::Issue { cmd, .. } => (cmd.ty is Call && o.cancel_calls) || (cmd.ty is OneWayCall && o.cancel_sends), _ => false }
}

pub open spec fn has_note(c: Core, id: NoteId) -> bool {
    c.ready.dom().contains(id) || exists|i: int| 0 <= i < c.queue.len() && (#[trigger] c.queue[i]).id == id
}

/// The journal moves past its next command.
pub open spec fn popped(c: Core) -> Core {
    if c.phase is Replay {
        Core { replay: c.replay.drop_first(), phase: if c.replay.len() == 1 { Phase::Live } else { Phase::Replay }, ..c }
    } else { c }
}

/// The call has been answered by `used`.
pub open spec fn issued(o: Opts, c: Core, ask: Ask, used: Cmd) -> Core {
    let n = result_count(ask);
    let h = c.next_handle;
    let id = NoteId::Completion(c.next_cid);
    Core {
        handles: with_handles(c.handles, h, c.next_cid, n),
        next_handle: h + n,
        next_cid: c.next_cid + n,
        ready: if eager_ty(used.ty) { pushed(c.ready, id, used.payload->Some_0) } else { c.ready },
        children: if cancels_callee(o, ask) { c.children.push(Child { handle: h, id: None }) } else { c.children },
        eager: eager_after(c.eager, ask),
        runs: if used.ty is Run && !has_note(c, id) { c.runs.insert(h, false) } else { c.runs },
        tried: if c.phase is Live { untried() } else { c.tried },
        ..popped(c)
    }
}

pub open spec fn issued_out(c: Core, used: Cmd) -> Seq<OutMsg> {
    if c.phase is Live { seq![OutMsg::Cmd(used)] } else { seq![] }
}

/// A handle for a signal: by name, or an awakeable's, by the next free index.
pub open spec fn listen(c: Core, name: Option<Bytes>) -> Core {
    let id = match name { Some(n) => NoteId::Named(n), None => NoteId::Signal(c.next_sid) };
    Core {
        handles: c.handles.insert(c.next_handle, id), next_handle: c.next_handle + 1,
        next_sid: if name is None { c.next_sid + 1 } else { c.next_sid }, ..c
    }
}

// ---------------------------------------------------------------
// The await point
// ---------------------------------------------------------------

/// Where a future stands: `Cut` when a combinator below has settled, so that control goes back to the program.
pub enum Res { Pending, Done(bool), Cut }

pub open spec fn state_of(c: Core, h: nat) -> Res {
    if c.handles.dom().contains(h) && c.ready.dom().contains(c.handles[h]) { Res::Done(!(c.ready[c.handles[h]][0] is Failure)) } else { Res::Pending }
}

/// Where a combinator stands, from where its children stand ("JavaScript-style promise combinator semantics").
pub open spec fn settle(f: Fut, rs: Seq<Res>) -> Res {
    let cut = exists|i: int| 0 <= i < rs.len() && #[trigger] rs[i] is Cut;
    match f {
        Fut::One(_) => Res::Pending,
        Fut::First(_) | Fut::Unknown(_) => if exists|i: int| 0 <= i < rs.len() && !(#[trigger] rs[i] is Pending) { Res::Cut } else { Res::Pending },
        Fut::All(_) =>
            if cut { Res::Cut } else if forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i] is Done { Res::Done(true) } else { Res::Pending },
        Fut::Any(_) =>
            if cut || exists|i: int| 0 <= i < rs.len() && #[trigger] rs[i] == Res::Done(true) { Res::Cut }
            else if forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i] == Res::Done(false) { Res::Done(false) } else { Res::Pending },
        Fut::Every(_) =>
            if cut || exists|i: int| 0 <= i < rs.len() && #[trigger] rs[i] == Res::Done(false) { Res::Cut }
            else if forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i] == Res::Done(true) { Res::Done(true) } else { Res::Pending },
    }
}

/// Whether control goes back to the program.
pub open spec fn eval(c: Core, f: Fut) -> Res
    decreases f,
{
    match f {
        Fut::One(h) => state_of(c, h),
        Fut::First(fs) | Fut::Unknown(fs) | Fut::All(fs) | Fut::Any(fs) | Fut::Every(fs) => settle(f, evals(c, fs)),
    }
}

pub open spec fn evals(c: Core, fs: Seq<Fut>) -> Seq<Res>
    decreases fs,
{
    if fs.len() == 0 { seq![] } else { evals(c, fs.drop_last()).push(eval(c, fs.last())) }
}

pub proof fn lemma_evals(c: Core, fs: Seq<Fut>)
    ensures evals(c, fs).len() == fs.len(), forall|i: int| 0 <= i < fs.len() ==> #[trigger] evals(c, fs)[i] == eval(c, fs[i]),
    decreases fs.len(),
{
    if fs.len() > 0 { lemma_evals(c, fs.drop_last()); }
}

/// Where `h` will stand once the runtime has acknowledged the results of runs that it was sent.
pub open spec fn state_acked(c: Core, h: nat) -> Res {
    match state_of(c, h) {
        Res::Pending => if c.handles.dom().contains(h) {
            match c.handles[h] { NoteId::Completion(i) if c.proposed.dom().contains(i) => Res::Done(!(c.proposed[i] is Failure)), _ => Res::Pending }
        } else { Res::Pending },
        r => r,
    }
}

/// Where `f` will stand then. A combinator that settles has settled, though control would go back to the program.
pub open spec fn would(c: Core, f: Fut) -> Res
    decreases f,
{
    match f {
        Fut::One(h) => state_acked(c, h),
        Fut::First(fs) | Fut::Unknown(fs) | Fut::All(fs) | Fut::Any(fs) | Fut::Every(fs) => uncut(f, settle(f, woulds(c, fs))),
    }
}

pub open spec fn woulds(c: Core, fs: Seq<Fut>) -> Seq<Res>
    decreases fs,
{
    if fs.len() == 0 { seq![] } else { woulds(c, fs.drop_last()).push(would(c, fs.last())) }
}

/// A combinator over children of which none has cut it short gives control back as soon as one decides it.
pub open spec fn uncut(f: Fut, r: Res) -> Res { if r is Cut { Res::Done(!(f is Every)) } else { r } }

pub open spec fn leaf(f: Fut, h: nat) -> bool
    decreases f,
{
    match f {
        Fut::One(g) => g == h,
        Fut::First(fs) => exists|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h),
        Fut::Unknown(fs) => exists|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h),
        Fut::All(fs) => exists|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h),
        Fut::Any(fs) => exists|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h),
        Fut::Every(fs) => exists|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h),
    }
}

/// The await point moves past the next notification.
pub open spec fn look(c: Core) -> Core {
    Core { ready: pushed(c.ready, c.queue[0].id, c.queue[0].value), queue: c.queue.drop_first(), ..c }
}

/// A cancel signal has been seen and the program not told: it is told before anything else.
pub open spec fn cancelling(o: Opts, c: Core) -> bool {
    o.implicit && c.ready.dom().contains(cancel_id())
}

/// The first child whose invocation id is unknown (their number if there is none).
pub open spec fn unknown_child(cs: Seq<Child>) -> int
    decreases cs.len(),
{
    if cs.len() == 0 || cs[0].id is None { 0 } else { 1 + unknown_child(cs.drop_first()) }
}

pub enum Turn {
    /// Move past the next notification.
    Look,
    /// Note the invocation id of a child.
    Learn(int, Bytes),
    /// Cancel the first child.
    Kill(Bytes),
    /// The future has settled, or part of it.
    Ready,
    /// Tell the program that the invocation is cancelled.
    Cancelled,
    /// Nothing more can be done with what has arrived.
    Stuck,
    Fail(nat),
}

pub open spec fn cancel_ask(target: Bytes) -> Ask { Ask::Issue { cmd: cancel_cmd(target), count: 0 } }

/// What the await point `f` calls for next. One notification is looked at at a time, so the answer does not depend on
/// how many have arrived.
pub open spec fn turn(o: Opts, c: Core, f: Fut) -> Turn {
    let more = if c.queue.len() > 0 { Turn::Look } else if c.phase is Replay { Turn::Fail(mismatch()) } else { Turn::Stuck };
    if !runs_code(c) { Turn::Fail(violation()) }
    else if cancelling(o, c) {
        let i = unknown_child(c.children);
        if i < c.children.len() {
            let h = c.children[i].handle;
            if state_of(c, h) is Pending { more } else {
                match c.ready[c.handles[h]][0] { Value::InvocationId(t) => Turn::Learn(i, t), _ => Turn::Fail(violation()) }
            }
        } else if c.children.len() > 0 {
            let t = c.children[0].id->Some_0;
            match verdict(o, c, cancel_ask(t), false) { Some(code) => Turn::Fail(code), None => Turn::Kill(t) }
        } else { Turn::Cancelled }
    } else if !(eval(c, f) is Pending) { Turn::Ready }
    else { more }
}

/// The command that cancels a child: the journal's next one on replay.
pub open spec fn kill_cmd(c: Core, target: Bytes) -> Cmd { if c.phase is Replay { c.replay[0].cmd->Some_0 } else { cancel_cmd(target) } }

pub open spec fn moves(t: Turn) -> bool { t is Look || t is Learn || t is Kill }

/// A turn that keeps control.
pub open spec fn go(o: Opts, c: Core, f: Fut) -> Core {
    match turn(o, c, f) {
        Turn::Look => look(c),
        Turn::Learn(i, t) => Core { children: c.children.update(i, Child { id: Some(t), ..c.children[i] }), ..c },
        Turn::Kill(t) => Core { children: c.children.drop_first(), ..issued(o, c, cancel_ask(t), kill_cmd(c, t)) },
        _ => c,
    }
}

pub open spec fn go_out(o: Opts, c: Core, f: Fut) -> Seq<OutMsg> {
    match turn(o, c, f) { Turn::Kill(t) => issued_out(c, kill_cmd(c, t)), _ => seq![] }
}

/// `n` such turns.
pub open spec fn goes(o: Opts, c: Core, f: Fut, n: nat) -> Core
    decreases n,
{
    if n == 0 { c } else { go(o, goes(o, c, f, (n - 1) as nat), f) }
}

pub open spec fn goes_out(o: Opts, c: Core, f: Fut, n: nat) -> Seq<OutMsg>
    decreases n,
{
    if n == 0 { seq![] } else { goes_out(o, c, f, (n - 1) as nat) + go_out(o, goes(o, c, f, (n - 1) as nat), f) }
}

/// The first `n` turns all keep control.
pub open spec fn keeps(o: Opts, c: Core, f: Fut, n: nat) -> bool {
    forall|k: nat| k < n ==> moves(#[trigger] turn(o, goes(o, c, f, k), f))
}

/// How a call at an await point returns.
pub enum End {
    Ready,
    Cancelled,
    /// The closure of a run must be executed.
    Run(nat),
    /// Input, or the result of a run, is awaited; the runtime may be told what for.
    Wait { input: bool, run: bool, hint: Option<(Tree, bool)> },
    Suspend(Tree),
    /// An ephemeral read has been answered.
    Read(nat),
    Fail(nat),
}

/// What the await point waits for now: the invocation id of a child, or `f`.
pub open spec fn target(o: Opts, c: Core, f: Fut) -> Fut {
    if cancelling(o, c) { Fut::One(c.children[unknown_child(c.children)].handle) } else { f }
}

pub open spec fn awaited(o: Opts, c: Core, f: Fut, h: nat) -> bool { leaf(target(o, c, f), h) && state_of(c, h) is Pending }

/// What is awaited at `f`, with the signal that would end the wait. If nothing else is awaited, that signal alone (source: code).
pub open spec fn with_cancel(o: Opts, f: Fut) -> Fut {
    let cancel = Fut::One(cancel_handle());
    if !o.implicit { f } else if f == Fut::First(seq![]) { Fut::First(seq![cancel]) } else { Fut::First(seq![f, cancel]) }
}

pub open spec fn watch(o: Opts, c: Core, f: Fut) -> Fut { if cancelling(o, c) { target(o, c, f) } else { with_cancel(o, f) } }

pub open spec fn reading(c: Core) -> bool { exists|i: nat| #[trigger] c.reads.dom().contains(i) && c.reads[i] is None }

pub open spec fn running(o: Opts, c: Core, f: Fut) -> bool { exists|h: nat| #[trigger] awaited(o, c, f, h) && c.runs.dom().contains(h) && c.runs[h] }

pub open spec fn startable(o: Opts, c: Core, f: Fut) -> bool { exists|h: nat| #[trigger] awaited(o, c, f, h) && c.runs.dom().contains(h) && !c.runs[h] }

/// `id` is one of the ids of the tree `t`.
pub open spec fn names(t: Tree, id: NoteId) -> bool
    decreases t,
{
    ||| match id { NoteId::Completion(i) => t.completions.contains(i), NoteId::Signal(i) => t.signals.contains(i), NoteId::Named(n) => t.names.contains(n) }
    ||| exists|j: int| 0 <= j < t.nested.len() && names(#[trigger] t.nested[j], id)
}

pub open spec fn blank(kind: nat) -> Tree { Tree { kind, completions: seq![], signals: seq![], names: seq![], nested: seq![] } }

/// `t` with the id of the handle `h`, if it has one.
pub open spec fn noted(t: Tree, m: Map<nat, NoteId>, h: nat) -> Tree {
    if !m.dom().contains(h) { t } else {
        match m[h] {
            NoteId::Completion(i) => Tree { completions: t.completions.push(i), ..t },
            NoteId::Signal(i) => Tree { signals: t.signals.push(i), ..t },
            NoteId::Named(n) => Tree { names: t.names.push(n), ..t },
        }
    }
}

/// A future as a message has it ("Future", `CombinatorType`): a combinator has the ids of its leaves, and its other children nested.
pub open spec fn wire(m: Map<nat, NoteId>, f: Fut) -> Tree
    decreases f,
{
    match f {
        Fut::One(h) => noted(blank(1), m, h),
        Fut::Unknown(fs) => wires(m, 0, fs),
        Fut::First(fs) => wires(m, 1, fs),
        Fut::All(fs) => wires(m, 2, fs),
        Fut::Any(fs) => wires(m, 3, fs),
        Fut::Every(fs) => wires(m, 4, fs),
    }
}

pub open spec fn wires(m: Map<nat, NoteId>, kind: nat, fs: Seq<Fut>) -> Tree
    decreases fs,
{
    if fs.len() == 0 { blank(kind) } else {
        let t = wires(m, kind, fs.drop_last());
        match fs.last() { Fut::One(h) => noted(t, m, h), _ => Tree { nested: t.nested.push(wire(m, fs.last())), ..t } }
    }
}

/// `d` knows all that `c` knows.
pub open spec fn later(c: Core, d: Core) -> bool {
    forall|h: nat| (#[trigger] state_of(c, h)) is Done ==> state_of(d, h) == state_of(c, h)
}

pub open spec fn children(f: Fut) -> Seq<Fut> {
    match f { Fut::One(_) => seq![], Fut::First(fs) | Fut::All(fs) | Fut::Any(fs) | Fut::Every(fs) | Fut::Unknown(fs) => fs }
}

/// The runtime reads the combinators of `f` and `g` alike (`CombinatorType`): "COMBINATOR_TYPE_UNKNOWN" is to "be treated as FIRST_COMPLETED".
pub open spec fn reads_alike(f: Fut, g: Fut) -> bool {
    match f {
        Fut::One(_) => false,
        Fut::First(_) | Fut::Unknown(_) => g is First || g is Unknown,
        Fut::All(_) => g is All,
        Fut::Any(_) => g is Any,
        Fut::Every(_) => g is Every,
    }
}

/// A child of `f` that stands at `r` has settled, and `f` waits for the others all the same.
pub open spec fn spent(f: Fut, r: Res) -> bool {
    match f { Fut::All(_) => r is Done, Fut::Any(_) => r == Res::Done(false), Fut::Every(_) => r == Res::Done(true), _ => false }
}

/// `g` is what is left of `f` without the nodes that have settled: the same combinator, over what is left of each of the other children. The SDK
/// "will shave off the tree the Completed nodes, and propagate back the remaining part of the future tree"; the children are "conceptually sets".
pub open spec fn shaved(c: Core, f: Fut, g: Fut) -> bool
    decreases f,
{
    if f is One { g == f } else {
        let fs = children(f);
        let gs = children(g);
        &&& reads_alike(f, g)
        &&& forall|y: Fut| #[trigger] gs.contains(y) ==> exists|x: Fut| #[trigger] fs.contains(x) && !spent(f, eval(c, x)) && shaved(c, x, y)
        &&& forall|x: Fut| #[trigger] fs.contains(x) && !spent(f, eval(c, x)) ==> exists|y: Fut| #[trigger] gs.contains(y) && shaved(c, x, y)
    }
}

/// `g` is `w` without what has settled, with the combinators of `w`. From `c` on it gives control back exactly when `w` does.
pub open spec fn trims(c: Core, w: Fut, g: Fut) -> bool {
    &&& forall|h: nat| #[trigger] leaf(g, h) <==> leaf(w, h) && state_of(c, h) is Pending
    &&& forall|d: Core| #[trigger] later(c, d) ==> eval(d, g) == eval(d, w)
    &&& shaved(c, w, g)
}

/// `t` tells the runtime what the await point waits for: "a `SuspensionMessage` describing the await point as a tree of future combinators".
/// It names the notifications awaited, and the cancellation if that would end the await, and nothing else; it combines them as the await
/// does; and it settles when the await does: "The runtime resumes the invocation as soon as it has enough new notifications to potentially
/// unblock the await point".
pub open spec fn describes(o: Opts, c: Core, f: Fut, t: Tree) -> bool {
    &&& forall|id: NoteId| #[trigger] names(t, id) <==> (exists|h: nat| #[trigger] awaited(o, c, f, h) && c.handles.dom().contains(h) && c.handles[h] == id)
            || o.implicit && !cancelling(o, c) && id == cancel_id()
    &&& exists|g: Fut| #[trigger] trims(c, watch(o, c, f), g) && t == wire(c.handles, g)
}

/// The attempt is not idle: it executes a closure, or the acknowledgements that are to come settle the await. The document speaks only of the
/// closures that are awaited: "true if any of the notifications the SDK is awaiting on are side effects the SDK is currently executing". The
/// code counts them all, and the acknowledgements (source: code).
pub open spec fn busy(o: Opts, c: Core, f: Fut) -> bool {
    (exists|h: nat| #[trigger] c.runs.dom().contains(h) && c.runs[h]) || would(c, watch(o, c, f)) is Done
}

/// Whether the runtime is told what the await waits for, while the attempt goes on.
pub open spec fn hinted(o: Opts, c: Core, f: Fut) -> bool {
    &&& o.ver >= 7 && exists|h: nat| #[trigger] leaf(watch(o, c, f), h) && state_of(c, h) is Pending
    &&& match o.hints { Hints::Always => true, Hints::WhenIdle => !busy(o, c, f), Hints::Never => false }
}

pub open spec fn hint_ok(o: Opts, c: Core, f: Fut, hint: Option<(Tree, bool)>) -> bool {
    match hint { Some((t, b)) => hinted(o, c, f) && describes(o, c, f, t) && b == busy(o, c, f), None => !hinted(o, c, f) }
}

/// `e` is how the call returns from `c`, where no turn keeps control.
pub open spec fn ends(o: Opts, c: Core, f: Fut, e: End) -> bool {
    match turn(o, c, f) {
        Turn::Ready => e is Ready,
        Turn::Cancelled => e is Cancelled,
        Turn::Fail(code) => e == End::Fail(code),
        Turn::Stuck =>
            if startable(o, c, f) { match e { End::Run(h) => awaited(o, c, f, h) && c.runs.dom().contains(h) && !c.runs[h], _ => false } }
            else if !c.input_closed { match e { End::Wait { input, run, hint } => input && run == running(o, c, f) && hint_ok(o, c, f, hint), _ => false } }
            else if reading(c) { e == End::Fail(internal()) }
            else if running(o, c, f) { e == (End::Wait { input: false, run: true, hint: None }) }
            else { match e { End::Suspend(t) => describes(o, c, f, t), _ => false } },
        _ => false,
    }
}

pub open spec fn ended(c: Core, e: End) -> Core {
    match e {
        End::Cancelled => take(c, cancel_handle()),
        End::Run(h) => Core { runs: c.runs.insert(h, true), ..c },
        End::Suspend(_) | End::Fail(_) => over(c),
        _ => c,
    }
}

pub open spec fn ended_out(o: Opts, e: End) -> Seq<OutMsg> {
    match e {
        End::Wait { hint: Some((t, b)), .. } => seq![OutMsg::AwaitingOn(t, b)],
        End::Suspend(t) => seq![OutMsg::Suspend(t)],
        End::Fail(code) => error(o, code),
        _ => seq![],
    }
}

// ---------------------------------------------------------------
// Taking a result
// ---------------------------------------------------------------

/// The oldest delivery for `h` that no one has taken. While a cancellation is owed the program is shown nothing.
pub open spec fn offer(o: Opts, c: Core, h: nat) -> Option<Value> {
    if !(state_of(c, h) is Pending) && !cancelling(o, c) { Some(c.ready[c.handles[h]][0]) } else { None }
}

/// The delivery is taken, and the handle with it (the cancel handle stays).
pub open spec fn take(c: Core, h: nat) -> Core {
    let id = c.handles[h];
    Core {
        ready: if c.ready[id].len() == 1 { c.ready.remove(id) } else { c.ready.insert(id, c.ready[id].drop_first()) },
        handles: if h == cancel_handle() { c.handles } else { c.handles.remove(h) }, ..c
    }
}

pub open spec fn child_at(cs: Seq<Child>, h: nat) -> int
    decreases cs.len(),
{
    if cs.len() == 0 || cs[0].handle == h { 0 } else { 1 + child_at(cs.drop_first(), h) }
}

/// The program takes the delivery `v` of `h`; if it is a child's invocation id, it is noted.
pub open spec fn took(o: Opts, c: Core, h: nat) -> Core {
    let i = child_at(c.children, h);
    let v = c.ready[c.handles[h]][0];
    if !o.implicit || i >= c.children.len() { take(c, h) } else {
        match v {
            Value::InvocationId(t) => Core { children: c.children.update(i, Child { handle: h, id: Some(t) }), ..take(c, h) },
            _ => over(c),
        }
    }
}

/// The completion for a tracked child's invocation id carries another kind of value (F3).
pub open spec fn take_fails(o: Opts, c: Core, h: nat) -> bool {
    o.implicit && child_at(c.children, h) < c.children.len() && !(c.ready[c.handles[h]][0] is InvocationId)
}

} // verus!
