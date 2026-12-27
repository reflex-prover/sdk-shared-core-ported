# sdk-shared-core: the specification

**Not reviewed by a person.**

The model is `src/protocol/Restate/`: one invocation of the Restate service protocol, seen from the SDK. It is new. Its source is
`docs/service-invocation-protocol.md` at the pin; what the document leaves open and the code decides is marked `source: code`.

| File | What it states | Source |
|---|---|---|
| `types.rs` | The messages, commands and notifications as values; the options | "Message types", "Notification shape", "Commands" |
| `core.rs` | What one attempt holds, and what each message and each call does to it | below |
| `attempt.rs` | An attempt with its history; the actions; what counts as a divergence | "Failures" |
| `props.rs` | R1, R2 and R3 of an attempt, over its history. R2 only of a program that keeps to its await (`keeps_await` in `attempt.rs`) | "Journal model", "Failures"; `docs/sdk-integration.md`, section 5 |
| `point.rs` | What the program is told, as a function of the order of the notifications and of what it did | "Journal model" |
| `inv.rs`, `step.rs` | The invariant, and that every action keeps it | |
| `pair.rs`, `blame.rs` | Two attempts at one journal; who is to blame for a 570 | |
| `runtime.rs`, `hear.rs` | The runtime, its journal and its streams; what an attempt knows of them | "Journal model", "Run mechanics", "Stream lifecycle" |
| `system.rs`, `outcome.rs` | The runtime and any number of endpoints over a network; the property of a whole invocation | |
| `proto.rs` | The model as a ghost-log protocol, and `theorem_model` | |
| `example.rs` | Three attempts at one journal: live, which has to wait and asks while it does, replay, which is told the same, and a program that has changed | |

## An attempt

The state (`Core`) has the part of the journal that no call has matched, the notifications behind the await point, the results before it that no
one took, the handles, the children to cancel, the state the attempt knows, the runs and the ephemeral reads. The history (`Attempt`) has
everything that crossed the attempt's boundary, on both sides.

| Action | Guard | Source |
|---|---|---|
| `Receive` | None: any message. One that is out of place ends the attempt with 571, one that makes no sense with 500 | "Stream lifecycle", "Failures" |
| `CloseInput` | None. Inside the journal it ends the attempt with 571 | "Stream lifecycle" |
| `Ask` | The journal has come. `used` is the journal's next command, if there is one and it agrees; else the command the call stands for, which is sent. If the journal's command does not agree, the attempt ends with 570 | "Journal model", "Failures" |
| `Listen` | The journal has come | "Signals", "Awakeable identifier" |
| `Poll` | One call at an await point. A turn looks at one more notification, learns the id of a child, or cancels a child; then the call returns: the future has settled, the cancellation is told, a run is to be executed, there is more to wait for, or the attempt suspends | "Suspension and await tracking", "Run mechanics" |
| `Take`, `Peek` | The journal has come. They answer with the oldest result of the handle's id that no one took | "Journal model" |
| `Stop` | If the journal has commands left, 570 | "Stream lifecycle", "Failures" |
| `Propose` | The run is in progress | "Run mechanics" |
| `Read`, `TakeRead` | The journal has come. A read while the journal still holds a command ends the attempt with 570, though it is no [divergence](property-map.md#notes); the code is `source: code` | "Ephemeral commands": "only in the PROCESSING phase" |
| `Raise` | None. The host, or a check of arguments, ends the attempt with an error | `source: code` |

**A suspension** (`describes`), and an `AwaitingOnMessage`: "a tree of future combinators". It is the program's future without the parts that have settled (`shaved`), together with the cancellation signal if
that would end the wait (`with_cancel`; if nothing else is awaited, that signal alone, `source: code`). So it has the combinators of the future, each over what is left of those of its children that have not settled, and it names every notification that the program waits for and no other.
The runtime reads each combinator by its name, so another tree over the same names can keep an invocation asleep, or wake it for nothing. Free are only the order and the number of the children, which upstream calls "conceptually
sets", and whether a race is called `UNKNOWN`, which `protocol.proto` tells the runtime to treat as `FIRST_COMPLETED`. This is stricter than what the runtime can tell apart: a race of one child may not be told as
that child. The tree also gives control back whenever the await does (`trims`): the SDK returns to the program as soon as a nested combinator settles, which the runtime need not know.

An `AwaitingOnMessage` also says whether the attempt is
busy (`busy`), and the option `hints` decides whether it is sent (`source: code`). The document's flag is about the closures that are awaited; the code counts every closure that executes, and the acks that would settle the await.

**An error** (`ErrorMessage`) ends the attempt. Its code, its behavior and its delay are in the model. Every later call of the program returns the same three. From version 7 on,
the option `journal_mismatch_retry_behavior` decides the behavior of every error with code 570, whoever reports it; before, the error keeps the behavior it has, which is `RETRY` for those of the state machine (`source: code`). A refused
call in an attempt without an error reports the first of these that holds (`roomy`, `bar`, `refusal`, `source: code`): no room in a counter, 500; an argument that no command carries, 500; a feature that the version
lacks, 573; a time out of range, 500; the attempt is over, 598; it has not begun, or it asks for the input and is past its journal, 571.

**Which calls are refused for what they ask** (`bar`), whatever the journal holds next. The versions are those of `ServiceProtocolVersion` in `protocol.proto`; the 500s are `source: code`.

| Refused | Code |
|---|---|
| A call or a send with a scope or a limit key, or an attach or output query whose target has a scope, before version 7 | 573 |
| A call or a send with a deployment affinity, before version 9 | 573 |
| A failure with metadata, as the outcome of an awakeable, a signal, a promise, the invocation or a closure, before version 6 | 573 |
| The outcome of a closure whose policy may pause, and an error of the host that asks for more than a retry, before version 7 | 573 |
| An ephemeral read, before version 8 | 573 |
| An empty idempotency key, scope or limit key | 500 |
| A time or a delay that does not fit in 64 bits | 500 |

Upstream does not look at the error inside a closure that failed. If that error asks for a pause and the policy says to retry, it goes out as it is before version 7 too, with code 570 like with any other (`source: code`; `diff.sh` runs
both), although the documentation of `Error::with_should_pause` says "Requires service protocol V7 or newer", and that of `JournalMismatchRetryBehavior` that a 570 follows the retry policy on older versions.
`ErrorMessage.behavior` is new in version 7, so an older runtime does not read it and retries.

No other call for a command is refused for what it asks, in any version. The cancellation of another invocation is one of those: `protocol.proto` has it since version 5, the first that the SDK speaks.

**After the end** (`source: code`). An attempt that suspended, or that the program ended, is over without an error, and stays so. `sys_end` and `propose_run_completion` return `Ok`; every other call that can
fail is refused, with 598 unless it has a reason of its own; and whether there is room is what it was before the end (`same_room`). Taking the output, closing the input and asking whether a handle is completed change
nothing. Neither does a notification, an ack or the answer to an ephemeral read, which the runtime may have sent before it knew of the end. Only a frame that is out of place then, a command for example,
gives the attempt an error: the first such frame does, 571, or 500 if it does not decode (`late`, `late_error`). That error is returned to the program from then on, and is not sent, for the last message has gone.

**A closure that failed** is for the host's policy to judge (`settles_run`, `source: code`). The policy is asked about the tries since the last entry of the journal, which `StartMessage` counts, and the one that has just failed.
Once the attempt has added an entry it counts from one again (`tried`). An outcome that is handed in while the journal still holds a command is ignored: `propose_run_completion` returns `Ok` and nothing is written (`proposed_it`,
`source: code`), unless the outcome is refused for what it asks. A host that executes a closure only when it is told to does not come to this.

**What is proved of an attempt** (`lemma_step`, `lemma_good`). In every state of every run `good` holds: R1, R2 and R3 of the
[property map](property-map.md), for one attempt and any runtime.

## The runtime

`Begin` starts an attempt at an endpoint, `Feed` passes it the next entry of the journal, `Append` adds a completion or a signal, `Answer` answers an ephemeral
read, and `Take` takes the next message of the current attempt: a command goes to the journal, a proposed run result too. The entry that
records the result of a run goes to the stream that proposed it as an ack, and to every later one as the completion: "the position
previously occupied by the ack is now filled by the `RunCompletionNotificationMessage`".

Only the last stream is current. The runtime takes nothing from an earlier one, but its attempt may still run. When a new attempt starts, what results
come, in which order, how much of the journal is passed on and when, are all open.

**What is proved of the whole** (`theorem_model`): in every state of every run `invocation_ok` holds.

## Choices

- **A replay is an attempt like any other.** There is no mode for it: the attempt matches what the journal has and then goes on. R3 speaks of the
  journal's commands (`given`), not of a flag of the code.
- **The program sees no result while a cancellation is owed to it** (`offer`). The document says nothing about it. Without the rule R2 is false: that is finding F1. The
  fix is the one of upstream's pull request 134, and it also covers the handle of the cancellation itself.
- **An early end is a mismatch.** The definition of 570 fits it and that of 571 does not: every message was expected, and the program's code differs.
- **Cancelling a child during replay** (`turn`). While commands remain, the await diverges with 570 if it runs out of notifications before learning a needed invocation id or if the next command differs from the required cancellation.
- **A second start is out of place** (`refused`, F4). The protocol starts each stream once. A second `StartMessage` during an attempt ends it with 571 before it can replace the state.
- **The first completion of an id counts.** The document gives a completion one result.
- **The value of a signal is a payload** (`cancel_cmd`, `agrees`). `NonDeterministicChecksOption::PayloadChecksDisabled` "will disable checking payloads (state values, rpc request, complete awakeable value), but will still check all the other commands
  parameters". The list has neither the signal nor the promise and the output, and upstream passes over the last two. Its pull request 136 does the same for the signal: that is finding F7.
- **A key that was cleared is not listed.** "Eager state": the SDK keeps its map up to date with the commands it sends.
- **Endpoints are nodes.** Attempts that may run at the same time, an old one that is still busy and its successor, are at different endpoints.

## Assumptions and omissions

- **The runtime follows the document**, where two attempts are compared (`theorem_exec_restate`). Restate's server is not part of the case, and nothing is
  claimed of it. `theorem_exec_attempt` does not need this.
- **`steady`:** R2, and the converse of R3, are for programs that keep to their awaits. Once an await has sent the program away (`WaitingExternalProgress`, `ExecuteRun`, or `EphemeralNotificationReady` before it has settled), the
  program only repeats it, or asks about a handle that settles it by itself, until it is told that the await has settled or that a cancellation came. The progress loop of upstream's `docs/sdk-integration.md` is such a program
  (`guide.rs`). R2 is **`not proved`** for one that issues a command, makes a handle for a signal, ends, awaits another future, or asks about one of several handles that are awaited together, before that ([property map](property-map.md#notes)).
- **What R2 leaves out:** `WaitingExternalProgress`, `ExecuteRun`, ephemeral reads, `RunHandle.replayed`, `state` and `is_ready_to_execute`, some of which a replay answers otherwise by design, and the errors and suspensions that end an attempt.
- **A 570 of an unchanged program:** a program that does not keep to its awaits can get one by divergence at the journal it wrote. Others get none *by divergence*, under the conditions that the [property map](property-map.md#notes) names.
  But an ephemeral read while the journal still holds a command ends a replay with 570 too, whatever the program. One that calls `ephemeral_state_get` and then sets state succeeds live, and gets 570 at the read when it is replayed, unchanged, at
  the journal it wrote (P6 of the [recovery paths](recovery-paths.md)). The document forbids such a program: "the SDK MUST only use it in a context where its effect is recorded otherwise, typically within a `ctx.run` closure". The machine asks for a
  closure to be executed only when the journal has no command left, so a read in there does not meet this.
- **Divergences that cannot be seen:** a program whose commands differ only in what a replay does not compare goes on as if nothing had changed: in a time, or in a value whose check is waived, that of a signal included
  ([the full list](property-map.md#notes)). Upstream at the pin does see another value of a signal, with the checks off too, and ends such a replay with 570 (F7).
- **A refused call is no divergence**, and an ephemeral read in a replay is none either (above). A replay in which a call is refused for what it asks, or in which the host reports an error, ends with the code of that error, even if the journal holds
  another command there. It writes no command either. The same holds of three journal faults. A command of the right type whose body does not decode ends the replay with 500. An eager read without a result gives 571.
  A completion for a tracked child's invocation id that carries another kind of value gives 571 when the program takes it (`take_fails`) or the VM needs it for cancellation (`turn`, F3). The documented runtime sends none of these.
- **Command acks** ("Any command MAY set the `REQUESTED_ACK` flag"): the `CoreVM` asks for none, so a command of the model has no such flag, and a `CommandAckMessage` that arrives is out of place (571).
- **`SignalDelivery::Overwrite`** is not modeled, and `VMOptions::signal_delivery` is not ported.
- **All attempts have one protocol version and the same options.** An invocation that is resumed by another version of the SDK is not covered.
- **Errors of the host** may have any code. So may the error of a closure that failed. A 570 that the host reports itself is no divergence.
- **The policy of retries is the host's:** it is any function of the tries. Its arithmetic (`src/retries.rs`) is not ported.
- **Choices of the port that are left open:** which run is executed first if several can be, and which ephemeral answer is told first. Upstream takes both from the order of a hash map.
- **What the program gets from the host's side:** the `code` of a failure is cut to 16 bits, and state keys that are no UTF-8 are replaced, on their way through
  `Value` ([messages.rs](https://github.com/restatedev/sdk-shared-core/blob/6037dc30cc2aa3c581b28cd84cab153a8da124aa/src/service_protocol/messages.rs)). That
  conversion is outside the port.
- **Not in the model:** texts and metadata of errors, the index and name of the command that an `ErrorMessage` points to, what `StartMessage` holds for the program alone (the invocation's id, its key, scope, limit
  key and idempotency key, and the random seed),
  the text of an awakeable's id.
- **Numbers:** handles, completion ids and signal indexes are 32 bits. An attempt that comes near their end ends with 500 (`roomy`); upstream wraps.
- **Liveness is not claimed:** that the program is called again, that an await ends, or that an invocation finishes.
- **Memory:** a call that runs out of memory panics. Verus does not see that.
