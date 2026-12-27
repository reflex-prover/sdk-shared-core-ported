# sdk-shared-core: property map

**Shape.** Several nodes: yes (the runtime, and one or more endpoints that run the attempts). Interleaving: no (every call takes `&mut self`
and finishes before it returns). Restart: yes (an attempt can be given up at any time, and the next one reads the journal back).

The row's Property, clause by clause. "Under default VMOptions (`SignalDelivery::Queued`)": the other options are arbitrary in the proof
(`Opts`), and `SignalDelivery::Overwrite` is not modeled. The source is `docs/service-invocation-protocol.md` at the pin, unless a row says
otherwise.

| # | Clause | Source | Model | Conjunct for the port |
|---:|---|---|---|---|
| R1a | every completion and signal is delivered exactly once | "Journal model", "Signals" | `in_order`, `to_its_handle`, `kept` ([props.rs](../../../src/protocol/Restate/props.rs)) | `good`, in `theorem_exec_attempt`: what the program took for an id is a prefix of what arrived for it, a completion id gives one result, a handle but the cancel handle is served once, and what the await point has passed and no one took can still be taken |
| R1b | to its handle | "Journal model" | `to_its_handle` | `good`: the handle was made for the id of the notification it got |
| R1c | in journal order | "Journal model" | `delivered` ([outcome.rs](../../../src/protocol/Restate/outcome.rs)) | `invocation_ok`, in `theorem_exec_restate`: what the program took for an id is a prefix of what the journal has for it |
| R1d | live and on replay | "Run mechanics" | `has(s, i, k) ==> ..` | both theorems speak of every attempt at every endpoint, whatever part of it is a replay |
| R2 | a replay observes the same relative notification order as the live run | "on replay the SDK MUST observe the same relative order it observed when processing"; "the position previously occupied by the ack is now filled by the `RunCompletionNotificationMessage`" | `all_told` ([point.rs](../../../src/protocol/Restate/point.rs)); `replayed` | `good`: what the program is told of its commands, awaits and results (`obs`) follows from the order of the notifications and from what it did. `in_line`: of two attempts at one journal, the later is told the same of these as the earlier, as long as its program does the same and the journal has the commands. **Only for a program that keeps to its await** (`steady`): **`not proved` for any other.** Which programs these are, and what `obs` leaves out, is said [below](#notes) |
| R3a | a replay whose code path diverges emits no further command | "Failures": "`570 JOURNAL_MISMATCH` — the SDK cannot replay the journal because its contents diverge from what user code expects" | `r3`, `silent` | `good`: such an attempt sends nothing but the error, from its first message to its last. `silent`: nothing of it is in the journal |
| R3b | and ends with 570 `JOURNAL_MISMATCH` | the same | `r3` | `good`: the attempt is over, and the one error it sent has code 570. The program is told the same, then and in every later call (`tells_end`, `tells_await`) |

`theorem_exec_attempt` needs nothing of the runtime: `received` is any sequence of messages. `theorem_exec_restate` compares attempts, so
it needs a runtime that does what the protocol documents ([spec.md](spec.md#the-runtime)) and a transport that loses no order.

## Notes

**The handle of the cancellation** is the one handle that is served again, once for each cancellation: signal 1 is built in and has one
handle for the whole invocation.

**A repeated completion.** A second notification with a completion id that has a result is no completion of a command. The first one counts
(fix F5). The documented runtime sends none.

**A state read answered from what the attempt knows** ("Eager state") makes its own completion, which never crosses the stream. `local` holds
these, and `in_order` compares with them. If a runtime sent a completion with the id of such a read as well, R1 would say only that one result was taken
for it. The documented runtime sends none.

**What R2 speaks of** (`obs`, by `observed` in [attempt.rs](../../../src/protocol/Restate/attempt.rs)): the command that answers a call, with the number of its first
handle; the handle of a signal; that an await has settled, or that a cancellation came instead; the answers of `is_completed` and `take_notification`; and that the
program's end was taken. It does not speak of these, some of which differ between a live run and its replay by design:
- `WaitingExternalProgress` and `ExecuteRun`: an attempt that has the result already is not sent away;
- `EphemeralNotificationReady`, and the number and the value of an ephemeral read: the journal does not record them;
- `RunHandle.replayed`: it says whether the journal has the result of the run (the contract of `call`);
- what `state` and `is_ready_to_execute` say of the machine;
- the error, or the suspension, that ends an attempt. R3 and `tells_end` speak of these;
- what is asked about an open await (`meanwhile`). It is always answered no (`told_no`, a part of `r2`).

**`steady`: the program keeps to its await.** `WaitingExternalProgress`, `ExecuteRun` and `EphemeralNotificationReady` send the program away from an await that has
not settled. From then on the await is open, until a call at it says that it has settled or that a cancellation came. While an await is open the program may do only this
(`keeps_await`):
- await the same future again;
- ask `is_completed` or `take_notification` about a handle that settles the await by itself (`settles`): the awaited handle, or one of a race. The answer is no,
  which the open await has said already;
- hand in input or close it, take the output, propose the outcome of a closure, read state without a record of it, take such an answer, or report an error.

**The progress loop of upstream's guide** ([docs/sdk-integration.md, section 5](https://github.com/restatedev/sdk-shared-core/blob/6037dc30cc2aa3c581b28cd84cab153a8da124aa/docs/sdk-integration.md#5--the-progress-loop)) does this. [guide.rs](../../../src/ports/restate/guide.rs)
runs that loop through the endpoint's public functions. `progress_loop` proves that it keeps to its await, whatever comes in between and however often it is sent away, so R2 holds of it. For a loop
that awaits one handle it also proves what the program did there (`loop_acts`), and that this does not show how often it was sent away. So a live run that had to wait and its replay do the same
in the loop, and R2 gives them the same result (`lemma_loop_same`).

The handle of that loop settles its future by itself. Handles that are awaited together (`AllCompleted`, `AllSucceededOrFirstFailed`, `FirstSucceededOrAllFailed`) have no such handle. `settle_loop` is the loop for any future: nothing is
asked between two rounds, and once the await has settled the program may ask about each handle, as the guide says: "The caller drains the leaves that completed". It keeps to its await too.

**`not proved`: R2 for a program that does anything else while an await is open**, after any of the three answers. It issues a command, makes a handle for a signal, ends, awaits another future, or asks about a
handle that does not settle the await by itself, such as one of two that are awaited together. From then on R2 says nothing of this attempt and compares it with no other. The interface shows such a
program how much had arrived by then, which the journal does not record: P9 and P10 of the [recovery paths](recovery-paths.md) show both on upstream. R1 and R3 do not need `steady`. The converse of R3 does.

If an ephemeral answer comes first at an await that was not open and had settled, the program is told nothing of the await, and it is as if it had not awaited (`left_open`). A question that it then asks again counts as one act more
than its replay makes, so R2 compares the two only up to there. This cannot happen in a loop for one handle that asks about it first, as the guide's does.

**What counts as a divergence** (`diverges`, [attempt.rs](../../../src/protocol/Restate/attempt.rs)): the program asks for a command whose type
or header differs from the journal's next one, awaits what nothing in the rest of the journal settles, or ends, while the journal still
holds a command. If a cancellation has arrived and the await must cancel a child, there are two ways to diverge while commands remain
(`turn` in [core.rs](../../../src/protocol/Restate/core.rs)). The remaining notifications may run out before the VM learns the child's invocation id,
or the next command may differ from the required cancellation. Both give 570. A completion with the wrong kind of value gives 571 instead (F3).

**What a replay compares** (`agrees` in [core.rs](../../../src/protocol/Restate/core.rs), `source: code`: upstream's `header_eq`). A program that differs only in what is not compared is not noticed.
- The type of the command: always. Its name, its arguments and its completion ids too, but of a sleep the name alone, and of the input nothing.
- Times: never. Of a state read that the journal answers itself (`GetEagerState`, `GetEagerStateKeys`), not the answer: it is what the program gets.
- A payload: the value of a state, the input of a call or a send, the output, and the outcome that completes an awakeable, a promise or a signal. It is compared, unless the call (`PayloadOptions`) or the options of the machine
  (`PayloadChecksDisabled`) waive its check. Then any value passes for any other. A failure passes only for the same failure, waived or not.

The value of a signal is one of these payloads by fix F7. Upstream at the pin compares it even if the checks are off, so a replay with another value gets 570 there ([findings](findings.md)). The source is upstream's documentation of the option, "This will
disable checking payloads". `sys_complete_signal` takes no `PayloadOptions`, so for a signal only the option of the machine counts. [published.rs](../../../src/ports/restate/published.rs) proves all this of each call that has a payload
(`compared_fixed`, `payloads_fixed`, `failures_fixed`).

**What does not count.** These end a replay too, while the journal still holds a command, and are no divergence (`diverges` is false, `broke` stays `None`). R3b does not speak of them. R3a holds of all of them: the replay writes no command (`journal_first`).
The groups are those of the [recovery paths](recovery-paths.md).
- A call that is refused for what it asks ([spec.md](spec.md#an-attempt)): 500 or 573 (P5). In the port also one for which a counter has no room (T10): 500.
- An error that the host reports. It has the code that the host gives it, which may be 570 (P4).
- **An ephemeral read, `ephemeral_state_get`: 570**, or 573 before version 8 (P5, P6). So not every 570 of a replay is a divergence, and an unchanged program can get this one at the journal it wrote, whether or not it meets the conditions of the converse
  below. One that reads and then sets state succeeds live, and its replay ends at the read. `keeps_await` allows a read at any time. It is not counted because a read asks the journal for nothing and leaves nothing in it, so there is nothing of the
  journal that it could differ from. Upstream's document rules such a program out: an SDK "MUST only use it in a context where its effect is recorded otherwise, typically within a `ctx.run` closure". The machine asks for a closure to be executed only
  once the journal has no command left, so a read in there is never one of a replay in this sense.
- Taking the answer to an ephemeral read, `take_ephemeral_notification`: 571 (P6). A program that reads before it takes does not come to it, for the read has ended the replay. One that takes without having read gets it, changed or not.
- A message out of place, including a second start in an active attempt (F4), gives 571. A message that makes no sense gives 500 (P1, P8).
- Three faults of the journal itself. A command of the requested type whose body does not decode gives 500. An eager read without a result gives 571.
  A completion for a tracked child's invocation id carrying another kind of value gives 571 when the program takes it or the VM looks it up for cancellation (F3, `take_fails` and `turn`).
  The documented runtime sends none of these.

**The converse**, beyond the row's Property and under conditions (`blamed`, [outcome.rs](../../../src/protocol/Restate/outcome.rs)). Let a later attempt fail with 570 by divergence (`broke`), not by an ephemeral read or an error of the host. Its program did not do what the
program of an earlier attempt did, if
- both kept to their awaits (`steady`);
- the journal had as many commands when the later one began as when the earlier one stopped being current; and
- the earlier one had used all of these.

"Did what the earlier one did" is `repeats`: the same acts, times apart, up to and with the one that failed. It compares what `obs` has, so not an await that was still open when the earlier attempt ended.
Without the first condition the converse is false: a program that goes on past an await that has not settled is refused with 570 when it is replayed, unchanged, at the journal it wrote (P9). Upstream takes it that no program does this.
Nothing is claimed where one of the other two does not hold.

[contracts.rs](../../../src/ports/restate/contracts.rs) states the contract of each public function and both theorems again, with their premises
written out. [published.rs](../../../src/ports/restate/published.rs) says what the definitions in them mean.

Every clause is proved but R2 for the programs marked `not proved` above.
