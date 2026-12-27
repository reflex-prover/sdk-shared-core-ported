# sdk-shared-core: spec changes

Changes to the specification, the contracts or their views after the first proof of the whole case, each with its reason.

| Change | Reason |
|---|---|
| `refuses`, `barred`, `unfit_args`, `counted_out`: a call is refused only if its arguments, the protocol version or the counters allow it, and never with 570 | Any call could be refused at any time and with any code, so a replay that diverges could end with another code than 570, and a port that refuses every call would have verified |
| `reported`, `reported_error`: the error that `notify_error` sends has the host's code and behavior | It could be reported as another error |
| `proposed_it`, `unready`, `closure_code`: the outcome of a closure is refused only if the run is not in progress or the version lacks something; a failure that ends the attempt has its own code | A successful outcome could be thrown away |
| `read_it`, `read_ends`: an ephemeral read returns a number only if it has an answer or went out | It could return a number although it had ended the attempt |
| `took_it`: `take_notification` fails exactly if the result cannot be given | It could fail and keep the result, or succeed after the attempt had ended |
| `stopped`, `listened`, `read_taken`: the same for `sys_end`, the signal handles and the ephemeral answers | As above |
| `tells_code`: the error that a failed call returns has the code that the attempt ended with | A replay that diverges could tell the runtime 570 and the program something else |
| `describes`: a suspension and an `AwaitingOnMessage` name every notification that the program waits for, and the cancellation signal | The tree could be empty, and the invocation would not be resumed |
| [published.rs](../../../src/ports/restate/published.rs) and [contracts.rs](../../../src/ports/restate/contracts.rs): each definition and each contract is stated a second time | A definition could be changed along with the code |
| `example.rs`: three attempts at one journal | To show that the statements about an attempt are about something. It has attempts only, not a run together with the runtime |

The first eight were found in a round of the wrong-port review that the author of the port did, by reading the contracts. The fourteen ports that led to them, or that test
them, are in [wrong_ports.py](../../../scripts/restate/wrong_ports.py) and [controls.py](../../../scripts/restate/controls.py).

## Review round 1

A fresh reader wrote 26 wrong ports. Verus accepted 12 of them. Each row names the ones that it closes; all 26 are controls now
([review1_ports.py](../../../scripts/restate/review1_ports.py)), and 23 more in `wrong_ports.py` break the same clauses in other ways.

| Accepted wrong port | Change |
|---|---|
| After a 570 every later call says that the attempt is suspended. The end of a failed attempt is a success. After a suspension a call says 570. The outcome of a closure is taken after a failure | `ending`, `ends_once`, `tells_end` in place of `tells_code`: the error that ended an attempt is the last thing it sent, it stays, and every later call returns it, with its code, behavior and delay. No call succeeds after it. After an end without an error, a refused call says 598, and only `sys_end` and `propose_run_completion` may succeed (`stopped`, `proposed_it`) |
| An await that comes too early says that the attempt is suspended | `tells_await`: the same for `do_await`, which had no such clause. 599 comes only with a `SuspensionMessage` |
| With protocol 5 or 6 every outcome of a closure is refused | `propose_bar`, with `RetryPolicy::pauses`: refused below 6 for metadata, below 7 if the policy may pause, and for no other reason |
| What the version lacks fails the invocation for good | `refuses`: the refusal has the behavior `Retry`, no delay, and the code of the first check that fails (`bar`, `refusal`), where it had any code but 570. A call without a reason to be refused is not refused (`asked_it`) |
| A closure's failure that may be tried again is final | `settles_run`, with `RetryPolicy::decides`: the policy is asked about the tries so far (`Core::tried`, `tries_with`), and its answer decides what becomes of the failure: the closure's error with the delay, the same with `Pause`, or the failure as the result. `ErrorMessage` has its delay in the model |
| The hint denies that a closure executes | `busy`, `hinted`, `hint_ok`: the flag of an `AwaitingOnMessage` is exact, and so is whether one is sent (`Opts::hints`) |
| A suspension names an id that nobody awaits | `describes`: the tree names the awaited notifications, the cancellation signal, and nothing else. It is the wire form (`wire`) of what is left of the future, with its combinators, and settles whenever the future does (`trims`) |
| The stream of a failed attempt stays open | `wf_fixed` pins the machine's invariant, and `take_output` says that the output is closed exactly if the attempt is over |
| A run answers without saying whether the journal has its result | The answer to a run, and only that one, is an `Answer::Run` |

Reading the contracts again afterwards showed one more gap, that no port of the round had used: after a bad frame or an early end of the input, the machine could keep another behavior or delay than the
ones it had sent. `Endpoint::kept` now says `ends_once` for every call.

`is_ready_to_execute` returns the error of an attempt that is over, as upstream does, and `state` is ported. The differential test compares both, and what the calls say after the end.

## Review round 2

A second fresh reader wrote 27 wrong ports. Verus accepted 6 of them, all through one gap: the contracts said too little of an attempt that is over without an error. The model keeps nothing of such an
attempt, but the program still sees two things that depend on it: the error that later calls return, and whether there is room for a number.

| Accepted wrong port | Change |
|---|---|
| A result that arrives after a suspension, or an ack that arrives after the program ended, makes later calls fail with 571 | `late`, `late_frame`, `late_error`: `notify_input` says which error the frames leave in an attempt that was over without one. A notification, an ack and the answer to an ephemeral read leave none |
| Closing the input after the end makes later calls fail with 500, or with 570 | `notify_input_closed` leaves the ending of an attempt that is over as it was |
| Asking whether a handle is completed ends the attempt with 598 | `is_completed` leaves the ending as it was |
| After a suspension every call is refused with 500, as if the numbers had been used up | `same_room`, in `ends_once` and `tells_await`: no call changes whether an attempt that is over without an error has room. `take_output` leaves it as it was |

`contracts.rs` and `published.rs` repeat the new clauses. All 27 ports are controls ([review2_ports.py](../../../scripts/restate/review2_ports.py)), together with the reader's nine second versions, in which a helper's
contract is changed along with its code. The reader also tried a port that calls a race `UNKNOWN` when it suspends. It verifies, and it is not wrong: `protocol.proto` tells the runtime to treat that as a race. It is a control that must verify.

**To find gaps of this kind without a reader**, [twins.rs](../../../src/ports/restate/twins.rs) asks two endpoints the same. They look the same: the same state, options, error, room and messages that wait. From the contracts of
`contracts.rs` alone it proves, for each public function, that both answer the same, write the same and look the same afterwards. What a contract leaves open, now or later, makes this fail.
Three choices were excepted: which run is executed first, which ephemeral answer is told first, and the shape of the tree in a suspension or an `AwaitingOnMessage`, whose names must agree (the last one until round 4). Writing it showed three things that the contracts did not say:

| Change | Reason |
|---|---|
| `Journal::did` and `Endpoint::acted` say that the specification allows what is recorded (`may`, `all_may`) | It was asked for when an event is recorded, and not promised to the caller |
| `Endpoint::acted` says that reading messages loses nothing that waits to be sent | Only the messages that were sent were spoken of |
| `take_output` says that nothing waits afterwards | It said what was handed out, not what is left |

More controls in `wrong_ports.py` break the clauses of this round in other ways, or take one clause each out of the contracts or the definitions; `contracts.rs`, `published.rs` or `twins.rs` then fails. The differential
test now also hands in frames, closes the input and asks about handles after the end.

## Review round 3

A third fresh reader wrote 22 wrong ports, and a second version of four of them in which the contract of the changed function is weakened too. Verus accepted 2 of them, through one gap: `published.rs` said which arguments
are refused for calls, sends, attaches, output queries and signals with a name, but not for the cancellation of another invocation, which is a signal by its index.

| Accepted wrong port | Change |
|---|---|
| To cancel another invocation is refused with 573 before version 7. It is refused in every version | `refused_for` and `refusals_of_calls_fixed`: for each call of the program, without a rest that is left out, whether it is refused for what it asks and with which code. `arguments_fixed` states `void_args` and `unfit_args` for any arguments. `refusals_fixed` names the cancellation |

The contract is `protocol.proto`: "New command to cancel invocations" is in the list of version 5, metadata of a failure in that of version 6, scopes and limit keys in that of 7, the affinity in that of 9. The definitions said
`source: code` before. [spec.md](spec.md#an-attempt) now lists the refused calls.

All 26 ports are controls ([review3_ports.py](../../../scripts/restate/review3_ports.py)). Four more in `wrong_ports.py` ("by definition too") change the definition and the code together for the other rows of the list.

Every other definition of the port that `contracts.rs` uses was then compared with its statement in `published.rs`. `void_args` and `unfit_args` were the only two that left out arguments which a call can have.

A sentence was added to the [property map](property-map.md#notes) and to `spec.md`, without a change of the model: a replay in which a call is refused for what it asks ends with the code of the refusal, not with 570.

## Review round 4

A fourth fresh reader wrote 22 wrong ports, and a second version of four of them in which the contract of the changed function is weakened too. Verus accepted 3 of them, through one gap: what a suspension says of an
await inside an await. The model asked that the tree give control back when the await does. The SDK does that as soon as any nested combinator settles, so a race of races, the first success of races and a wait for
all races looked the same, although the runtime, which reads the names, waits for something else each time.

| Accepted wrong port | Change |
|---|---|
| A race of races is suspended as a wait for all of them. So is the first success of races. "All succeed" over "all succeed" is suspended as "all settled" | `shaved`, in `trims` and so in `describes`: the tree has the combinators of the program's future, over what is left of the children that have not settled. The change is in the model, so no port can weaken it along with the code |

The contract is the document, "a `SuspensionMessage` describing the _await point_ as a tree of future combinators", with its table of what each combinator resolves on, and upstream's comment on the function that trims the future: the SDK
"will shave off the tree the Completed nodes, and propagate back the remaining part of the future tree".

The reader proposed to ask instead that the tree also settle as the await does when no combinator is cut short (`would`). That is not enough. `would` counts a race as a success however it ends, so "all succeed" over
races could still be told as "all settled", and the first success of races as a race. Both were tried on the port with that condition, and both verified. They are controls now, and the shape of the tree rejects them.

`twins.rs` had excepted "the shape of the tree in a suspension" from what the contracts leave no choice in, and that is where the gap was. The exception is gone: `trees.rs` proves that two trees which `describes` allows for one await are the
same but for the order and the number of the children and the name of a race (`same_tree`).

All 26 ports are controls ([review4_ports.py](../../../scripts/restate/review4_ports.py)). Five more in `wrong_ports.py` tell races as other combinators, and take the new clause out of the model or weaken it.

The reader also asked about an error inside a closure's failure that asks for a pause before version 7. Upstream sends it as it is. [spec.md](spec.md#an-attempt) now says so, and the differential test hands in such errors, to `notify_error` too.

No reader has reviewed the model itself (`src/protocol/Restate/`).

## Independent check 1

A check of the finished case, by someone who had not worked on it, compared the claim with the theorems. It found no fault in the port. It found that R2 covered less than the documents said, and two sentences that were wrong.

| What it found | Change |
|---|---|
| `steady` was lost for good when a program asked `is_completed` while an await was open. The progress loop of upstream's guide begins every round with that question, so R2 said nothing of an SDK that follows the guide once an await had to wait | `keeps_await` lets a program ask about, or take, a handle that settles the open await by itself (`settles`). These questions are kept apart (`meanwhile`), and `r2` says that all of them are answered no (`told_no`). [guide.rs](../../../src/ports/restate/guide.rs) proves that the guide's loop keeps to its await, and that a live run and its replay do the same in it |
| `EphemeralNotificationReady` at an await that was not open and had settled left it open, although the program had been told nothing of it | `left_open`: the await is not open then, so what follows does not end `steady` |
| "An unchanged program is not refused" is false: a program that goes on past an await gets 570 when it is replayed | The documents name the conditions of `blamed`. The theorem had them |
| R2 was worded as "all that the program is told". The theorem leaves out some answers | The [property map](property-map.md#notes) lists them |

`steady` holds of more programs than before, and `r2` says more of them, so nothing that was claimed is claimed no longer. `same_answers` says more too: it allowed two attempts to be answered by commands that differ in what a replay does not
compare, and now asks for the same command.

The example shows a live run that has to wait and asks while it does, its replay, and that both are told the same. The controls are in [check1_ports.py](../../../scripts/restate/check1_ports.py). The differential test asks about open awaits on both
sides, and P9 and P10 of the [recovery paths](recovery-paths.md) show on upstream what `steady` leaves out.

No guard was weakened, and no observed field was dropped.

## Independent check 2

Another check of the finished case, after check 1. It ran the gates again, compared nearly every ported function with upstream side by side, and compared the claim with the theorems. R1, R2 and R3 held. It found this:

| What it found | Change |
|---|---|
| Before version 7 upstream leaves the behavior of an error with code 570 alone. The port set it to `RETRY`, and no document said so. It showed only when a closure failed with an error of its own that has code 570 and asks for a pause, and the policy said to retry. The differential test handed in code 500 there, so it could not see it | `fail` does what upstream does, and so do the model (`Raise` in `outputs`) and the contracts (`rated`). The differential test hands in errors with 570, 571, 573, 598 and 599 too, from closures and to `notify_error` |
| The README said that a replay whose program has changed ends with 570. R3 speaks of a replay that diverges, and not every change is a divergence | The README says when a replay diverges, and what is not compared |
| `replayed` (R2) had a condition that no document named: that the replay had used as many commands as the earlier attempt, `used_by(o, x, n) <= y.issued.len()`. It follows from the others | The condition is gone, so the theorem is as the documents word it (`lemma_used_same` in [pair.rs](../../../src/protocol/Restate/pair.rs)) |
| A journal command whose body does not decode, and an eager read without a result, end a replay with 500 and 571. No document listed them | [spec.md](spec.md#assumptions-and-omissions) and the [property map](property-map.md#notes) do |
| "In the journal's order" is per id. Only the property map said so | `HANDOFF.md` and the READMEs say so too |

The change of the model follows the code, not a contract: `protocol.proto` lists `ErrorMessage.behavior` as new in version 7, and an older runtime does not read it. No clause of the property speaks of the behavior of an error.

The port as it was, and the condition of `replayed`, are controls ([check2_ports.py](../../../scripts/restate/check2_ports.py)).

## Independent check 3

A third check of the finished case. The theorems, the gates, the controls and the runs that it looked at passed. It found one sentence that was wrong, and an entry missing from a list. The model, the contracts and the code of the port did not change.

| What it found | Change |
|---|---|
| `spec.md` said that a program which keeps to its awaits gets no 570 at the journal it wrote. A program that calls `ephemeral_state_get` outside a closure and then sets state does, on the port and on upstream. The theorem (`blamed`) speaks only of a 570 by divergence, and the sentence had dropped that | [spec.md](spec.md#assumptions-and-omissions) says "by divergence" and names the read. So do `HANDOFF.md`, the README, [verification-summary.md](verification-summary.md) and the first lines of `blame.rs` and `pair.rs`, where the same words were missing or could be misread |
| "What does not count" in the property map did not list that read | It is a [list](property-map.md#notes) now, with the read and why it is no divergence, and with what else ends such a replay: want of room in a counter, taking the answer to such a read, and messages out of place |
| The tag T6 (strings and `Bytes` as octets) was missing from functions whose types it changed | It is in the code and the [port audit](port-audit.md) now, in the 26 rows that lacked it although their function of the port uses `Octets` or `Table` |
| `HANDOFF.md` did not list "makes a handle for a signal" among what R2 is `not proved` for | It does, and so do `spec.md` and the README |

P6 of the [recovery paths](recovery-paths.md) runs that program on upstream, live and replayed, and also with the read inside the closure of a run, where the replay goes through.

## Independent check 4

A fourth check of the finished case. The theorems, the gates, the controls and the runs that it looked at passed. It found one false statement, in four documents, and behind it a public bug of upstream that the case did not name.

| What it found | Change |
|---|---|
| The README, `HANDOFF.md`, the property map and `spec.md` said that a payload is not compared in a replay if its check is waived. The value of a signal was compared all the same, by upstream, by the port and by the model, which had it among the arguments of the command | The bug is F7 ([findings](findings.md)), and the port fixes it (`SendSignalCommandMessage::header_eq`). In the model the value of a signal is the payload of the command (`cancel_cmd`, and `cmd` and `ask_of` in the port), so `agrees` treats it as every other payload. The documents say what is compared in one [list](property-map.md#notes), and that upstream differs |
| Nothing said in the terms of the calls what a replay compares, so the words could differ from the definition unseen | [published.rs](../../../src/ports/restate/published.rs) states `agrees` a second time, and proves for each call with a payload that another value passes exactly if the check is waived, and a failure only for the same one (`compared_fixed`, `payloads_fixed`, `failures_fixed`) |
| The differential test never replayed a program with other payloads on purpose | In a quarter of the replays payloads are other octets now, mostly where their check is waived. The port as it was before fails the test at a signal |
| Seven smaller points included clauses missing the `source: code` label, an await that has to cancel a child, the outcome of a closure during replay, and words that said a little too much | The corrections include the cancellation case in the [property map](property-map.md#notes). Check 5 found it missing from two shorter accounts |
| As check 3 also found, the list of journal faults omitted a completion of the wrong kind for a tracked child's invocation id (F3) | [spec.md](spec.md#assumptions-and-omissions) and the [property map](property-map.md#notes) now list all three. Taking that result or looking it up for cancellation gives 571 |

The model admits more than before in one place: with the payload checks off, a replay goes on past another value of a signal. That follows upstream's documentation of the option against its code, not the code. With the checks on, as they are
under the default options that the row's Property names, nothing changed: R1, R2 and R3 say what they said.

The argument type for values (`Arg::Val`) is gone, since no command has one any more. The check that a signal carries no metadata of a failure before version 6 is the one for all payloads now (`bar`), and says the same of each call as before (`refused_for`).

Upstream's code put back is a control, and so is the fix written as in the pull request, which verifies. Seven more are in [check4_ports.py](../../../scripts/restate/check4_ports.py). F7 of `recovery.rs` runs on upstream, for a signal and for four other payloads.

## Independent check 5

The fifth check accepted the case. The model, contracts and proofs are unchanged.

- The README and `HANDOFF.md` now include the mismatch when the next command differs from the cancellation an await must send for a child.
  They and the [property map](property-map.md#notes) also cover the missing invocation id. If commands remain, either case gives 570.
- The [verification summary](verification-summary.md) explains why the differential test's counts can vary with a fixed seed. The handoff records this check.
- The [findings](findings.md) describe F3 and F4. [recovery.rs](../../../scripts/restate/recovery.rs) checks their upstream outcomes and [controls.py](../../../scripts/restate/controls.py) includes the seven controls for the two fixes.
