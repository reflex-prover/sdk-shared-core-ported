# sdk-shared-core: handoff

The specification has not been reviewed by a person.

## Claim

Verus accepts the port and rejects these 331 named controls, under the [host contract](docs/ghost-log/restate/host-contract.md).

The port is `src/vm`, the state machine of one invocation, of Restate's sdk-shared-core at `6037dc30` (v9.0.0). For any program, any order of its calls and any restarts, the
clauses of the [property map](docs/ghost-log/restate/property-map.md) hold:

- **R1**: every completion and signal is delivered once, to its handle, in the journal's order, live and on replay. The order is that of the results with one id, such as the signals with one name. R2 is about the order between different ones.
- **R2**: a replay sees the same relative order of notifications as the live run. It is told the same of its commands, awaits and results, as long as its program does the same and the journal has the commands.
  - This is proved for a program that **keeps to its awaits** (`steady`). When an await sends it away (`WaitingExternalProgress`, `ExecuteRun`, or `EphemeralNotificationReady` before the await has settled), it hands in what arrives and the
    outcomes of closures, repeats that await, and asks about a handle that would settle it, until it is told that the await has settled or that a cancellation came. **The progress loop of upstream's guide**
    (`docs/sdk-integration.md`, section 5) does this. That is proved too, in [guide.rs](src/ports/restate/guide.rs): for the loop as the guide has it, about a handle that settles the await by itself, and for handles that are awaited
    together, about which the loop asks nothing before the await has settled.
  - **`not proved` for a program that does something else while an await is open:** it issues a command, makes a handle for a signal, ends, awaits another future, or asks about one of several handles that are awaited together. The interface shows such a program how much
    had arrived, which the journal does not record. R2 says nothing of its attempt from then on. Whether Restate's own SDKs always keep to their awaits was not checked: they are not part of the case.
  - **Left out:** `WaitingExternalProgress`, `ExecuteRun`, ephemeral reads, `RunHandle.replayed`, `state` and `is_ready_to_execute`, some of which a replay answers otherwise by design, and the errors and suspensions that end an attempt. The
    [property map](docs/ghost-log/restate/property-map.md#notes) has the list.
- **R3**: a replay that diverges writes nothing and ends with 570. While commands remain, the program diverges if it asks for a different next command, awaits what nothing left in the journal settles, or ends.
  This includes an await that must cancel a child while commands remain. It diverges if the journal lacks the child's invocation id or the next command differs from the required cancellation.
  Times are not compared, and a sleep is compared by its name alone. A payload is compared, unless the program or the options waive its check: then any value passes for any other, the value of a signal
  included (fix F7), and only a failure is still told apart. So not every changed program diverges. A call that is refused for what it asks, or an error of the host, is not counted as a divergence: it ends the replay with its own code, and nothing is written either.
- **The converse of R3**, which the row does not ask for: a replay that gets 570 by divergence has another program than the earlier attempt. Only if both kept to their awaits, the journal got no command between the two, and the earlier one had
  used all of its commands. An unchanged program that goes on past an await which has not settled can get 570.
  So does one that reads state without a record (`ephemeral_state_get`) while the journal still holds a command, whatever else it does. That 570 is not counted as a divergence, and upstream's document forbids such reads outside a context that
  is recorded otherwise, such as the closure of a run.

Whatever the runtime sends, one attempt has R3, and R1 and R2 with the order in which the notifications arrived (`theorem_exec_attempt`). That this is the order of the journal, and that two attempts are told the same, needs a runtime that
does what the protocol documents (`theorem_exec_restate`).

- **Shape:** several nodes yes, interleaving no, restart yes.
- **`source: code` clauses:** which fields of a command a replay compares (`agrees`), but that a waived check covers the value of a signal, which is upstream's documentation of the option (F7); that an ephemeral read ends a replay with 570; when the host or an argument may end an attempt with an error (`Raise`), with which one (`bar`, `refusal`), and what it asks of the runtime (`rated`);
  when an `AwaitingOnMessage` is sent and what its flag says (`hints`); what becomes of a closure that failed (`settles_run`), and that an outcome which is handed in during a replay is ignored (`proposed_it`);
  that the cancellation signal alone is awaited if nothing else is (`with_cancel`); what an attempt that is over still answers (`late`, `same_room`).
- **Fixes in the port:** F1 to F7 ([findings](docs/ghost-log/restate/findings.md)). Upstream at the pin does not satisfy the clauses. Upstream's pull requests 134 and 136 address F1 and F7.
  We reported F2 through F6 as ordinary issues ([#137](https://github.com/restatedev/sdk-shared-core/issues/137), [#138](https://github.com/restatedev/sdk-shared-core/issues/138), [#139](https://github.com/restatedev/sdk-shared-core/issues/139)). F3 and F4 cover a result of the wrong kind for a child's invocation id and a second start on the same stream. The port ends the attempt with 571 in both cases.
- **Trusted items:** none.

## Assumptions and omissions

Those of [spec.md](docs/ghost-log/restate/spec.md#assumptions-and-omissions). The ones most likely to surprise:

- The runtime is assumed to follow the document wherever two attempts are compared. The server is not part of the case.
- All attempts of an invocation have the same options and protocol version.
- A program that differs only in a time, or in a value whose check is waived, is not noticed. Upstream does not compare these either, except the value of a signal: it compares that even with the payload checks off (F7).
- `SignalDelivery::Overwrite` is excluded, as the row says.
- The policy of retries is the host's: any function of the tries so far. Upstream's own policy (`src/retries.rs`) is not ported.
- Which of several closures runs first, and which of several ephemeral answers is told first, is left open. So are the order in which a suspension names what is awaited, and how often.
- There is an example run for single attempts, but none for the runtime and the endpoints together.
- Nothing is claimed about progress: that an await ends, or an invocation finishes.

## Controls

`scripts/restate/negative_controls.py` changes a copy of the case and runs Verus. [controls.py](scripts/restate/controls.py), [wrong_ports.py](scripts/restate/wrong_ports.py), [review1_ports.py](scripts/restate/review1_ports.py),
[review2_ports.py](scripts/restate/review2_ports.py), [review3_ports.py](scripts/restate/review3_ports.py), [review4_ports.py](scripts/restate/review4_ports.py), [check1_ports.py](scripts/restate/check1_ports.py), [check2_ports.py](scripts/restate/check2_ports.py) and
[check4_ports.py](scripts/restate/check4_ports.py) name them;
[expected.json](scripts/restate/expected.json) has the error each one has to give.

- 331 wrong versions are rejected. These include regressions of the seven fixes, the wrong ports of the four rounds of review, others for each clause, records and effects that do not match, weaker definitions and contracts, a weaker model, a
  wider or a narrower `steady`, a progress loop that does something else, a call taken out of the theorems, and `assert(false)` at the end of both theorems and of each entry point.
- 8 versions are accepted, one alternative fix per finding and a port of round 2 that changes a code which the runtime reads alike. Of the 339 controls, seven concern F3 and F4. Five are rejected and two accepted.

## How far the specification was tested

- **The author of the port** did one round by reading the contracts, and closed eight gaps.
- **Round 1, by a fresh reader:** 26 wrong ports, of which Verus accepted 12. They showed that the contracts said too little about the calls after the end of an attempt, which error a refused call has, what
  becomes of a closure that failed, when a closure's outcome may be refused, the flag of an `AwaitingOnMessage`, and what a suspension names. All 12 are rejected now, and one more gap that reading them again showed is closed
  ([spec changes](docs/ghost-log/restate/spec-changes.md#review-round-1)).
- **Round 2, by another fresh reader:** 27 wrong ports, of which Verus accepted 6. All six used one gap: what happens to an attempt that is over without an error, between two calls. It is closed
  ([spec changes](docs/ghost-log/restate/spec-changes.md#review-round-2)).
- **Round 3, by a third fresh reader:** 22 wrong ports, of which Verus accepted 2, both through one gap: `published.rs` did not say that the cancellation of another invocation is refused in no version. It is closed for
  every call of the program ([spec changes](docs/ghost-log/restate/spec-changes.md#review-round-3)).
- **Round 4, by a fourth fresh reader, the last:** 22 wrong ports, of which Verus accepted 3, all through one gap: a suspension could name the wrong combinator for an await inside an await, so that the runtime waits for more than the
  program does. It is closed in the model ([spec changes](docs/ghost-log/restate/spec-changes.md#review-round-4)).
- **An independent check of the finished case**, after round 4: it ran the gates again and compared the claim with the theorems. R2 said nothing of the progress loop of upstream's guide once an await had to wait, and the documents did not say so.
  Two more sentences of theirs claimed more than the theorems. `steady` is wider now, the loop is proved to be covered, and the documents say what the theorems say ([spec changes](docs/ghost-log/restate/spec-changes.md#independent-check-1)).
- **A second independent check**, after that: it ran the gates again and compared nearly every ported function with upstream. It found a difference that the port audit did not name, in the behavior of an error with code 570 before version 7 of
  the protocol, and a sentence in the README that claimed more than R3. The port does what upstream does there now, and R2 has lost a condition that no document named ([spec changes](docs/ghost-log/restate/spec-changes.md#independent-check-2)).
- **A third independent check**, after that: every theorem, gate and run that it looked at passed. It found that `spec.md` claimed more than the converse of R3, which leaves out the 570 of an ephemeral read in a replay, and that the port audit did not name the changed types of some functions.
  Both are corrected ([spec changes](docs/ghost-log/restate/spec-changes.md#independent-check-3)). Only words, tags and a recovery witness changed.
- **A fourth independent check**, after that: the theorems, gates and runs passed again. It found that the documents said of every waived payload that it is not compared, while the value of a signal was, in the port as in upstream, and that this is a public bug of
  upstream which the case did not name. It is fixed in the port now, in the model and the contracts too, and `published.rs` says for each call what a replay compares ([spec changes](docs/ghost-log/restate/spec-changes.md#independent-check-4)).
- **A fifth independent check** accepted the case after rerunning the gates, sampling the controls and the port audit, and comparing the claim with the theorems.
  It found omissions in the descriptions of cancellation during replay and of the differential test's counts ([spec changes](docs/ghost-log/restate/spec-changes.md#independent-check-5)).
- **A proof that the contracts leave nothing open** ([twins.rs](src/ports/restate/twins.rs)), written after round 2: two endpoints that look the same and are asked the same answer the same and look the same afterwards, by their contracts alone.
  Until round 4 it excepted the tree in a suspension, and the gap of that round was there. Now [trees.rs](src/ports/restate/trees.rs) covers it.
  It says nothing of whether the model itself is right. The differential test compares that with upstream.

**None of the four wrong-port reviews covered the model** (`src/protocol/Restate/`), and every round found something, so a person should begin with the model. The first independent check read its statements (`props.rs`, `outcome.rs`, `attempt.rs`) and found the gap above in them. What a person should look at first is `keeps_await`, `settles`, `left_open` and `observed` in
`attempt.rs`: they decide of which programs and of which answers R2 speaks, and the first three changed after that check.

## Decisions a reviewer may want to change

- We treat F3 and F4 as ordinary bugs. Only the runtime or someone speaking to the endpoint in its place can send these messages. The witnesses show the affected attempt failing. We did not check whether a panic disturbs other attempts in the same process in SDKs built on the crate.
- F1 is fixed as in pull request 134, and the program does not see the cancellation's own handle completed either while the cancellation is owed to it.
- F7 is fixed as in pull request 136. The other choice was to keep what upstream does and to say so. `sys_complete_signal` still takes no option of its own, so only the option for all payloads waives the check. Under the default options
  nothing changed.
- F5: the first of two completions with one id counts. The second could also be refused; the controls accept that.
- R2 is claimed for programs that keep to their awaits, and `not proved` for others.
- A program that asks about a child of an open race, or about the awaited handle, keeps to its await; one that asks about a child of an open join does not, because the answer says what has arrived.
- A suspension must have the combinators of the program's await. A tree that says the same in other ones, such as a race of one child told as the child, is refused, although the runtime would read it alike.
- The runtime is a node of the model, so that the order of the journal can be spoken of, although the server is not part of the case.
- `ExplicitRecoveryVM`, `state/`, `sql/` and `tunnel/` are out of scope.

## Not applicable from the control list

The component writes nothing durable: the journal is the runtime's. So there is no control for a send before a durable write, or for a resume past a durable prefix. No effect is owed as a ticket, so
none is redeemed twice. What comes closest is in the controls: a result taken twice, a run executed again although its result is in the journal, and an attempt that
goes on with the state of the last one.

## Changes in reflex

Besides the submodule, the branch adds this case to `scripts/statematch_lint.py`, `scripts/ghost_fields_lint.py`, `scripts/io_boundary_lint.py`, `scripts/locality/step_contracts.py` and
`scripts/locality/audit_surface.py`.

## License files

`src/ports/restate/LICENSE`, copied from upstream (MIT). A comment at the top of upstream's `src/service_protocol/mod.rs` and `encoding.rs` names another license; neither file is ported.
