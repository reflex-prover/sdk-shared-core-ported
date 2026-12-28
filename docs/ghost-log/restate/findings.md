# sdk-shared-core: findings

Pin: 6037dc30 (v9.0.0), which was also the head of `main` on 2026-12-27.

| Finding | At the pin | At head | Public reference |
|---|---|---|---|
| F1: while a cancellation waits for the invocation ids of the children, an await for something else returns, so a replay that has the ids sees the cancellation first and the live run saw the result first | yes | yes; a fix is open | [sdk-shared-core#132](https://github.com/restatedev/sdk-shared-core/issues/132), [#134](https://github.com/restatedev/sdk-shared-core/pull/134) |
| F2: a program that ends while the journal still has commands gets 571 `PROTOCOL_VIOLATION`, not 570 `JOURNAL_MISMATCH` | yes | yes | [sdk-shared-core#138](https://github.com/restatedev/sdk-shared-core/issues/138), reported by us |
| F3: a timer completion on a child's invocation id handle makes the VM panic when the program takes the result or the VM looks up the child for cancellation | yes | yes | [sdk-shared-core#139](https://github.com/restatedev/sdk-shared-core/issues/139), reported by us |
| F4: a second `StartMessage` on one stream discards queued results and can lead to 570 or a panic | yes | yes | [sdk-shared-core#139](https://github.com/restatedev/sdk-shared-core/issues/139), reported by us |
| F5: a second notification with the id of a completion that was not taken yet replaces the first | yes | yes | [sdk-shared-core#139](https://github.com/restatedev/sdk-shared-core/issues/139), reported by us |
| F6: `sys_state_get_keys` lists a key that this invocation has cleared, if the state map was complete | yes | yes | [sdk-shared-core#137](https://github.com/restatedev/sdk-shared-core/issues/137), reported by us |
| F7: with the payload checks off (`PayloadChecksDisabled`), the value that `sys_complete_signal` sends is compared all the same, so a replay that brings other octets ends with 570. A codec that encrypts gives other octets each time | yes | yes; a fix is open | [#136](https://github.com/restatedev/sdk-shared-core/pull/136) |
| #99, the row's second witness: two signals with one name, and only the last one is delivered | no (fixed in 9.0.0; seen on 8.1.0) | no | [sdk-shared-core#99](https://github.com/restatedev/sdk-shared-core/issues/99) |

`scripts/restate/recovery.sh` shows F1 through F7 and #99 on unmodified upstream, and with `--compare-pr` that the two open pull requests end F1 and F7. F2 breaks clause R3b, F1 breaks R2, F5 breaks R1a, and F6 breaks
"Eager state" of the protocol. F5 needs a runtime that repeats a completion id, which the documented one does not. F2, F5 and F6 give an attacker nothing:
the first is a wrong error code, and the other two need the runtime or the program itself.

**F3.** With implicit cancellation of child calls enabled, the VM tracks the handle for a child's invocation id. The witness has the runtime send a sleep completion with the completion id reserved for that invocation id.
It carries `Void`. At the pin, `take_notification` panics when the program takes that result (`src/vm/mod.rs:582`). In a second run a cancellation arrives first.
Then `do_await` panics as it looks up the child to cancel it (`src/vm/mod.rs:524`). The port ends the attempt with 571 `PROTOCOL_VIOLATION` on either path.
The fault is in the kind of value supplied for the handle. The panics show a failure to handle a protocol violation, and establish no separate violation of R1, R2 or R3.

**F4.** At the pin, `NewStartMessage::transition` accepts another start from the runtime in the middle of the same stream without checking the current state
(`src/vm/transitions/input.rs:38–45,80–85`). It creates fresh queues. In the witness a timer completion has already arrived. The VM goes from `Processing` to
`WaitingPreFlight` without an error, then to `Replaying` on the next input. Awaiting the old timer gives 570. In another run the VM still tracks a child from before the second start
(`src/vm/mod.rs:134`). Taking a timer result on the reused handle reaches the F3 panic at line 582. The port accepts a start only in `WaitingStart` and ends the active attempt with
571 on a second start. The reset loses a queued completion before the await point. R1a's `kept` covers results already past that point. Neither run establishes a separate violation of R1, R2 or R3.

**Who can cause F3 and F4.** A panic or lost result triggered by an incoming message can look like a security bug. We treat both as ordinary bugs because only the runtime, or someone who can
speak to the endpoint in its place, can send these messages, and the harm shown is that the affected attempt fails. The documented runtime supplies the child's invocation id and starts each stream once.
We did not check whether a panic in one attempt disturbs others in the same process in the SDKs built on this crate. Both are reported as an ordinary issue ([#139](https://github.com/restatedev/sdk-shared-core/issues/139)).

F7 breaks what upstream documents of the option: "This will disable checking payloads". It is in `SendSignalCommandMessage::header_eq` (`src/service_protocol/messages.rs`, line 307), which ignores the flag that every other command with a
payload follows. The replay it ends writes nothing, so R3 holds of it, but the invocation cannot get past the signal: every attempt at that journal ends in the same way. It needs a program that completes a signal, on a
machine with the checks off, and it gives an attacker nothing. The port fixes it as the pull request does.
