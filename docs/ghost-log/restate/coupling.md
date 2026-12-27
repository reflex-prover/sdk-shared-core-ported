# sdk-shared-core: coupling

Each endpoint is the ported `CoreVM` and a ghost journal ([vm_log.rs](../../../src/ports/restate/vm_log.rs)), side by side in `Endpoint`
([endpoint.rs](../../../src/ports/restate/endpoint.rs)). The journal has the log, what was received and what was handed out. Every action is one closed segment of the
log: its trigger (the receipt of a message, or a tick for a call), one `Set` of the whole state, the messages it writes, and the close.

The machine knows nothing of the journal. Its contracts say which event of the model a call was, and `Endpoint` records that event.

| Obligation | Where it stands |
|---|---|
| StateMatch | `Endpoint::inv`: the machine's state, as `Core`, is the state of the current attempt in the log (`vm.core() == journal.sdk().cur.core`), with the same options |
| IOMatch | `Journal::inv` and `Endpoint::inv`: what was received is what the log says was received; what the machine still holds in its output is what the log says was sent and has not been handed out (`waiting`). `take_output` hands out exactly that |
| LogLegal | `Journal::did`: an action needs its guard `may` in the state before it |
| Growth | `later` at every call: log, receipts and messages only grow |
| Composition | `theorem_exec_restate` in [exec_bridge.rs](../../../src/ports/restate/exec_bridge.rs): `theorem_log_refines` on each log, `theorem_crash_run` for the nodes together, then `theorem_model` on the behavior it gives |

## The machine against the state

| Code (`CoreVM`) | In `Core` |
|---|---|
| `last_transition` | `phase`: `Start`, `Loading(n)` with the entries that are missing, `Replay`, `Live`, `Over` |
| `commands` | `replay`, each command with its type and, if it decodes, its fields |
| `async_results.to_process`, `.ready` | `queue`, `ready`: before and behind the await point |
| `async_results.handle_mapping`, `next_notification_handle` | `handles`, `next_handle` |
| `async_results.cached_run_completions` | `proposed` |
| `context.journal` | `next_cid`, `next_sid` |
| `tracked_invocation_ids` | `children` |
| `eager_state` | `eager` |
| `run_state`, `ephemeral_commands` | `runs`, `reads`, `next_read` |
| `context.start_info`, `processing_first_entry` | `tried`: the tries of the entry that comes next, nothing once the attempt has added one |
| `context.output` | the messages not yet handed out. It is closed exactly if the phase is `Over` |
| the error in `last_transition` | the last message sent, if that is an `ErrorMessage` (`ends_once`); `Endpoint::inv` ties its code to the attempt's history |

## Restart

A new attempt is a new `CoreVM` (`start`). It takes nothing from the one before: the state of `Start` in the model is the state of a machine that was just made. What the invocation
keeps is the runtime's journal. An endpoint can start an attempt whenever it likes, so a crash at any point is covered.

## Not recorded

- `is_ready_to_execute` and `state` change nothing. Their contracts say what they answer.
- What `StartMessage` holds for the program alone, and the texts of errors.
