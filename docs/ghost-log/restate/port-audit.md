# sdk-shared-core: port ledger

Source: [restatedev/sdk-shared-core](https://github.com/restatedev/sdk-shared-core/tree/6037dc30cc2aa3c581b28cd84cab153a8da124aa/src/vm) at
6037dc30 (v9.0.0), under the MIT license, which is copied into the port. The port is the state machine `src/vm` and the comparisons of
commands in `src/service_protocol/messages.rs`.

`scripts/restate/port_diff.sh` reads both sides as tokens, removes from the port what Verus erases, and compares them function by
function along the tables below. It fails if a function of either side has no row, if a function that differs has no tag in the code or other
tags than its row, and on a row for functions that do not exist. `port_diff.py <upstream src> --show` prints every difference.
`scripts/restate/diff.sh` runs both sides on 60,000 random invocations with 90,000 replays, a quarter of them by a program that changed and a quarter with other
octets in payloads, mostly where their check is waived, and
compares every result, every message written and every error code.

## Read as the same

Before it compares, `port_diff.py` rewrites upstream's text by the rules in its table `READINGS`: the names of integer types
(`NotificationHandle`, `CompletionId`), `VMResult`, `Version::V7` as `V7`, and log lines removed.

## Kinds of change

| Tag | Change | Why the behavior is the same |
|---|---|---|
| T1 | A transition is a method. Upstream moves the state out, gives it with an event to `transition` and stores what comes back; an error becomes the state. The port changes the state in place, and `fail` stores the error | Upstream's order: the state is out while the event runs, and nothing reads it. A transition that fails drops the state, and nothing looks at the parts after an error |
| T2 | The parts of the state (`commands`, `async_results`, `eager_state`, `run_state`, `ephemeral_commands`) lie next to the state in `CoreVM`, not inside its variants | A part that a variant does not have is empty or not read |
| T3 | Iterator chains, closures and binary search as loops | The same elements, in an order that the contract leaves open where upstream iterates over a hash map |
| T4 | Borrows and moves split, `?` and `and_then` written as `match`, an entry of a map taken out and put back | The same reads and writes |
| T5 | A function that is generic in the message type takes the enum `CommandMessage` | One arm per type |
| T6 | A type of a library behind a small interface: strings and `Bytes` as octets, `HashMap` as a table of pairs, messages where upstream buffers their encoding, `RetryPolicy` as a trait of the host | Equality and order are those of the octets. The codec is a [host contract](host-contract.md) |
| T7 | One function as several, or a method and its transition as one | |
| T8 | Dropped: log lines, texts of errors and what they name (command, notification, state), what `StartMessage` holds for the program alone, `signal_delivery` (signals are queued) | An error keeps its code, its retry delay and its behavior |
| T9 | `Vec::<String>::sort` as an insertion into a sorted list | The order of the octets, as for `String` |
| T10 | Two guards: the counters are `u32`, and an attempt that comes near the end of one ends with an error; a proposal for a run that does not execute is an error | Upstream wraps or panics there |

`Duration` is a number of milliseconds, except where upstream's precision is higher: `sys_sleep` takes `u128`.

## Fixes

| Fix | |
|---|---|
| F1 | The program sees no result while a cancellation is owed to it, as in upstream's pull request 134, and the handle of the cancellation itself is not shown either ([findings](findings.md)) |
| F2 | An attempt that ends while the journal has commands left is a mismatch (570), not a protocol violation (571) |
| F3 | Taking a child's invocation id or looking it up for cancellation ends the attempt with 571 if the completion carries another kind of value |
| F4 | Only the first message may start the attempt. A second start during the attempt gives 571 and cannot replace its queues |
| F5 | A second completion with the same id does not replace the first |
| F6 | The list of state keys has no key that was cleared |
| F7 | With the payload checks off, the value of a signal is not compared either, as in upstream's pull request 136 |

## The driver

`endpoint.rs` and `vm_log.rs` are not port code. They are the smallest host around the machine: they take messages in the order of the stream, call
the port, record each call in the ghost log and hand over what was written. `exec_bridge.rs` has the theorem. `published.rs` and `contracts.rs` say what
the definitions mean and repeat the contracts. `twins.rs` and `trees.rs` prove that these contracts leave nothing open that a caller sees. `guide.rs` runs the progress loop of upstream's
`docs/sdk-integration.md` through the endpoint's functions, to show that R2 covers it. It is written after the guide, not ported.

## Files of the port alone

| File | Tags | |
|---|---|---|
| `base.rs` | T6 | Octets, lists, queues and tables, each with the value it stands for |
| `errors.rs` | T8, T10 | The errors of `vm/errors.rs`, by their code |
| `order.rs` | T9 | The insertion |

`async_results_state.rs`, `resolve.rs`, `walk.rs`, `turns.rs` and `reads.rs` also hold lemmas.

## Functions

"as upstream": token for token.

### The machine

| Upstream | Port | Tags | |
|---|---|---|---|
| `vm/mod.rs: State::as_unexpected_state` | - | not ported | names the state and the event in an error |
| `vm/mod.rs: State::try_transition_to_processing` | `vm.rs: CoreVM::try_transition_to_processing` | T1, T2 |  |
| `vm/mod.rs: State::eager_state_mut` | `calls.rs: CoreVM::has_eager_state` | T1, T2 | whether there is one; the callers use the field |
| `vm/mod.rs: TrackedInvocationId::is_resolved` | `vm.rs: TrackedInvocationId::is_resolved` | as upstream |  |
| `vm/mod.rs: CoreVM::debug_invocation_id`, `vm/mod.rs: CoreVM::debug_state`, `vm/mod.rs: CoreVM::fmt`, `vm/mod.rs: CoreVM::last_command_index` | - | not ported | for logs and the host's display |
| `vm/mod.rs: CoreVM::state` | `vm.rs: CoreVM::state` | T1, T2 |  |
| `vm/mod.rs: CoreVM::verify_error_metadata_feature_support` | `vm.rs: CoreVM::verify_error_metadata_feature_support` | T6 |  |
| `vm/mod.rs: CoreVM::verify_feature_support` | `vm.rs: CoreVM::verify_feature_support` | T8 |  |
| `vm/mod.rs: CoreVM::_is_completed` | `vm.rs: CoreVM::_is_completed` | T1, T2 |  |
| `vm/mod.rs: CoreVM::is_implicit_cancellation_enabled` | `vm.rs: CoreVM::is_implicit_cancellation_enabled` | as upstream |  |
| `vm/mod.rs: CoreVM::is_processing` | `vm.rs: CoreVM::is_processing` | T1, T2 |  |
| `vm/mod.rs: CoreVM::new` | `vm.rs: CoreVM::new` | T2, T6, T8 | takes the negotiated version, where upstream parses the content type |
| `vm/mod.rs: CoreVM::get_response_head` | - | not ported | HTTP headers, the host's |
| `vm/mod.rs: CoreVM::notify_input` | - | not ported | decodes octets; the driver's `notify_input` does the same on frames |
| `vm/mod.rs: CoreVM::notify_input_closed`, `vm/transitions/input.rs: NotifyInputClosed::transition` | `input.rs: CoreVM::notify_input_closed` | T1, T7 |  |
| `vm/mod.rs: CoreVM::notify_error` | `runs.rs: CoreVM::notify_error` | T1, T8 |  |
| `vm/mod.rs: CoreVM::take_output` | - | not ported | the driver's `take_output`, without the octets |
| `vm/mod.rs: CoreVM::is_ready_to_execute` | `vm.rs: CoreVM::is_ready_to_execute` | T1, T2 |  |
| `vm/transitions/terminal.rs: HitError::transition` | `vm.rs: CoreVM::hit_error` | T1, T2, T7 |  |
| `vm/transitions/mod.rs: CoreVM::do_transition` | `vm.rs: CoreVM::fail` | T1, T7, T8 | the arm for an error. The options decide the behavior of a 570 from version 7 on; before, it is left as it is, on both sides |
| `vm/transitions/mod.rs: Transition::transition`, `vm/transitions/mod.rs: TransitionAndReturn::transition_and_return`, `vm/transitions/mod.rs: STATE::transition_and_return` | - | not ported | traits, no code of their own; T1 |
| own | `vm.rs: CoreVM::expect_running`, `vm.rs: CoreVM::has_room` | T1, T10 |  |
| own | `vm.rs: CoreVM::has_cancel_pending` | F1 | whether a cancellation is owed to the program |

### Results and awaiting

| Upstream | Port | Tags | |
|---|---|---|---|
| `vm/async_results_state.rs: AsyncResultsState::default` | - | not ported | `new` with the default |
| `vm/async_results_state.rs: AsyncResultsState::new` | `async_results_state.rs: AsyncResultsState::new` | T6, T8 |  |
| `vm/async_results_state.rs: AsyncResultsState::enqueue` | `async_results_state.rs: AsyncResultsState::enqueue` | as upstream |  |
| `vm/async_results_state.rs: AsyncResultsState::cache_run_completion` | `async_results_state.rs: AsyncResultsState::cache_run_completion` | as upstream |  |
| `vm/async_results_state.rs: AsyncResultsState::enqueue_run_completion_ack` | `async_results_state.rs: AsyncResultsState::enqueue_run_completion_ack` | T4, T8 |  |
| `vm/async_results_state.rs: AsyncResultsState::insert_ready` | `async_results_state.rs: AsyncResultsState::insert_ready` | as upstream |  |
| `vm/async_results_state.rs: AsyncResultsState::push_ready` | `async_results_state.rs: AsyncResultsState::push_ready` | T6, T8, F5 | a second result for a completion id does not replace the first |
| `vm/async_results_state.rs: AsyncResultsState::create_handle_mapping` | `async_results_state.rs: AsyncResultsState::create_handle_mapping` | T6 |  |
| `vm/async_results_state.rs: AsyncResultsState::try_resolve_future` | `async_results_state.rs: AsyncResultsState::try_resolve_future` | T3, T4 |  |
| `vm/async_results_state.rs: AsyncResultsState::_try_resolve_future` | `async_results_state.rs: AsyncResultsState::_try_resolve_future`, `async_results_state.rs: AsyncResultsState::all_completed`, `async_results_state.rs: AsyncResultsState::first_succeeded_or_all_failed`, `async_results_state.rs: AsyncResultsState::all_succeeded_or_first_failed`, `async_results_state.rs: AsyncResultsState::first_completed` | T3, T4, T7 |  |
| `vm/async_results_state.rs: AsyncResultsState::pop_notification_queue` | `async_results_state.rs: AsyncResultsState::pop_notification_queue` | T4 |  |
| `vm/async_results_state.rs: AsyncResultsState::is_handle_completed` | `async_results_state.rs: AsyncResultsState::is_handle_completed` | T4 |  |
| `vm/async_results_state.rs: AsyncResultsState::resolve_handle_state` | `async_results_state.rs: AsyncResultsState::resolve_handle_state` | T3, T4 |  |
| `vm/async_results_state.rs: AsyncResultsState::resolve_handle_state_after_run_ack` | `async_results_state.rs: AsyncResultsState::resolve_handle_state_after_run_ack` | T4 |  |
| `vm/async_results_state.rs: AsyncResultsState::non_deterministic_find_id` | `async_results_state.rs: AsyncResultsState::non_deterministic_find_id` | T3 |  |
| `vm/async_results_state.rs: AsyncResultsState::resolve_notification_handles` | - | not ported | only an error's text uses it |
| `vm/async_results_state.rs: AsyncResultsState::resolve_unresolved_future` | `async_results_state.rs: AsyncResultsState::resolve_unresolved_future` | T3 |  |
| `vm/async_results_state.rs: AsyncResultsState::push_handle` | `async_results_state.rs: AsyncResultsState::push_handle` | T4 |  |
| `vm/async_results_state.rs: AsyncResultsState::must_resolve_notification_handle` | - | not ported | only an error's text uses it |
| `vm/async_results_state.rs: AsyncResultsState::take_handle` | `async_results_state.rs: AsyncResultsState::take_handle` | T4 |  |
| `vm/async_results_state.rs: AsyncResultsState::copy_handle` | `async_results_state.rs: AsyncResultsState::copy_handle` | T4 |  |
| `vm/async_results_state.rs: HandleState::is_completed` | `async_results_state.rs: HandleState::is_completed` | as upstream |  |
| `vm/async_results_state.rs: UnresolvedFuture::handles` | - | not ported | replaced by the walk in `try_resolve_future` (T3) |
| `vm/mod.rs: CoreVM::_do_progress`, `vm/transitions/async_results.rs: DoProgress::transition_and_return` | `progress.rs: CoreVM::_do_progress`, `progress.rs: CoreVM::wait_for`, `progress.rs: CoreVM::suspend_on`, `progress.rs: CoreVM::notify_awaiting_on` | T1, T2, T7, T8 |  |
| `vm/mod.rs: CoreVM::do_await` | `progress.rs: CoreVM::do_await`, `progress.rs: CoreVM::cancel`, `progress.rs: CoreVM::learn_children`, `progress.rs: CoreVM::cancel_children`, `progress.rs: with_cancellation` | T3, T4, T6, T7, F3 | F3: `learn_children` returns 571 if the result it copies for cancellation is no invocation id. Upstream panics at line 524 |
| `vm/transitions/terminal.rs: HitSuspensionPoint::transition` | `progress.rs: CoreVM::hit_suspension_point` | T1, T8 |  |
| `vm/mod.rs: CoreVM::is_completed` | `runs.rs: CoreVM::is_completed` | F1 | false while a cancellation is owed |
| `vm/mod.rs: CoreVM::take_notification`, `vm/transitions/async_results.rs: TakeNotification::transition_and_return`, `vm/transitions/async_results.rs: CopyNotification::transition_and_return` | `runs.rs: CoreVM::take_notification`, `runs.rs: CoreVM::find_tracked` | T1, T3, T7, F1, F3 | F1: nothing is handed over while a cancellation is owed. F3: taking a value of the wrong kind on a tracked handle returns 571. Upstream panics at line 582 |

### Context

| Upstream | Port | Tags | |
|---|---|---|---|
| `vm/context.rs: Journal::transition`, `vm/context.rs: Journal::command_index`, `vm/context.rs: Journal::notification_index`, `vm/context.rs: Journal::resolve_related_command`, `vm/context.rs: Journal::last_command_metadata` | - | not ported | the command that an error names (T8) |
| `vm/context.rs: Journal::next_completion_notification_id` | `context.rs: Journal::next_completion_notification_id` | as upstream |  |
| `vm/context.rs: Journal::next_signal_notification_id` | `context.rs: Journal::next_signal_notification_id` | as upstream |  |
| `vm/context.rs: Journal::default` | `context.rs: Journal::default` | T8 |  |
| `vm/context.rs: Output::new` | `context.rs: Output::new` | T6 |  |
| `vm/context.rs: Output::send` | `context.rs: Output::send` | T6 |  |
| `vm/context.rs: Output::send_eof` | `context.rs: Output::send_eof` | as upstream |  |
| `vm/context.rs: EagerState::default` | `context.rs: EagerState::default` | T6 |  |
| `vm/context.rs: EagerState::new` | `context.rs: EagerState::new` | T3, T6 |  |
| `vm/context.rs: EagerState::get` | `context.rs: EagerState::get` | T6 |  |
| `vm/context.rs: EagerState::get_keys` | `context.rs: EagerState::get_keys` | T3, T6, F6 | only keys with a value |
| `vm/context.rs: EagerState::set` | `context.rs: EagerState::set` | T6 |  |
| `vm/context.rs: EagerState::clear` | `context.rs: EagerState::clear` | T6 |  |
| `vm/context.rs: EagerState::clear_all` | `context.rs: EagerState::clear_all` | as upstream |  |
| `vm/context.rs: Context::start_info`, `vm/context.rs: Context::expect_start_info` | - | not ported | the callers read the field |
| `vm/context.rs: Context::infer_entry_retry_info` | `context.rs: Context::infer_entry_retry_info` | T4 |  |

### Runs and ephemeral commands

| Upstream | Port | Tags | |
|---|---|---|---|
| `vm/run_state.rs: RunState::insert_run_to_execute` | `run_state.rs: RunState::insert_run_to_execute` | T8 |  |
| `vm/run_state.rs: RunState::try_execute_run` | `run_state.rs: RunState::try_execute_run` | T3 |  |
| `vm/run_state.rs: RunState::get_run_info` | - | not ported | for an error's text |
| `vm/run_state.rs: RunState::any_executing_in_this_set` | `run_state.rs: RunState::any_executing_in_this_set` | T3 |  |
| `vm/run_state.rs: RunState::any_executing` | `run_state.rs: RunState::any_executing` | T3 |  |
| `vm/run_state.rs: RunState::notify_execution_completed` | `run_state.rs: RunState::notify_execution_completed` | T8 |  |
| own | `run_state.rs: contains`, `run_state.rs: RunState::is_executing` | T3, T10 |  |
| `vm/ephemeral_commands.rs: EphemeralCommands::next_completion_id` | `ephemeral_commands.rs: EphemeralCommands::next_completion_id` | as upstream |  |
| `vm/ephemeral_commands.rs: EphemeralCommands::register_in_flight` | `ephemeral_commands.rs: EphemeralCommands::register_in_flight` | as upstream |  |
| `vm/ephemeral_commands.rs: EphemeralCommands::register_ready` | `ephemeral_commands.rs: EphemeralCommands::register_ready` | T6 |  |
| `vm/ephemeral_commands.rs: EphemeralCommands::complete` | `ephemeral_commands.rs: EphemeralCommands::complete` | T4, T8 |  |
| `vm/ephemeral_commands.rs: EphemeralCommands::any_ready` | `ephemeral_commands.rs: EphemeralCommands::any_ready` | T3 |  |
| `vm/ephemeral_commands.rs: EphemeralCommands::take_notification` | `ephemeral_commands.rs: EphemeralCommands::take_notification` | T4 |  |
| `vm/ephemeral_commands.rs: EphemeralCommands::has_in_flight` | `ephemeral_commands.rs: EphemeralCommands::has_in_flight` | T3 |  |
| own | `ephemeral_commands.rs: EphemeralCommands::default` | T6 | upstream derives it |
| `vm/mod.rs: CoreVM::sys_run`, `vm/transitions/journal.rs: SysRun::transition_and_return` | `runs.rs: CoreVM::sys_run` | T1, T2, T6, T7, T8 | `sys_run_names`, for a log line, is gone |
| `vm/mod.rs: CoreVM::propose_run_completion`, `vm/transitions/journal.rs: ProposeRunCompletion::transition` | `runs.rs: CoreVM::propose_run_completion`, `runs.rs: CoreVM::settle`, `runs.rs: CoreVM::resolve_run_exit`, `runs.rs: CoreVM::send_proposal` | T1, T2, T7, T8, T10 | a proposal for no executing run is an error, where upstream panics |
| own | `runs.rs: RetryPolicy::next_retry`, `runs.rs: RetryPolicy::should_pause_on_max_attempts` | T6 | the host's |
| `vm/mod.rs: CoreVM::ephemeral_state_get`, `vm/transitions/ephemeral.rs: EphemeralStateGet::transition_and_return` | `runs.rs: CoreVM::ephemeral_state_get` | T1, T2, T6, T7 |  |
| `vm/mod.rs: CoreVM::take_ephemeral_notification`, `vm/transitions/ephemeral.rs: TakeEphemeralNotification::transition_and_return` | `runs.rs: CoreVM::take_ephemeral_notification` | T1, T7 |  |

### Input

| Upstream | Port | Tags | |
|---|---|---|---|
| `vm/transitions/input.rs: NewMessage::transition` | `input.rs: CoreVM::new_message` | T1 |  |
| `vm/transitions/input.rs: NewStartMessage::transition` | `input.rs: CoreVM::new_start_message` | T1, T2, T8, F4 | F4: check for `WaitingStart` before changing state. Upstream installs fresh queues even on a second start (lines 80–85) |
| `vm/transitions/input.rs: NewNotificationMessage::transition` | `input.rs: CoreVM::new_notification_message` | T1, T2 |  |
| `vm/transitions/input.rs: NewProposeRunCompletionAckMessage::transition` | `input.rs: CoreVM::new_propose_run_completion_ack_message` | T1, T2 |  |
| `vm/transitions/ephemeral.rs: NewGetStateEphemeralNotificationMessage::transition` | `input.rs: CoreVM::new_get_state_ephemeral_notification_message` | T1, T2 |  |
| `vm/transitions/input.rs: NewCommandMessage::transition` | `input.rs: CoreVM::new_command_message` | T1, T2 |  |
| `vm/transitions/input.rs: PostReceiveEntry::transition` | `input.rs: CoreVM::post_receive_entry` | T1, T2 |  |

### Commands

| Upstream | Port | Tags | |
|---|---|---|---|
| `vm/transitions/journal.rs: should_ignore_payload_equality` | - | not ported | one `||`, written where it is used |
| `vm/transitions/journal.rs: compute_random_seed`, `vm/transitions/journal.rs: compute_random_seed'` | - | not ported | the program's random seed, not in the claim |
| `vm/transitions/journal.rs: PopJournalEntry::transition_and_return`, `vm/transitions/journal.rs: check_entry_header_match` | `journal.rs: CoreVM::pop_journal_entry`, `journal.rs: CoreVM::next_journal_entry` | T1, T2, T5, T7, T8 | `header_eq` is called on the enum |
| `vm/transitions/journal.rs: PopOrWriteJournalEntry::transition_and_return` | `journal.rs: CoreVM::pop_or_write_journal_entry` | T1, T2, T5, T8 |  |
| `vm/transitions/journal.rs: SysNonCompletableEntry::transition` | `journal.rs: CoreVM::non_completable_entry` | T1, T5 |  |
| `vm/transitions/journal.rs: SysCompletableEntryWithMultipleCompletions::transition_and_return` | `journal.rs: CoreVM::completable_entry`, `journal.rs: CoreVM::create_handles` | T1, T3, T5, T7 |  |
| `vm/transitions/journal.rs: SysSimpleCompletableEntry::transition_and_return` | `journal.rs: CoreVM::simple_completable_entry` | T1, T5 |  |
| `vm/transitions/journal.rs: SysNonCompletableEntryWithCompletion::transition_and_return`, `vm/transitions/journal.rs: CreateSignalHandle::transition_and_return`, `vm/mod.rs: CoreVM::create_signal_handle` | `calls.rs: CoreVM::create_signal_handle` | T1, T2, T6, T7 |  |
| `vm/mod.rs: CoreVM::sys_awakeable`, `vm/mod.rs: awakeable_id_str` | `calls.rs: CoreVM::sys_awakeable` | T7, T8 | returns the signal number; the text of the id is its encoding |
| `vm/mod.rs: CoreVM::sys_input`, `vm/transitions/journal.rs: SysInput::transition_and_return` | `reads.rs: CoreVM::sys_input` | T1, T2, T6, T7, T8 |  |
| `vm/mod.rs: CoreVM::sys_state_get`, `vm/transitions/journal.rs: SysStateGet::transition_and_return` | `reads.rs: CoreVM::sys_state_get` | T1, T2, T6, T7 |  |
| `vm/transitions/journal.rs: process_get_entry_during_replay` | `reads.rs: CoreVM::process_get_entry_during_replay`, `reads.rs: CoreVM::replay_eager_get`, `reads.rs: CoreVM::replay_lazy_get` | T1, T2, T5, T6, T7, T8 |  |
| `vm/mod.rs: CoreVM::sys_state_get_keys`, `vm/transitions/journal.rs: SysStateGetKeys::transition_and_return` | `reads.rs: CoreVM::sys_state_get_keys` | T1, T2, T6, T7 |  |
| `vm/transitions/journal.rs: process_get_entry_keys_during_replay` | `reads.rs: CoreVM::process_get_entry_keys_during_replay`, `reads.rs: CoreVM::replay_eager_get_keys`, `reads.rs: CoreVM::replay_lazy_get_keys` | T1, T2, T5, T6, T7, T8 |  |
| `vm/mod.rs: CoreVM::sys_state_set`, `vm/transitions/journal.rs: SysStateSet::transition` | `calls.rs: CoreVM::sys_state_set` | T1, T2, T6, T7 |  |
| `vm/mod.rs: CoreVM::sys_state_clear`, `vm/transitions/journal.rs: SysStateClear::transition` | `calls.rs: CoreVM::sys_state_clear` | T1, T2, T6, T7 |  |
| `vm/mod.rs: CoreVM::sys_state_clear_all`, `vm/transitions/journal.rs: SysStateClearAll::transition` | `calls.rs: CoreVM::sys_state_clear_all` | T1, T2, T6, T7 |  |
| `vm/mod.rs: CoreVM::sys_sleep` | `calls.rs: CoreVM::sys_sleep` | T5, T6, T8 | the wake-up time in milliseconds, `u128` as upstream's `Duration::as_millis` |
| `vm/mod.rs: CoreVM::sys_call` | `calls.rs: CoreVM::sys_call`, `calls.rs: CoreVM::check_target` | T5, T6, T7, T8 |  |
| `vm/mod.rs: CoreVM::sys_send` | `calls.rs: CoreVM::sys_send`, `calls.rs: CoreVM::check_target` | T5, T6, T7, T8 |  |
| `vm/mod.rs: CoreVM::sys_complete_awakeable` | `calls.rs: CoreVM::sys_complete_awakeable` | T5, T6, T8 |  |
| `vm/mod.rs: CoreVM::sys_complete_signal` | `calls.rs: CoreVM::sys_complete_signal` | T5, T6, T8 | takes no `PayloadOptions`, on both sides: only the machine's option waives the check of the value. Upstream compares it even then, the port does not (F7, in `header_eq`) |
| `vm/mod.rs: CoreVM::sys_cancel_invocation` | `calls.rs: CoreVM::sys_cancel_invocation` | T5, T6, T8 |  |
| `vm/mod.rs: CoreVM::sys_get_promise` | `calls.rs: CoreVM::sys_get_promise` | T5, T6, T8 |  |
| `vm/mod.rs: CoreVM::sys_peek_promise` | `calls.rs: CoreVM::sys_peek_promise` | T5, T6, T8 |  |
| `vm/mod.rs: CoreVM::sys_complete_promise` | `calls.rs: CoreVM::sys_complete_promise` | T5, T6, T8 |  |
| `vm/mod.rs: CoreVM::sys_attach_invocation` | `calls.rs: CoreVM::sys_attach_invocation`, `calls.rs: CoreVM::check_scope` | T5, T6, T7, T8 |  |
| `vm/mod.rs: CoreVM::sys_get_invocation_output` | `calls.rs: CoreVM::sys_get_invocation_output`, `calls.rs: CoreVM::check_scope` | T5, T6, T7, T8 |  |
| `vm/mod.rs: CoreVM::sys_write_output` | `calls.rs: CoreVM::sys_write_output` | T5, T6, T8 |  |
| `vm/mod.rs: CoreVM::sys_end`, `vm/transitions/terminal.rs: SysEnd::transition` | `runs.rs: CoreVM::sys_end` | T1, T2, T7, F2 | commands left in the journal are a mismatch, 570 |
| own | `calls.rs: unwrap_or_default`, `calls.rs: is_empty`, `calls.rs: NonEmptyValue::into` | T5, T6 |  |

### Messages

| Upstream | Port | Tags | |
|---|---|---|---|
| `service_protocol/messages.rs: InputCommandMessage::header_eq` | `messages.rs: InputCommandMessage::header_eq` | T4, T6 |  |
| `service_protocol/messages.rs: OutputCommandMessage::header_eq` | `messages.rs: OutputCommandMessage::header_eq` | T4, T6 |  |
| `service_protocol/messages.rs: SetStateCommandMessage::header_eq` | `messages.rs: SetStateCommandMessage::header_eq` | T4, T6 |  |
| `service_protocol/messages.rs: GetEagerStateCommandMessage::header_eq` | `messages.rs: GetEagerStateCommandMessage::header_eq` | T4, T6 |  |
| `service_protocol/messages.rs: CompletePromiseCommandMessage::header_eq` | `messages.rs: CompletePromiseCommandMessage::header_eq` | T4, T6 |  |
| `service_protocol/messages.rs: SleepCommandMessage::header_eq` | `messages.rs: SleepCommandMessage::header_eq` | T4, T6 |  |
| `service_protocol/messages.rs: CallCommandMessage::header_eq` | `messages.rs: CallCommandMessage::header_eq` | T4, T6 |  |
| `service_protocol/messages.rs: OneWayCallCommandMessage::header_eq` | `messages.rs: OneWayCallCommandMessage::header_eq` | T4, T6 |  |
| `service_protocol/messages.rs: CompleteAwakeableCommandMessage::header_eq` | `messages.rs: CompleteAwakeableCommandMessage::header_eq` | T4, T6 |  |
| `service_protocol/messages.rs: header_eq` | `messages.rs: GetLazyStateCommandMessage::header_eq`, `messages.rs: ClearStateCommandMessage::header_eq`, `messages.rs: ClearAllStateCommandMessage::header_eq`, `messages.rs: GetLazyStateKeysCommandMessage::header_eq`, `messages.rs: GetEagerStateKeysCommandMessage::header_eq`, `messages.rs: GetPromiseCommandMessage::header_eq`, `messages.rs: PeekPromiseCommandMessage::header_eq`, `messages.rs: RunCommandMessage::header_eq`, `messages.rs: AttachInvocationCommandMessage::header_eq`, `messages.rs: GetInvocationOutputCommandMessage::header_eq` | T5, T6 | upstream derives these: every field |
| `service_protocol/messages.rs: header_eq` | `messages.rs: SendSignalCommandMessage::header_eq` | T5, T6, F7 | the same function of upstream again: its comparison of all fields is right for the other types, which have no payload. Of a signal the value is passed over if payloads are not to be compared |
| `service_protocol/messages.rs: ty`, `service_protocol/messages.rs: name` | `messages.rs: CommandMessage::ty` | T5 |  |
| own | `messages.rs: CommandMessage::header_eq` | T5 | calls the one of its type |
| own | `messages.rs: Failure::same`, `messages.rs: Failure::dup`, `messages.rs: NotificationResult::same`, `messages.rs: NotificationResult::dup`, `messages.rs: NotificationId::same`, `messages.rs: NotificationId::dup`, `messages.rs: CommandType::same`, `messages.rs: SignalId::same`, `messages.rs: Target::same` | T6 | derived upstream |
| own | `messages.rs: NotificationResult::is_failure` | T7 |  |
| `service_protocol/messages.rs: RestateMessage::ty`, `service_protocol/messages.rs: NamedCommandMessage::name`, `service_protocol/messages.rs: CommandMessageHeaderEq::header_eq`, `service_protocol/messages.rs: CommandMessageHeaderDiff::write_diff`, `service_protocol/messages.rs: RestateEncodableMessage::encode` | - | not ported | trait declarations |
| `service_protocol/messages.rs: *::write_diff`, `service_protocol/messages.rs: *::fmt`, `service_protocol/messages.rs: *::from`, `service_protocol/messages.rs: *::from'`, `service_protocol/messages.rs: *::encode`, `service_protocol/messages.rs: SuspensionMessage*`, `service_protocol/messages.rs: encode*`, `service_protocol/messages.rs: WithFlags*`, `service_protocol/messages.rs: SendSignalCommandMessage::name` | - | not ported | error texts, conversions for the host, and the codec |
| `vm/errors.rs: *` | - | not ported | error texts; `errors.rs` has the codes |
