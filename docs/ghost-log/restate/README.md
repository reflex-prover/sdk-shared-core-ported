# sdk-shared-core: the state machine of one invocation

- **Implementation:** [restatedev/sdk-shared-core](https://github.com/restatedev/sdk-shared-core), commit
  `6037dc30cc2aa3c581b28cd84cab153a8da124aa` (v9.0.0, 2026-12-18).
- **Component:** `src/vm`, the `CoreVM`: it reads the journal the runtime sends, matches the program's calls against it, writes new
  commands, and gives completions and signals to the program. Also `header_eq` of `src/service_protocol/messages.rs`.
- **Entry points:** the methods of the `VM` trait: `notify_input`, `notify_input_closed`, `notify_error`, `take_output`,
  `is_ready_to_execute`, `state`, `do_await`, `is_completed`, `take_notification`, the `sys_*` calls, `propose_run_completion`,
  `ephemeral_state_get`, `take_ephemeral_notification`, `sys_end`.
- **Host:** the codec of the service protocol, the SDK that calls the machine, the user's program, and the runtime at the other end of
  the stream. See the [host contract](host-contract.md).
- **Specification:** [spec.md](spec.md). Not reviewed by a person.
- **Claim:** [property-map.md](property-map.md), proved by `theorem_exec_attempt` and `theorem_exec_restate`. Every completion and signal goes to
  its handle once, and those with one id in the journal's order; a replay sees the same relative order of
  notifications as the live run, if the program keeps to its awaits as the progress loop of upstream's guide does; a replay that diverges writes nothing and ends
  with 570. R2 is `not proved` for other programs ([which ones](property-map.md#notes)).
- **Results and checks:** [verification-summary.md](verification-summary.md), [gate.md](gate.md).
- **Findings:** [findings.md](findings.md).
