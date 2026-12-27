# sdk-shared-core: recovery paths

Every error, retry, suspension and restart path of `src/vm` at 6037dc30, in groups. `scripts/restate/recovery.sh` runs each group on unmodified
upstream and checks the behavior, including the text of each expected panic.

| Group | Paths (`src/vm/`) | Behavior on upstream | In the port |
|---|---|---|---|
| P1 the journal is broken or incomplete | transitions/input.rs:31, 67, 77, 101, 106, 129, 147, 193; mod.rs:356-360 | The attempt ends with one error: 571 for a message out of place or an input that closes early, 500 for one that makes no sense by itself | Same |
| P2 suspend and resume | transitions/async_results.rs:154; transitions/terminal.rs:22-45; mod.rs:201 | With the input closed, an await that nothing can settle ends the attempt with a suspension. What comes afterwards is ignored. The next attempt gets the journal with the result, and writes none of the old commands again | Same |
| P3 a closure fails, or its result is acked | transitions/journal.rs:849-875; async_results_state.rs:121 | By the policy, the attempt ends with an error and is retried, pauses, or the failure is proposed as the result. A run with a result in the journal does not run again. An ack of nothing is 571 | Same |
| P4 the first error wins | transitions/mod.rs:52-97; mod.rs:415; transitions/terminal.rs:47-61 | One error is written. A call after the end gives an error and writes nothing | Same, but F2 |
| P5 an argument is refused | mod.rs:173, 782-783, 826-839, 927-940, 954-955, 1347, 1418 | The attempt ends with 500, or with 573 for a feature of a later protocol version. Of the call itself nothing is written | Same |
| P6 an ephemeral read that cannot be answered, or an answer to one out of place | transitions/ephemeral.rs:46, 58, 59, 91, 114; transitions/async_results.rs:139 | With the input closed 500; while the journal still holds a command 570, also for the program that wrote this journal, unchanged. In the closure of a run neither a live run nor its replay meets the 570. An answer that arrives, or is taken, while the journal still holds a command: 571 | Same. The 570 is no divergence, so R3b and the converse of R3 do not speak of it ([property map](property-map.md#notes)) |
| P7 a replay diverges | transitions/journal.rs:425-426, 473, 597, 642, 955-957, 1021; transitions/async_results.rs:106 | 570 and nothing else, for another type, another header and an added await. With the payload checks off another value is no difference, but for a signal (F7) | Same, and F2 and F7: 570 for a program that ends early, and none for another value of a signal whose check is waived |
| P8 a call in the wrong state | transitions/journal.rs:174, 264, 295, 397, 574, 973; transitions/async_results.rs:198, 225, 252 | 571, or the error the attempt already has | Same |
| P9 a program goes on past an await that has not settled | transitions/async_results.rs:106 | Replayed unchanged at the journal it wrote, it gets 570 at the await. The comment there says that no program does this | Same. R3a and R3b hold; R2 and the converse of R3 do not speak of such a program ([property map](property-map.md#notes)) |
| P10 a program asks about one of two handles that are awaited together | mod.rs, `is_completed` | While it waits it is told which of the two has arrived; a replay that has both tells it something else | Same. R2 is `not proved` for such a program |
| F3 a timer completion for a tracked child's invocation id | mod.rs:524, 582 | Panic on lookup for cancellation or on taking the result | Both paths end the attempt with 571 |
| F4 a second start in the same stream | transitions/input.rs:38–85, mod.rs:582 | The old timer result is lost and awaiting it gives 570. With a child still tracked, taking a new timer result can panic | Refuse the second start with 571 |
| Other findings | [findings.md](findings.md) | As the findings say | Fixed |

The machine writes nothing durable itself. What survives an attempt is the runtime's journal: P2 and P3 show that an attempt picks it up where the last one
left it.

Panics. transitions/journal.rs:890, run_state.rs:74 and async_results_state.rs:558 are reached only by a caller that passes a handle it was never
given, or proposes the result of a handle that is no run in progress; the port ends the attempt with an error, or treats the handle as pending. async_results_state.rs:697 and
context.rs:245 cannot be reached. The version check in `CoreVM::new` (mod.rs:262-285) is the [host's](host-contract.md).
