# sdk-shared-core: verification results

Two Verus theorems in [exec_bridge.rs](../../../src/ports/restate/exec_bridge.rs) speak of the ported state machine at any number of endpoints. A run of an endpoint is any
sequence of calls of its public functions (`Calls`): each state follows from the one before by what every call ensures (`later`), and a new attempt can start between
any two calls.

**`theorem_exec_attempt`**: any endpoint, any attempt, any time, and any messages from the runtime. The attempt is `good`:

- R1: what the program took for each id is what arrived for it, in order and each once; each result came through a handle made for its id; and what no one took can still be taken;
- R2: if the program kept to its awaits (`steady`), what it was told of its commands, awaits and results follows from the order of the notifications and from what it did, and what it asked about an open await was
  answered no;
- R3: the commands that answered it are the journal's and then its own, and only its own were sent. If it left the journal, the attempt sent one error, 570, and nothing else.

**`theorem_exec_restate`**: the runs of all endpoints and a run of the runtime that does what the protocol documents, over a transport that keeps the order of each stream.
Then there is a behavior of the [model](spec.md) that ends in the state all of them are in, so every guard held when its action was taken, and

- every attempt is `good`;
- what an attempt took for an id is what the journal has for it, in the journal's order;
- of two attempts that kept to their awaits, the later is told the same of its commands, awaits and results as the earlier one, as far as its program does the same and the journal has the commands;
- an attempt that left the journal has nothing in it;
- a replay that ends with 570 by divergence was made by a program that did something else than the earlier one, if both kept to their awaits, the journal got no command between the two, and the earlier one had used
  all of its commands.

The [property map](property-map.md#notes) says which programs keep to their awaits, and what R2 leaves out: `WaitingExternalProgress`, `ExecuteRun`, ephemeral reads, `RunHandle.replayed`, what the machine says of its own state,
and the errors and suspensions that end an attempt.

**The progress loop of upstream's guide** keeps to its await: [guide.rs](../../../src/ports/restate/guide.rs) runs it through the endpoint's public functions (`progress_loop`, and `settle_loop` for handles that are
awaited together), with anything in between that the guide asks of an SDK.

## What makes the statement mean what it says

- The history that `good` speaks of is what crossed the boundary: messages in, messages out, the program's calls and their answers. None of it is a field of the port.
- [contracts.rs](../../../src/ports/restate/contracts.rs) states the contract of each public function and both theorems a second time, with the premises written out, so none
  can be weakened in the code alone.
- [published.rs](../../../src/ports/restate/published.rs) spells out every definition of the port that they use.
- [twins.rs](../../../src/ports/restate/twins.rs) proves from those contracts alone that two endpoints which look the same answer the same, write the same and look the same afterwards, whatever they are asked. So
  the contracts leave nothing open that a caller sees, but for the choices named below. [trees.rs](../../../src/ports/restate/trees.rs) does it for the tree in a suspension.
- [example.rs](../../../src/protocol/Restate/example.rs) has three attempts at one journal: one that waits for a timer, asks for it while it waits, and takes its result, its replay, which is told the same, and a program that has changed.

## What it does not say

- Anything about Restate's server, the codec, the SDKs above the machine, or the user's program.
- That an await ends, or an invocation finishes.
- That two attempts see the same order if the program does something else while an await is open than to repeat it or to ask whether it has settled, for example a command, or a question about one of two handles that are
  awaited together ([property map](property-map.md#notes)). R2 is `not proved` for such a program, and an unchanged one can end with 570.
- That a 570 always means another program. One that reads state without a record (`ephemeral_state_get`) while the journal still holds a command gets 570 in a replay, unchanged or not. That is no divergence, and upstream's document forbids it
  ([property map](property-map.md#notes)).
- Which of several closures runs first, and which of several ephemeral answers is told first.
- In which order a suspension names what is awaited, and how often.

## Reading the checks

The [checks](gate.md) include 339 controls. Verus must reject 331 with the recorded errors and accept eight, one alternative fix per finding and one equivalent change from review round 2.
The seven controls for F3 and F4 account for five rejections and two accepted fixes.

The differential test uses a fixed seed. Upstream chooses among ready ephemeral notifications in the iteration order of a Rust `HashMap`
(`src/vm/ephemeral_commands.rs`, `any_ready`). That order can change between processes, so counts such as replays by a changed program, questions about an open await and calls after the end can vary from run to run.

## Results

Run on 2026-12-27 with Verus 0.2026.12.20.7c69201. The logs are in [evidence/](evidence/), with local paths replaced. Everything ran on commit `70f015b`; the next one only adds the
logs and this section.

- `check.sh`: 1035 verified, 0 errors; no trusted items.
- `negative_controls.py`: 331 wrong versions rejected, each with the error it names, and 8 other versions accepted: 7 alternative fixes, one per finding, and the port of review round 2 that is not wrong. The wrong ports
  of the four rounds are controls, 34 are for the first two independent checks, and 9 for the fourth, two of them for fix F7. The third and the fifth needed none. Seven are for F3 and F4.
- `diff.sh`: the port and upstream agree on 60,000 random invocations and 89,863 replays, 22,648 of them by a program that changed. It asks 114,440 times about an await that is open, and both sides always say no. After 123,636 of the ends of an
  attempt the program and the runtime go on, with up to seven calls or frames. At 2,825 ends they differ as fix F2 says. The test makes no call where F1 (4,608 times) or F6 (6,265 times) would make them differ.
  9,303 times a replay brings, on purpose, other octets in a payload whose check is waived, and 604 times in one whose check is not. 525 times a replay completes the journal's signal with another value and the check is waived (F7): the port gets the new
  value there and upstream the journal's, and both go on alike. The port as it was before the fourth independent check fails the test at such a signal.
  31 times a closure fails before version 7 with an error of its own that has code 570 and asks for a pause.
- `port_diff.sh`: 12 functions as upstream, 104 changed, 22 only in the port and 102 not ported; each change is tagged and audited.
- `recovery.sh`, which shows F1 to F7 on upstream, and reflex's `ci_local.sh lint`: passed. So did `recovery.sh --compare-pr`: at the head of pull request 134 F1 is gone, and at the head of 136 F7 is.
