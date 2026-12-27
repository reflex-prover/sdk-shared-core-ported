# sdk-shared-core, ported for ReFlex

The Restate SDK shared core case of [ReFlex](https://github.com/reflex-prover/reflex). It has three parts:
- a Verus port of the invocation state machine (`src/vm`) of
  [sdk-shared-core v9.0.0](https://github.com/restatedev/sdk-shared-core/tree/6037dc30cc2aa3c581b28cd84cab153a8da124aa/src/vm);
- the specification it is proved against;
- the proofs, scripts and evidence.

**What is verified.** For any program, any order of its calls, and attempts that can be given up at any time:
- every completion and signal reaches the program once, through its own handle, on the first run and on a replay; signals with one name or number come in the order of the journal;
- a replay sees the same relative order of notifications as the live run: it is told the same of its commands, awaits and results, as far as the journal goes and as long as the program does the same;
- a replay that diverges from the journal writes nothing to it and ends with 570 `JOURNAL_MISMATCH`. While commands remain, the program diverges if it asks for a different next command, awaits what nothing left in the journal settles, or ends.
  This includes an await that must cancel a child while commands remain. It diverges if the journal lacks the child's invocation id or the next command differs from the required cancellation.

Of one attempt the first and the third hold whatever the runtime sends; the order is then the order in which the notifications arrived. Where the journal or two attempts are compared, the runtime is taken to do what the
[protocol document](https://github.com/restatedev/sdk-shared-core/blob/6037dc30cc2aa3c581b28cd84cab153a8da124aa/docs/service-invocation-protocol.md)
says; Restate's server is not part of the case.

**Not every changed program diverges.** What a replay compares is upstream's choice: the type, the name and the arguments of a command, but no times, and of a sleep only the name. If the program or the options waive the check of a payload, any
value passes for any other, and only a failure is still told apart. In the port this holds of the value that completes a signal too. Upstream at the pin compares that one in any case, so there a replay with another value ends with 570
although the check is off ([F7](docs/ghost-log/restate/findings.md)). A program that sleeps for two hours where it slept for one is replayed without an error and goes on to write commands. So is one that changed only after the part that the journal holds. And a call that is refused for what it
asks ends the replay with the code of the refusal, not with 570; it writes nothing to the journal either.

**Not every 570 is a divergence.** A program that calls `ephemeral_state_get` (new in version 8) while the journal still holds a command gets 570, from upstream and from the port, even if it is the program that wrote the journal. Upstream's document allows such
reads only where their effect is recorded otherwise, such as in the closure of a run.

The second is proved for programs that keep to their awaits: once an await has sent the program away (`WaitingExternalProgress`, `ExecuteRun`, `EphemeralNotificationReady`), it does nothing but hand in what
arrives and the outcomes of closures, repeat that await, and ask whether it has settled, until it has. The progress loop of upstream's
[integration guide](https://github.com/restatedev/sdk-shared-core/blob/6037dc30cc2aa3c581b28cd84cab153a8da124aa/docs/sdk-integration.md#5--the-progress-loop) does this, which is proved too: as the guide has it for a
handle that settles the await by itself, and for handles that are awaited together if it asks about none of them before the await has settled.
It is `not proved` for a program that, before that, issues a command, makes a handle for a signal, ends, awaits something else, or asks about one of several handles that are awaited together. What a replay is told of ephemeral reads, of closures that are to be
executed and of waiting is not compared. The [property map](docs/ghost-log/restate/property-map.md#notes) has the exact terms.

The proof covers the port with [seven fixes](docs/ghost-log/restate/findings.md). These include returning 571 for the wrong kind of completion on a tracked child's invocation id handle (F3)
and for a second start on an active stream (F4). The specification has not been reviewed by a person. [HANDOFF.md](HANDOFF.md) has the claim in full, with its assumptions and omissions.

Start with the [case documentation](docs/ghost-log/restate/README.md).

| Path | What it is |
|---|---|
| `src/ports/restate/` | The port: code adapted from sdk-shared-core, plus its proof glue |
| `src/protocol/Restate/` | The specification and its safety proofs |
| `src/restate_harness.rs` | The crate root for checking this case on its own |
| `scripts/restate/` | Checks, differential test, negative controls, recovery witnesses |
| `third_party/restate.lock` | The pinned upstream commit, fetched by `scripts/fetch_restate.sh` |
| `docs/ghost-log/restate/` | Specification, port ledger, host contracts, findings, results |

## Verify

This repository is a submodule of reflex at `cases/sdk-shared-core-ported`. The proofs use ReFlex's framework
(`src/protocol/ghost_log_*.rs`) and its review tools from the reflex checkout around them, so run everything from there.
Use the latest stable Verus, installed as reflex's
[`docs/quickstart.md`](https://github.com/reflex-prover/reflex/blob/main/docs/quickstart.md) describes.

```bash
export VERUS_BIN=/path/to/verus
cases/sdk-shared-core-ported/scripts/restate/check.sh
cases/sdk-shared-core-ported/scripts/restate/diff.sh
cases/sdk-shared-core-ported/scripts/restate/port_diff.sh
cases/sdk-shared-core-ported/scripts/restate/recovery.sh
python3 cases/sdk-shared-core-ported/scripts/restate/negative_controls.py
```

Reflex's crate and CI do not include this case, so these scripts are its only checks.

## Licenses

ReFlex's code is under the [MIT license](LICENSE). The code adapted from sdk-shared-core (`src/ports/restate/`) is under
upstream's MIT license ([`src/ports/restate/LICENSE`](src/ports/restate/LICENSE)).
