# sdk-shared-core: host contract

What the port leaves to others. The messages that arrive, the program's calls, their arguments and their order are arbitrary unless a row says
otherwise.

| Provider | Contract | Checked by |
|---|---|---|
| The runtime, for one attempt (`theorem_exec_attempt`) | Nothing. Any messages in any order, known or not | |
| The runtime, across attempts (`theorem_exec_restate`) | It does what `docs/service-invocation-protocol.md` says ([runtime.rs](../../../src/protocol/Restate/runtime.rs)): it keeps the journal, sends it first and then what is appended, appends what the current stream sends, and acks a run's result to the stream that proposed it | premise `runtime_ok` |
| The transport | What an endpoint or the runtime reads was sent before, to it, on that stream, and is read in the order of the stream | premise `net_ok`; the numbers in `Packet` |
| The codec (`src/service_protocol/encoding.rs`, `prost`) | A frame becomes one message with the fields of its octets, or `Malformed` with an error. Unknown fields of a message mean nothing. What is written reads back the same at the runtime. Before version 7 a suspension is written as the lists of all ids that its tree names (`SuspensionMessageV6`), without the combinators | `scripts/restate/diff.sh`: upstream decodes and encodes every message there |
| `String::from_utf8` | Tells whether octets are text. State keys come as text | `diff.sh`, through the conversions |
| The host: start | Every attempt has the options, the `AwaitingOnPolicy` and the protocol version of the first (`start`). The version is one that `CoreVM::new` accepts | precondition of `start` |
| The host: one attempt at a time | An endpoint runs one attempt after another. Attempts that run at once are different endpoints | the driver keeps to it |
| The host: numbers | The streams that one endpoint runs have ascending numbers | `may`, guard of `Start` in the model |
| The host: errors | What it reports through `notify_error`, and the error of a closure that failed, may have any code, 570 too | |
| `RetryPolicy` | Any answer, as long as it is a function of the tries it is asked about | the trait's `decides` and `pauses`. Upstream's `RetryPolicy` is a value |
| The clock | Any times | |
| Allocation | Succeeds | |

[example.rs](../../../src/protocol/Restate/example.rs) shows three attempts that take what such a runtime sends for one journal. No example of a whole run, with the runtime
and the network, has been worked out, so that the premises of `theorem_exec_restate` can be met together is argued, not proved: each action of the runtime needs only what `rt_can` says.

Not ported: `src/explicit_recovery/`, `src/state/`, `src/sql/`, `src/tunnel/`, the codec, the choice of the protocol version, response heads, the texts and the
metadata of errors, tracing, the ids that `StartMessage` gives the program (invocation id, key, random seed), and the text of an
awakeable's id.
