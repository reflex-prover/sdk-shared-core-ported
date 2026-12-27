# sdk-shared-core: gate

Run from a reflex checkout with this repository mounted at `cases/sdk-shared-core-ported`. Each script exits 0 when it passes.

| Script | What it checks | Log in `evidence/` |
|---|---|---|
| `scripts/restate/check.sh` | No forbidden attribute; ghost logs created only where `surface/ghost-sites.txt` says; the calls in `surface/top.txt` are made; Verus on the whole case; step contracts, StateMatch, ghost fields and I/O boundary; the trusted manifest is empty; `audit-surface.md` is current | `check.log` |
| `scripts/restate/negative_controls.py --evidence FILE` | Each named wrong version (`controls.py`, `wrong_ports.py`, `review1_ports.py`, `review2_ports.py`, `review3_ports.py`, `review4_ports.py`, `check1_ports.py`, `check2_ports.py`, `check4_ports.py`) is rejected with the error it names, and each alternative fix verifies | `negative-controls.txt` |
| `scripts/restate/diff.sh` | The port and unmodified upstream agree on 60,000 random invocations with about 90,000 replays, about a quarter of them by a program that changed, and a quarter in which payloads are other octets than in the journal, mostly where their check is waived: every result, every message, every error code and the state, also of calls and frames after the end, of questions about an await that is open, and of errors of the host with the codes that the machine itself uses | `diff.log` |
| `scripts/restate/port_diff.sh` | Each function that differs from upstream carries a tag and has a row in `port-audit.md` | `port_diff.log` |
| `scripts/restate/recovery.sh` | Upstream behaves as [recovery-paths.md](recovery-paths.md) says for F1 through F7 and each recovery group. The optional `--compare-pr` also runs at the heads of upstream's pull requests 134 (F1) and 136 (F7) | `recovery.log` |
| `scripts/ci_local.sh lint` (reflex) | Reflex's own lints, with this case mounted | `ci_lint.log` |

`diff.sh` counts the ends of an attempt at which F2 makes the port differ. It takes no result while a cancellation is owed (F1), and lists no keys after a clear (F6). Where a
replay brings another value of a signal and its check is waived (F7), it gives the port that value and upstream the journal's, and the two have to go on alike.
Upstream chooses among ready runs and ephemeral answers in hash map order, so counts can vary even with a fixed seed. The test does not generate the inputs for F3, F4 or F5.
`recovery.sh` checks them on upstream.
