"""Controls for what the second independent check found (docs/ghost-log/restate/spec-changes.md): what a 570 asks of the runtime before version 7
of the protocol, and a condition of R2 that no document named. Verus must reject each one."""
P = "ports/restate/"
M = "protocol/Restate/"
V = P + "vm.rs"

IF = "        if e.code == codes::JOURNAL_MISMATCH && self.context.negotiated_protocol_version >= V7 {\n"
RETRY = "        if e.code == codes::JOURNAL_MISMATCH && self.context.negotiated_protocol_version < V7 { e.behavior = ErrorBehavior::Retry; }\n" + IF
RATED = "if x.code == 570 && o.ver >= 7 { o.on_mismatch } else { x.m().1 }"
OLD = "if x.code == 570 { behavior(o, 570) } else { x.m().1 }"

CASES = [
    # ---- before version 7 the behavior of a 570 is left alone, as upstream does ----
    ("check 2: before version 7 a 570 is always to be tried again, as the port had it", [
        (V, IF, RETRY)], None),
    ("check 2: before version 7 a 570 is always to be tried again, helper too", [
        (V, IF, RETRY), (V, RATED, OLD)], None),
    ("check 2: before version 7 a 570 is always to be tried again, helper and model too", [
        (V, IF, RETRY), (V, RATED, OLD),
        (M + "attempt.rs", "behavior: if code == mismatch() && o.ver >= 7 { o.on_mismatch } else { b }", "behavior: if code == mismatch() { behavior(o, code) } else { b }")], "in published"),
    ("check 2: the options do not decide about a mismatch in any version", [
        (V, IF, IF.replace(" >= V7", " > 9"))], None),
    # ---- R2 needs no condition on what the replay used ----
    ("check 2: R2 holds only as far as the replay has used the commands too", [
        (M + "outcome.rs", " && used_by(o, x, n) <= recorded(r, x.no)\n        ==> same_answers(x.obs, y.obs, n)",
         " && used_by(o, x, n) <= recorded(r, x.no) && used_by(o, x, n) <= y.issued.len()\n        ==> same_answers(x.obs, y.obs, n)")], "in published"),
    ("assert(false) where two attempts did the same", [
        (M + "pair.rs", "    } else { assert(cx =~= seq![]); assert(cy =~= seq![]); }\n", "    } else { assert(cx =~= seq![]); assert(cy =~= seq![]); }\n    assert(false);\n")], "in protocol::Restate::pair"),
]
