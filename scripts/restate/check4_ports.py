"""Controls for what the fourth independent check found (docs/ghost-log/restate/spec-changes.md): which payloads a replay compares, a signal's among
them. Verus must reject each one. The two controls of fix F7 itself are in controls.py."""
P = "ports/restate/"
M = "protocol/Restate/"
G = P + "messages.rs"
SAME = "same_payload(want.payload, held.payload, lax)"
EITHER = "(Some(NotificationResult::Value(_)), Some(NotificationResult::Value(_))) if ignore_payload_equality => true,"
SIGNAL = "&& self.signal_id.same(&other.signal_id)\n            && match"

CASES = [
    # ---- the comparison of a signal ----
    ("check 4: the value of a signal is never compared", [
        (G, EITHER, EITHER.replace(" if ignore_payload_equality", ""))], None),
    ("check 4: without payload checks a signal's failure passes for a value", [
        (G, EITHER, EITHER.replace("NotificationResult::Value(_)", "_"))], None),
    ("check 4: without payload checks the name of a signal is not compared", [
        (G, SIGNAL, "&& (ignore_payload_equality || self.signal_id.same(&other.signal_id))\n            && match")], None),
    # ---- the definitions change along with the code. Only published.rs says what they were ----
    ("check 4: the value of a signal is compared though its check is waived, model too", [
        (G, EITHER, ""),
        (M + "core.rs", SAME, SAME.replace("lax)", "lax && !(want.ty is SendSignal))"))], "in published"),
    ("check 4: without payload checks a failure passes for a value, model too", [
        (M + "core.rs", "a == b || (lax && is_octets(a) && is_octets(b))", "a == b || lax")], "in published"),
    ("check 4: a signal waives the check of its value by itself, helper too", [
        (P + "endpoint.rs", "seq![Arg::Text(target.m()), Arg::Text(name.m())], Some(value.m()), 0), false)", "seq![Arg::Text(target.m()), Arg::Text(name.m())], Some(value.m()), 0), true)"),
        (P + "calls.rs", "Arg::Text(signal_name.m())], Some(value.m()), 0), false, r)", "Arg::Text(signal_name.m())], Some(value.m()), 0), true, r)"),
        (P + "calls.rs", "result: Some(result), entry_name: Octets::empty() }), false, Ghost(c))", "result: Some(result), entry_name: Octets::empty() }), true, Ghost(c))")], "in published"),
    ("check 4: the view of a signal leaves out its value", [
        (G, "signal_arg(self.signal_id)], ids: seq![], payload: self.result.m(), time: 0 }", "signal_arg(self.signal_id)], ids: seq![], payload: None, time: 0 }")], "in published"),
]
