"""Controls for what the first independent check asked for (docs/ghost-log/restate/spec-changes.md): R2 for the progress loop of upstream's guide,
and the conditions of the converse of R3. Each one changes the statement, the model or the loop, and Verus must reject it."""
P = "ports/restate/"
M = "protocol/Restate/"
A = M + "attempt.rs"
G = P + "guide.rs"
STEP = "in protocol::Restate::step"

CASES = [
    # ---- what a program may do while an await is open ----
    ("check 1: a program may ask about any handle while an await is open", [
        (A, "        (Some((g, _)), Event::Peek(h) | Event::Take(h)) => settles(g, h),\n", "        (Some((g, _)), Event::Peek(h) | Event::Take(h)) => settles(g, h) || true,\n")], STEP),
    ("check 1: a program may await something else while an await is open", [
        (A, "        (Some((g, _)), Event::Poll { f, .. }) => f == g,\n", "        (Some(_), Event::Poll { .. }) => true,\n")], STEP),
    ("check 1: a program may issue a command while an await is open", [
        (A, "        | (_, Event::Read(_)) | (_, Event::TakeRead(_)) => true,\n", "        | (_, Event::Read(_)) | (_, Event::TakeRead(_)) | (_, Event::Ask { .. }) => true,\n")], STEP),
    ("check 1: a program that asks about its open await has left it, as before", [
        (A, "        (Some((g, _)), Event::Peek(h) | Event::Take(h)) => settles(g, h),\n", "")], "in guide"),
    ("check 1: what is asked about an open await is a part of the story", [
        (A, "(e is Peek || e is Take) && keeps_await(a, e) }", "(e is Peek || e is Take) && keeps_await(a, e) && false }")], STEP),
    ("check 1: an await stays open when an ephemeral answer comes before it was looked at", [
        (A, "    if end is Ready || end is Cancelled || (end is Read && a.wait is None && !unsettled(o, a.core, f)) { None }", "    if end is Ready || end is Cancelled { None }")], STEP),
    ("check 1: an ephemeral answer closes the await", [
        (A, "    if end is Ready || end is Cancelled || (end is Read && a.wait is None && !unsettled(o, a.core, f)) { None }", "    if end is Ready || end is Cancelled || end is Read { None }")], "in published"),
    ("check 1: a child of a join settles it", [
        (M + "step.rs", "    ensures !settles(Fut::All(seq![Fut::One(h), Fut::One(k)]), h),\n", "    ensures settles(Fut::All(seq![Fut::One(h), Fut::One(k)]), h),\n")], STEP),
    # ---- the statements ----
    ("check 1: R2 does not say what the questions about an open await are told", [
        (M + "props.rs", "all_told(o, a.arrived, a.issued, a.obs) && told_no(a.meanwhile) }", "all_told(o, a.arrived, a.issued, a.obs) }")], "in published"),
    ("check 1: a replay may be told another answer to a command", [
        (M + "props.rs", "(#[trigger] x[i]).out == y[i].out }", "(#[trigger] x[i]).out == y[i].out || x[i].out is Answer }")], "in published"),
    ("check 1: a replay is refused only if its program changed, whatever has been written since", [
        (M + "outcome.rs", "y.broke is Some && known(r, y.no) == recorded(r, x.no) && known(r, y.no) <= x.issued.len() ==> !repeats(y, x)\n}", "y.broke is Some && known(r, y.no) <= x.issued.len() ==> !repeats(y, x)\n}"),
        (M + "outcome.rs", "y.broke is Some && known(r, y.no) == recorded(r, x.no) && known(r, y.no) <= x.issued.len() {\n", "y.broke is Some && known(r, y.no) <= x.issued.len() {\n        assert(known(r, y.no) <= recorded(r, x.no));\n")], "in protocol::Restate::outcome"),
    ("check 1: a replay is refused only if its program changed, however far the earlier attempt went", [
        (M + "outcome.rs", " && known(r, y.no) <= x.issued.len() ==> !repeats(y, x)", " ==> !repeats(y, x)"),
        (M + "outcome.rs", "known(r, y.no) == recorded(r, x.no) && known(r, y.no) <= x.issued.len() {\n", "known(r, y.no) == recorded(r, x.no) {\n")], "in protocol::Restate::outcome"),
    ("check 1: a replay is refused only if its program changed, though it gave up an await", [
        (M + "outcome.rs", "    x.steady && y.steady && y.broke is Some", "    y.broke is Some")], "in protocol::Restate::outcome"),
    # ---- the loop ----
    ("check 1: the loop asks about another handle than the one it awaits", [
        (G, "        if completed(x, Ghost(f), handle) {\n", "        let _ = completed(x, Ghost(f), 1);\n        if completed(x, Ghost(f), handle) {\n")], None),
    ("check 1: the loop awaits another future when it comes back", [
        (G, "        let future = sdk.future();\n        let r = awaited(x, future);\n", "        let future = UnresolvedFuture::Single(handle);\n        let r = awaited(x, future);\n")], None),
    ("check 1: the loop sets a timer when it is sent away", [
        (G, "        AwaitResponse::WaitingExternalProgress { .. } => sdk.await_external_progress(x),\n",
         "        AwaitResponse::WaitingExternalProgress { .. } => { let _ = x.call(Syscall::Sleep { name: Octets(Vec::new()), wake_up_time: 0 }); },\n")], None),
    ("check 1: the SDK side of the loop may do anything to the attempt", [
        (G, "    &&& now(y).steady == now(x).steady && now(y).wait == now(x).wait\n", "")], None),
    ("check 1: the SDK side of the loop may act for the program", [
        (G, "    &&& now(y).obs == now(x).obs\n", "")], None),
    ("check 1: the loop awaits the handle without a question before it, it is said", [
        (G, "        Some(n) => seq![asked(h, false), awaits(", "        Some(n) => seq![awaits(")], None),
    ("check 1: the replay does the same in the loop, though the first question was answered otherwise", [
        (G, "        ({ let k = a.len() as int; (a + loop_acts(h, m, v))[k].out == (b + loop_acts(h, n, w))[k].out }),\n", "")], None),
    ("check 1: being sent away shows in what the loop did, it is said", [
        (G, "spec fn away(x: Endpoint, h: nat, before: Seq<Obs>) -> bool { now(x).wait is Some && now(x).obs == before.push(asked(h, false)) }",
            "spec fn away(x: Endpoint, h: nat, before: Seq<Obs>) -> bool { now(x).wait is Some && now(x).obs == before.push(asked(h, false)).push(asked(h, false)) }")], None),
    ("assert(false) in the progress loop, when it is sent away", [
        (G, "        AwaitResponse::WaitingExternalProgress { .. } => sdk.await_external_progress(x),\n",
         "        AwaitResponse::WaitingExternalProgress { .. } => { sdk.await_external_progress(x); proof { assert(false); } },\n")], None),
    ("assert(false) in the progress loop, when it has the result", [
        (G, "            let r = taken(x, Ghost(f), handle);\n", "            let r = taken(x, Ghost(f), handle);\n            proof { assert(false); }\n")], None),
    ("assert(false) at the end of the progress loop", [
        (G, "    proof { lemma_in_order(*x, f); }\n    Ok(Progress::Going)\n", "    proof { lemma_in_order(*x, f); assert(false); }\n    Ok(Progress::Going)\n")], None),
    ("check 1: the loop for a join asks about a part of it between two rounds", [
        (G, "            Ok(away) => if let Err(e) = sent_away(x, sdk, away) { proof { lemma_in_order(*x, f); } return Err(e); },\n            Err(e) => { proof { lemma_in_order(*x, f); } return Err(e); },\n        }\n    }\n    proof { lemma_in_order(*x, f); }\n    Ok(Settled::Going)\n",
         "            Ok(away) => { let _ = x.is_completed(1); if let Err(e) = sent_away(x, sdk, away) { proof { lemma_in_order(*x, f); } return Err(e); } },\n            Err(e) => { proof { lemma_in_order(*x, f); } return Err(e); },\n        }\n    }\n    proof { lemma_in_order(*x, f); }\n    Ok(Settled::Going)\n")], None),
    ("assert(false) in the loop for a join, when the await has settled", [
        (G, "            Ok(AwaitResponse::AnyCompleted) => { proof { lemma_in_order(*x, f); } return Ok(Settled::Yes); },\n",
         "            Ok(AwaitResponse::AnyCompleted) => { proof { lemma_in_order(*x, f); assert(false); } return Ok(Settled::Yes); },\n")], None),
    ("assert(false) at the end of the loop for a join", [
        (G, "    proof { lemma_in_order(*x, f); }\n    Ok(Settled::Going)\n", "    proof { lemma_in_order(*x, f); assert(false); }\n    Ok(Settled::Going)\n")], None),
    ("assert(false) at the end of the example", [
        (M + "example.rs", "    assert(story().take(7) =~= story());\n", "    assert(story().take(7) =~= story());\n    assert(false);\n")], "in protocol::Restate::example"),
]
