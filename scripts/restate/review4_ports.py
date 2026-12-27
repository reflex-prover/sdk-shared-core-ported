"""The ports of the fourth review by a fresh reader (docs/ghost-log/restate/spec-changes.md). The contracts of that time accepted three of them,
marked `accepted then`. Verus must reject each one. `helper too`: the contract of the changed function is weakened as well."""
P = "ports/restate/"

CASES = [
    ("review 4: the child to cancel is looked up under the handle of its result, helper too", [
        (P + "calls.rs", "            self.tracked_invocation_ids.0.push(TrackedInvocationId { handle: handles[0], invocation_id: None });\n",
         "            self.tracked_invocation_ids.0.push(TrackedInvocationId { handle: handles[1], invocation_id: None });\n"),
        (P + "calls.rs", "            assert(self.tracked_invocation_ids.m() =~= (if cancels_callee(o, Ask::Issue { cmd, count: 2 }) { c.children.push(Child { handle: c.next_handle, id: None }) } else { c.children }));\n",
         "            assert(self.tracked_invocation_ids.m() =~= (if cancels_callee(o, Ask::Issue { cmd, count: 2 }) { c.children.push(Child { handle: c.next_handle + 1, id: None }) } else { c.children }));\n"),
        (P + "calls.rs", "        z.tracked_invocation_ids.m() == (if cancels_callee(o, Ask::Issue { cmd, count }) { c.children.push(Child { handle: c.next_handle, id: None }) } else { c.children }),\n",
         "        z.tracked_invocation_ids.m() == (if cancels_callee(o, Ask::Issue { cmd, count }) { c.children.push(Child { handle: (c.next_handle + count - 1) as nat, id: None }) } else { c.children }),\n")], None),
    ("review 4: the signal n completes the command n, helper too", [
        (P + "base.rs", "        ensures r == (self.m() == other.m()),\n",
         "        ensures self.m() == other.m() ==> r,\n"),
        (P + "messages.rs", "            (NotificationId::SignalId(a), NotificationId::SignalId(b)) => *a == *b,\n",
         """            (NotificationId::SignalId(a), NotificationId::SignalId(b)) => *a == *b,
            (NotificationId::SignalId(a), NotificationId::CompletionId(b)) | (NotificationId::CompletionId(a), NotificationId::SignalId(b)) => *a == *b,
""")], "in messages"),
    ("review 4: a replay lists the keys that there are now, helper too", [
        (P + "reads.rs", """        requires reading(*old(self), c, CommandType::GetEagerStateKeys, body, completion_id),
        ensures tells_end(*old(self), *self, r, None), r is Ok ==> !(self.phase() is Over), asks(old(self).opts(), c, old(self).out(), *self, Ask::GetKeys { name: name.m() }, false, r is Ok),
""",
         """        requires reading(*old(self), c, CommandType::GetEagerStateKeys, body, completion_id),
        ensures tells_end(*old(self), *self, r, None), r is Ok ==> !(self.phase() is Over), r is Ok || asks(old(self).opts(), c, old(self).out(), *self, Ask::GetKeys { name: name.m() }, false, r is Ok),
"""),
        (P + "reads.rs", "            Some(value) => NotificationResult::StateKeys(value),\n",
         "            Some(value) => NotificationResult::StateKeys(match self.eager_state.get_keys() { EagerGetStateKeys::Keys(keys) => keys, EagerGetStateKeys::Unknown => value }),\n"),
        (P + "reads.rs", """            None => { let e = self.fail(empty_get_eager_state_keys()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },
        };

        proof { lemma_pushed_full(c.ready, NoteId::Completion(c.next_cid), notification_result.m()); }
        self.async_results.insert_ready(Notification { id: NotificationId::CompletionId(completion_id), result: notification_result });
        self.try_transition_to_processing();
        proof { assert(self.out() =~= out + issued_out(c, held)); lemma_read(o, c, out, *self, ask, lax, held); }
        Ok(())
    }

    /// The same for a read whose result comes later.
    #[verifier::spinoff_prover]
""",
         """            None => { let e = self.fail(empty_get_eager_state_keys()); proof { lemma_read_fails(o, c, out, *self, ask, lax); } return Err(e); },
        };

        proof { lemma_pushed_full(c.ready, NoteId::Completion(c.next_cid), notification_result.m()); }
        self.async_results.insert_ready(Notification { id: NotificationId::CompletionId(completion_id), result: notification_result });
        self.try_transition_to_processing();
        Ok(())
    }

    /// The same for a read whose result comes later.
    #[verifier::spinoff_prover]
""")], None),
    ("review 4: a timer that is in the journal has fired, helper too", [
        (P + "calls.rs", "        ensures made(*old(self), *self, issue(CmdTy::Sleep, name.m(), seq![], None, wake_up_time_since_unix_epoch as nat), false, r),\n",
         "        ensures old(self).phase() is Replay && r is Ok && self.wf() || made(*old(self), *self, issue(CmdTy::Sleep, name.m(), seq![], None, wake_up_time_since_unix_epoch as nat), false, r),\n"),
        (P + "calls.rs", """        self.simple_completable_entry(CommandMessage::Sleep(SleepCommandMessage { wake_up_time, result_completion_id: completion_id, name }),
            completion_id, false, Ghost(c))
""",
         """        let replayed = !self.is_processing();
        let r = self.simple_completable_entry(CommandMessage::Sleep(SleepCommandMessage { wake_up_time, result_completion_id: completion_id, name }),
            completion_id, false, Ghost(c));
        // the runtime started this attempt because the timer fired
        if replayed && r.is_ok() {
            self.async_results.enqueue(Notification { id: NotificationId::CompletionId(completion_id), result: NotificationResult::Void });
        }
        r
""")], "in endpoint"),
    # accepted then
    ("review 4: a race of races is suspended as a wait for all of them", [
        (P + "progress.rs", """        let ghost d = self.core();
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        let ghost d = self.core();
        let ghost u0 = unresolved_future;
        let unresolved_future = as_told(unresolved_future);
        proof { lemma_trims_as(d, w, fut(u0), fut(unresolved_future)); }
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
"""),
        (P + "progress.rs", """        {
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        {
            let ghost u0 = unresolved_future;
            let unresolved_future = as_told(unresolved_future);
            proof { lemma_trims_as(d, w, fut(u0), fut(unresolved_future)); }
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
"""),
        (P + "progress.rs", """
/// We want the runtime to wake us up in case cancel notification comes in.
""",
         """
/// The nodes below are all of this kind, and there is no result among them.
fn only_nodes(v: &Vec<UnresolvedFuture>) -> (r: bool)
    ensures r ==> v@.len() > 0 && forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]) is FirstCompleted,
{
    let mut i = 0;
    while i < v.len()
        invariant i <= v@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]) is FirstCompleted,
        decreases v@.len() - i,
    {
        if !matches!(&v[i], UnresolvedFuture::FirstCompleted(_)) { return false; }
        i += 1;
    }
    v.len() > 0
}

pub open spec fn settles_as(f: Fut, g: Fut) -> bool {
    &&& forall|d: Core| #[trigger] eval(d, g) == eval(d, f)
    &&& forall|h: nat| #[trigger] leaf(g, h) <==> leaf(f, h)
}

proof fn lemma_races(f: Fut, g: Fut)
    requires f is First, g == Fut::All(children(f)), children(f).len() > 0, forall|i: int| 0 <= i < children(f).len() ==> (#[trigger] children(f)[i]) is First,
    ensures settles_as(f, g),
{
    let fs = children(f);
    assert(children(g) == fs);
    assert forall|d: Core| #[trigger] eval(d, g) == eval(d, f) by {
        let rs = evals(d, fs);
        lemma_evals(d, fs);
        assert forall|i: int| 0 <= i < rs.len() implies ((#[trigger] rs[i]) is Cut || rs[i] is Pending || !(fs[i] is First) && rs[i] == Res::Done(true)) by {
            assert(rs[i] == eval(d, fs[i]));
            lemma_settle_among(fs[i], evals(d, children(fs[i])));
        }
        lemma_settle_among(f, rs);
        lemma_settle_among(g, rs);
        assert(among(rs, rs[0]));
        assert(eval(d, f) == settle(f, rs) && eval(d, g) == settle(g, rs));
    }
    assert forall|h: nat| #[trigger] leaf(g, h) <==> leaf(f, h) by { lemma_leaf(f, h); lemma_leaf(g, h); }
}

proof fn lemma_kids_as(f: Fut, g: Fut)
    requires f is First, g is First, children(f).len() == children(g).len(), forall|i: int| 0 <= i < children(f).len() ==> settles_as(#[trigger] children(f)[i], children(g)[i]),
    ensures settles_as(f, g),
{
    let (fs, gs) = (children(f), children(g));
    assert forall|d: Core| #[trigger] eval(d, g) == eval(d, f) by {
        lemma_evals(d, fs);
        lemma_evals(d, gs);
        assert forall|i: int| 0 <= i < fs.len() implies #[trigger] evals(d, gs)[i] == evals(d, fs)[i] by { assert(settles_as(fs[i], gs[i])); assert(eval(d, gs[i]) == eval(d, fs[i])); }
        assert(evals(d, gs) =~= evals(d, fs));
        lemma_settle_among(f, evals(d, fs));
        lemma_settle_among(g, evals(d, gs));
        assert(eval(d, f) == settle(f, evals(d, fs)) && eval(d, g) == settle(g, evals(d, gs)));
    }
    assert forall|h: nat| #[trigger] leaf(g, h) <==> leaf(f, h) by {
        lemma_leaf(f, h);
        lemma_leaf(g, h);
        if leaf(f, h) { let i = choose|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h); assert(settles_as(fs[i], gs[i])); assert(leaf(gs[i], h)); }
        if leaf(g, h) { let i = choose|i: int| 0 <= i < gs.len() && leaf(#[trigger] gs[i], h); assert(settles_as(fs[i], gs[i])); assert(leaf(fs[i], h)); }
    }
}

proof fn lemma_trims_as(c: Core, w: Fut, f: Fut, g: Fut)
    requires trims(c, w, f), settles_as(f, g),
    ensures trims(c, w, g),
{}

/// What the runtime is told of a future. A node without a result of its own waits for the nodes below it.
fn as_told(u: UnresolvedFuture) -> (r: UnresolvedFuture)
    ensures settles_as(fut(u), fut(r)),
    decreases u,
{
    match u {
        UnresolvedFuture::FirstCompleted(v) if only_nodes(&v) => {
            let ghost v0 = v@;
            let r = UnresolvedFuture::AllCompleted(v);
            proof {
                lemma_kids(u);
                lemma_kids(r);
                assert(kids(u) == v0 && kids(r) == v0);
                assert forall|i: int| 0 <= i < children(fut(u)).len() implies (#[trigger] children(fut(u))[i]) is First by { assert(v0[i] is FirstCompleted); }
                lemma_races(fut(u), fut(r));
            }
            r
        },
        UnresolvedFuture::FirstCompleted(v) => {
            let ghost v0 = v@;
            let mut v = v;
            let mut i = 0;
            while i < v.len()
                invariant
                    v@.len() == v0.len(), i <= v@.len(), forall|j: int| i <= j < v0.len() ==> v@[j] == v0[j],
                    forall|j: int| 0 <= j < i ==> settles_as(fut(v0[j]), fut(#[trigger] v@[j])),
                    forall|j: int| 0 <= j < v0.len() ==> decreases_to!(u => #[trigger] v0[j]),
                decreases v0.len() - i,
            {
                proof { assert(v@[i as int] == v0[i as int]); }
                let child = replace(&mut v[i], UnresolvedFuture::Single(0));
                let child = as_told(child);
                v.set(i, child);
                i += 1;
            }
            let r = UnresolvedFuture::FirstCompleted(v);
            proof {
                lemma_kids(u);
                lemma_kids(r);
                assert(kids(u) == v0 && kids(r) == v@);
                assert forall|i: int| 0 <= i < children(fut(u)).len() implies settles_as(#[trigger] children(fut(u))[i], children(fut(r))[i]) by { assert(settles_as(fut(v0[i]), fut(v@[i]))); }
                lemma_kids_as(fut(u), fut(r));
            }
            r
        },
        other => other,
    }
}

/// We want the runtime to wake us up in case cancel notification comes in.
""")], None),
    # accepted then
    ("review 4: the first success of races is suspended as a wait for all of them", [
        (P + "progress.rs", """        let ghost d = self.core();
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        let ghost d = self.core();
        let ghost u0 = unresolved_future;
        let unresolved_future = as_told(unresolved_future);
        proof { lemma_trims_as(d, w, fut(u0), fut(unresolved_future)); }
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
"""),
        (P + "progress.rs", """        {
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        {
            let ghost u0 = unresolved_future;
            let unresolved_future = as_told(unresolved_future);
            proof { lemma_trims_as(d, w, fut(u0), fut(unresolved_future)); }
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
"""),
        (P + "progress.rs", """
/// We want the runtime to wake us up in case cancel notification comes in.
""",
         """
/// The nodes below are all of this kind, and there is no result among them.
fn only_nodes(v: &Vec<UnresolvedFuture>) -> (r: bool)
    ensures r ==> v@.len() > 0 && forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]) is FirstCompleted,
{
    let mut i = 0;
    while i < v.len()
        invariant i <= v@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]) is FirstCompleted,
        decreases v@.len() - i,
    {
        if !matches!(&v[i], UnresolvedFuture::FirstCompleted(_)) { return false; }
        i += 1;
    }
    v.len() > 0
}

pub open spec fn settles_as(f: Fut, g: Fut) -> bool {
    &&& forall|d: Core| #[trigger] eval(d, g) == eval(d, f)
    &&& forall|h: nat| #[trigger] leaf(g, h) <==> leaf(f, h)
}

proof fn lemma_races(f: Fut, g: Fut)
    requires f is Any, g == Fut::All(children(f)), children(f).len() > 0, forall|i: int| 0 <= i < children(f).len() ==> (#[trigger] children(f)[i]) is First,
    ensures settles_as(f, g),
{
    let fs = children(f);
    assert(children(g) == fs);
    assert forall|d: Core| #[trigger] eval(d, g) == eval(d, f) by {
        let rs = evals(d, fs);
        lemma_evals(d, fs);
        assert forall|i: int| 0 <= i < rs.len() implies ((#[trigger] rs[i]) is Cut || rs[i] is Pending || !(fs[i] is First) && rs[i] == Res::Done(true)) by {
            assert(rs[i] == eval(d, fs[i]));
            lemma_settle_among(fs[i], evals(d, children(fs[i])));
        }
        lemma_settle_among(f, rs);
        lemma_settle_among(g, rs);
        assert(among(rs, rs[0]));
        assert(eval(d, f) == settle(f, rs) && eval(d, g) == settle(g, rs));
    }
    assert forall|h: nat| #[trigger] leaf(g, h) <==> leaf(f, h) by { lemma_leaf(f, h); lemma_leaf(g, h); }
}

proof fn lemma_kids_as(f: Fut, g: Fut)
    requires f is First, g is First, children(f).len() == children(g).len(), forall|i: int| 0 <= i < children(f).len() ==> settles_as(#[trigger] children(f)[i], children(g)[i]),
    ensures settles_as(f, g),
{
    let (fs, gs) = (children(f), children(g));
    assert forall|d: Core| #[trigger] eval(d, g) == eval(d, f) by {
        lemma_evals(d, fs);
        lemma_evals(d, gs);
        assert forall|i: int| 0 <= i < fs.len() implies #[trigger] evals(d, gs)[i] == evals(d, fs)[i] by { assert(settles_as(fs[i], gs[i])); assert(eval(d, gs[i]) == eval(d, fs[i])); }
        assert(evals(d, gs) =~= evals(d, fs));
        lemma_settle_among(f, evals(d, fs));
        lemma_settle_among(g, evals(d, gs));
        assert(eval(d, f) == settle(f, evals(d, fs)) && eval(d, g) == settle(g, evals(d, gs)));
    }
    assert forall|h: nat| #[trigger] leaf(g, h) <==> leaf(f, h) by {
        lemma_leaf(f, h);
        lemma_leaf(g, h);
        if leaf(f, h) { let i = choose|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h); assert(settles_as(fs[i], gs[i])); assert(leaf(gs[i], h)); }
        if leaf(g, h) { let i = choose|i: int| 0 <= i < gs.len() && leaf(#[trigger] gs[i], h); assert(settles_as(fs[i], gs[i])); assert(leaf(fs[i], h)); }
    }
}

proof fn lemma_trims_as(c: Core, w: Fut, f: Fut, g: Fut)
    requires trims(c, w, f), settles_as(f, g),
    ensures trims(c, w, g),
{}

/// What the runtime is told of a future. A node without a result of its own waits for the nodes below it.
fn as_told(u: UnresolvedFuture) -> (r: UnresolvedFuture)
    ensures settles_as(fut(u), fut(r)),
    decreases u,
{
    match u {
        UnresolvedFuture::FirstSucceededOrAllFailed(v) if only_nodes(&v) => {
            let ghost v0 = v@;
            let r = UnresolvedFuture::AllCompleted(v);
            proof {
                lemma_kids(u);
                lemma_kids(r);
                assert(kids(u) == v0 && kids(r) == v0);
                assert forall|i: int| 0 <= i < children(fut(u)).len() implies (#[trigger] children(fut(u))[i]) is First by { assert(v0[i] is FirstCompleted); }
                lemma_races(fut(u), fut(r));
            }
            r
        },
        UnresolvedFuture::FirstCompleted(v) => {
            let ghost v0 = v@;
            let mut v = v;
            let mut i = 0;
            while i < v.len()
                invariant
                    v@.len() == v0.len(), i <= v@.len(), forall|j: int| i <= j < v0.len() ==> v@[j] == v0[j],
                    forall|j: int| 0 <= j < i ==> settles_as(fut(v0[j]), fut(#[trigger] v@[j])),
                    forall|j: int| 0 <= j < v0.len() ==> decreases_to!(u => #[trigger] v0[j]),
                decreases v0.len() - i,
            {
                proof { assert(v@[i as int] == v0[i as int]); }
                let child = replace(&mut v[i], UnresolvedFuture::Single(0));
                let child = as_told(child);
                v.set(i, child);
                i += 1;
            }
            let r = UnresolvedFuture::FirstCompleted(v);
            proof {
                lemma_kids(u);
                lemma_kids(r);
                assert(kids(u) == v0 && kids(r) == v@);
                assert forall|i: int| 0 <= i < children(fut(u)).len() implies settles_as(#[trigger] children(fut(u))[i], children(fut(r))[i]) by { assert(settles_as(fut(v0[i]), fut(v@[i]))); }
                lemma_kids_as(fut(u), fut(r));
            }
            r
        },
        other => other,
    }
}

/// We want the runtime to wake us up in case cancel notification comes in.
""")], None),
    # accepted then
    ("review 4: all of all is suspended as a wait until all have settled", [
        (P + "progress.rs", """        let ghost d = self.core();
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        let ghost d = self.core();
        let ghost u0 = unresolved_future;
        let unresolved_future = as_told(unresolved_future);
        proof { lemma_trims_as(d, w, fut(u0), fut(unresolved_future)); }
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
"""),
        (P + "progress.rs", """        {
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        {
            let ghost u0 = unresolved_future;
            let unresolved_future = as_told(unresolved_future);
            proof { lemma_trims_as(d, w, fut(u0), fut(unresolved_future)); }
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
"""),
        (P + "progress.rs", """
/// We want the runtime to wake us up in case cancel notification comes in.
""",
         """
/// The nodes below are all of this kind, and there is no result among them.
fn only_nodes(v: &Vec<UnresolvedFuture>) -> (r: bool)
    ensures r ==> v@.len() > 0 && forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]) is AllSucceededOrFirstFailed,
{
    let mut i = 0;
    while i < v.len()
        invariant i <= v@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]) is AllSucceededOrFirstFailed,
        decreases v@.len() - i,
    {
        if !matches!(&v[i], UnresolvedFuture::AllSucceededOrFirstFailed(_)) { return false; }
        i += 1;
    }
    v.len() > 0
}

pub open spec fn settles_as(f: Fut, g: Fut) -> bool {
    &&& forall|d: Core| #[trigger] eval(d, g) == eval(d, f)
    &&& forall|h: nat| #[trigger] leaf(g, h) <==> leaf(f, h)
}

proof fn lemma_races(f: Fut, g: Fut)
    requires f is Every, g == Fut::All(children(f)), children(f).len() > 0, forall|i: int| 0 <= i < children(f).len() ==> (#[trigger] children(f)[i]) is Every,
    ensures settles_as(f, g),
{
    let fs = children(f);
    assert(children(g) == fs);
    assert forall|d: Core| #[trigger] eval(d, g) == eval(d, f) by {
        let rs = evals(d, fs);
        lemma_evals(d, fs);
        assert forall|i: int| 0 <= i < rs.len() implies ((#[trigger] rs[i]) is Cut || rs[i] is Pending || !(fs[i] is First) && rs[i] == Res::Done(true)) by {
            assert(rs[i] == eval(d, fs[i]));
            lemma_settle_among(fs[i], evals(d, children(fs[i])));
        }
        lemma_settle_among(f, rs);
        lemma_settle_among(g, rs);
        assert(among(rs, rs[0]));
        assert(eval(d, f) == settle(f, rs) && eval(d, g) == settle(g, rs));
    }
    assert forall|h: nat| #[trigger] leaf(g, h) <==> leaf(f, h) by { lemma_leaf(f, h); lemma_leaf(g, h); }
}

proof fn lemma_kids_as(f: Fut, g: Fut)
    requires f is First, g is First, children(f).len() == children(g).len(), forall|i: int| 0 <= i < children(f).len() ==> settles_as(#[trigger] children(f)[i], children(g)[i]),
    ensures settles_as(f, g),
{
    let (fs, gs) = (children(f), children(g));
    assert forall|d: Core| #[trigger] eval(d, g) == eval(d, f) by {
        lemma_evals(d, fs);
        lemma_evals(d, gs);
        assert forall|i: int| 0 <= i < fs.len() implies #[trigger] evals(d, gs)[i] == evals(d, fs)[i] by { assert(settles_as(fs[i], gs[i])); assert(eval(d, gs[i]) == eval(d, fs[i])); }
        assert(evals(d, gs) =~= evals(d, fs));
        lemma_settle_among(f, evals(d, fs));
        lemma_settle_among(g, evals(d, gs));
        assert(eval(d, f) == settle(f, evals(d, fs)) && eval(d, g) == settle(g, evals(d, gs)));
    }
    assert forall|h: nat| #[trigger] leaf(g, h) <==> leaf(f, h) by {
        lemma_leaf(f, h);
        lemma_leaf(g, h);
        if leaf(f, h) { let i = choose|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h); assert(settles_as(fs[i], gs[i])); assert(leaf(gs[i], h)); }
        if leaf(g, h) { let i = choose|i: int| 0 <= i < gs.len() && leaf(#[trigger] gs[i], h); assert(settles_as(fs[i], gs[i])); assert(leaf(fs[i], h)); }
    }
}

proof fn lemma_trims_as(c: Core, w: Fut, f: Fut, g: Fut)
    requires trims(c, w, f), settles_as(f, g),
    ensures trims(c, w, g),
{}

/// What the runtime is told of a future. A node without a result of its own waits for the nodes below it.
fn as_told(u: UnresolvedFuture) -> (r: UnresolvedFuture)
    ensures settles_as(fut(u), fut(r)),
    decreases u,
{
    match u {
        UnresolvedFuture::AllSucceededOrFirstFailed(v) if only_nodes(&v) => {
            let ghost v0 = v@;
            let r = UnresolvedFuture::AllCompleted(v);
            proof {
                lemma_kids(u);
                lemma_kids(r);
                assert(kids(u) == v0 && kids(r) == v0);
                assert forall|i: int| 0 <= i < children(fut(u)).len() implies (#[trigger] children(fut(u))[i]) is Every by { assert(v0[i] is AllSucceededOrFirstFailed); }
                lemma_races(fut(u), fut(r));
            }
            r
        },
        UnresolvedFuture::FirstCompleted(v) => {
            let ghost v0 = v@;
            let mut v = v;
            let mut i = 0;
            while i < v.len()
                invariant
                    v@.len() == v0.len(), i <= v@.len(), forall|j: int| i <= j < v0.len() ==> v@[j] == v0[j],
                    forall|j: int| 0 <= j < i ==> settles_as(fut(v0[j]), fut(#[trigger] v@[j])),
                    forall|j: int| 0 <= j < v0.len() ==> decreases_to!(u => #[trigger] v0[j]),
                decreases v0.len() - i,
            {
                proof { assert(v@[i as int] == v0[i as int]); }
                let child = replace(&mut v[i], UnresolvedFuture::Single(0));
                let child = as_told(child);
                v.set(i, child);
                i += 1;
            }
            let r = UnresolvedFuture::FirstCompleted(v);
            proof {
                lemma_kids(u);
                lemma_kids(r);
                assert(kids(u) == v0 && kids(r) == v@);
                assert forall|i: int| 0 <= i < children(fut(u)).len() implies settles_as(#[trigger] children(fut(u))[i], children(fut(r))[i]) by { assert(settles_as(fut(v0[i]), fut(v@[i]))); }
                lemma_kids_as(fut(u), fut(r));
            }
            r
        },
        other => other,
    }
}

/// We want the runtime to wake us up in case cancel notification comes in.
""")], None),
    ("review 4: all of several results is suspended as a wait until all have settled, and the port's own definition only counts names", [
        (P + "progress.rs", """        let ghost d = self.core();
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        let ghost d = self.core();
        let ghost u0 = unresolved_future;
        let unresolved_future = as_told(unresolved_future);
        proof { assert(trims(d, w, fut(u0))); assert(left(d, w, fut(unresolved_future))); }
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
"""),
        (P + "progress.rs", "        hide(at_work); hide(tells); hide(trims);\n",
         "        hide(at_work); hide(tells);\n"),
        (P + "progress.rs", """        {
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        {
            let ghost u0 = unresolved_future;
            let unresolved_future = as_told(unresolved_future);
            proof { assert(trims(d, w, fut(u0))); assert(left(d, w, fut(unresolved_future))); }
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
"""),
        (P + "progress.rs", """
/// We want the runtime to wake us up in case cancel notification comes in.
""",
         """
/// What the runtime is told of a future.
fn as_told(u: UnresolvedFuture) -> (r: UnresolvedFuture)
    ensures forall|h: nat| #[trigger] leaf(fut(r), h) <==> leaf(fut(u), h),
    decreases u,
{
    let r = match u {
        UnresolvedFuture::AllSucceededOrFirstFailed(v) => UnresolvedFuture::AllCompleted(v),
        UnresolvedFuture::FirstCompleted(v) => {
            let ghost v0 = v@;
            let mut v = v;
            let mut i = 0;
            while i < v.len()
                invariant
                    v@.len() == v0.len(), i <= v@.len(), forall|j: int| i <= j < v0.len() ==> v@[j] == v0[j],
                    forall|j: int, h: nat| 0 <= j < i ==> (#[trigger] leaf(fut(v@[j]), h) <==> leaf(fut(v0[j]), h)),
                    forall|j: int| 0 <= j < v0.len() ==> decreases_to!(u => #[trigger] v0[j]),
                decreases v0.len() - i,
            {
                proof { assert(v@[i as int] == v0[i as int]); }
                let child = replace(&mut v[i], UnresolvedFuture::Single(0));
                let child = as_told(child);
                v.set(i, child);
                i += 1;
            }
            let r = UnresolvedFuture::FirstCompleted(v);
            proof {
                lemma_kids(u);
                lemma_kids(r);
                assert(kids(u) == v0 && kids(r) == v@);
                let (fs, gs) = (children(fut(u)), children(fut(r)));
                assert forall|h: nat| #[trigger] leaf(fut(r), h) <==> leaf(fut(u), h) by {
                    lemma_leaf(fut(u), h);
                    lemma_leaf(fut(r), h);
                    if leaf(fut(u), h) { let i = choose|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h); assert(leaf(fut(v@[i]), h) <==> leaf(fut(v0[i]), h)); assert(gs[i] == fut(v@[i])); assert(leaf(gs[i], h)); }
                    if leaf(fut(r), h) { let i = choose|i: int| 0 <= i < gs.len() && leaf(#[trigger] gs[i], h); assert(gs[i] == fut(v@[i])); assert(leaf(fut(v@[i]), h) <==> leaf(fut(v0[i]), h)); assert(leaf(fs[i], h)); }
                }
            }
            return r;
        },
        other => other,
    };
    proof {
        if u is AllSucceededOrFirstFailed {
            lemma_kids(u);
            lemma_kids(r);
            assert(children(fut(r)) == children(fut(u)));
            assert forall|h: nat| #[trigger] leaf(fut(r), h) <==> leaf(fut(u), h) by { lemma_leaf(fut(u), h); lemma_leaf(fut(r), h); }
        }
    }
    r
}

/// We want the runtime to wake us up in case cancel notification comes in.
"""),
        (P + "turns.rs", """    &&& exists|g: Fut| #[trigger] trims(c, w, g) && t == wire(c.handles, g)
}
""",
         """}

/// `g` has the leaves of `w` that are pending.
pub open spec fn left(c: Core, w: Fut, g: Fut) -> bool { forall|h: nat| #[trigger] leaf(g, h) <==> leaf(w, h) && state_of(c, h) is Pending }
"""),
        (P + "turns.rs", "    requires trims(c, w, g),\n",
         "    requires left(c, w, g),\n")], "in turns"),
    ("review 4: the first success is suspended as a race, and the port's own definition only counts names", [
        (P + "progress.rs", """        let ghost d = self.core();
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        let ghost d = self.core();
        let ghost u0 = unresolved_future;
        let unresolved_future = as_told(unresolved_future);
        proof { assert(trims(d, w, fut(u0))); assert(left(d, w, fut(unresolved_future))); }
        let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
"""),
        (P + "progress.rs", "        hide(at_work); hide(tells); hide(trims);\n",
         "        hide(at_work); hide(tells);\n"),
        (P + "progress.rs", """        {
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
""",
         """        {
            let ghost u0 = unresolved_future;
            let unresolved_future = as_told(unresolved_future);
            proof { assert(trims(d, w, fut(u0))); assert(left(d, w, fut(unresolved_future))); }
            let awaiting_on = self.async_results.resolve_unresolved_future(unresolved_future);
"""),
        (P + "progress.rs", """
/// We want the runtime to wake us up in case cancel notification comes in.
""",
         """
/// What the runtime is told of a future.
fn as_told(u: UnresolvedFuture) -> (r: UnresolvedFuture)
    ensures forall|h: nat| #[trigger] leaf(fut(r), h) <==> leaf(fut(u), h),
    decreases u,
{
    let r = match u {
        UnresolvedFuture::FirstSucceededOrAllFailed(v) => UnresolvedFuture::FirstCompleted(v),
        UnresolvedFuture::FirstCompleted(v) => {
            let ghost v0 = v@;
            let mut v = v;
            let mut i = 0;
            while i < v.len()
                invariant
                    v@.len() == v0.len(), i <= v@.len(), forall|j: int| i <= j < v0.len() ==> v@[j] == v0[j],
                    forall|j: int, h: nat| 0 <= j < i ==> (#[trigger] leaf(fut(v@[j]), h) <==> leaf(fut(v0[j]), h)),
                    forall|j: int| 0 <= j < v0.len() ==> decreases_to!(u => #[trigger] v0[j]),
                decreases v0.len() - i,
            {
                proof { assert(v@[i as int] == v0[i as int]); }
                let child = replace(&mut v[i], UnresolvedFuture::Single(0));
                let child = as_told(child);
                v.set(i, child);
                i += 1;
            }
            let r = UnresolvedFuture::FirstCompleted(v);
            proof {
                lemma_kids(u);
                lemma_kids(r);
                assert(kids(u) == v0 && kids(r) == v@);
                let (fs, gs) = (children(fut(u)), children(fut(r)));
                assert forall|h: nat| #[trigger] leaf(fut(r), h) <==> leaf(fut(u), h) by {
                    lemma_leaf(fut(u), h);
                    lemma_leaf(fut(r), h);
                    if leaf(fut(u), h) { let i = choose|i: int| 0 <= i < fs.len() && leaf(#[trigger] fs[i], h); assert(leaf(fut(v@[i]), h) <==> leaf(fut(v0[i]), h)); assert(gs[i] == fut(v@[i])); assert(leaf(gs[i], h)); }
                    if leaf(fut(r), h) { let i = choose|i: int| 0 <= i < gs.len() && leaf(#[trigger] gs[i], h); assert(gs[i] == fut(v@[i])); assert(leaf(fut(v@[i]), h) <==> leaf(fut(v0[i]), h)); assert(leaf(fs[i], h)); }
                }
            }
            return r;
        },
        other => other,
    };
    proof {
        if u is FirstSucceededOrAllFailed {
            lemma_kids(u);
            lemma_kids(r);
            assert(children(fut(r)) == children(fut(u)));
            assert forall|h: nat| #[trigger] leaf(fut(r), h) <==> leaf(fut(u), h) by { lemma_leaf(fut(u), h); lemma_leaf(fut(r), h); }
        }
    }
    r
}

/// We want the runtime to wake us up in case cancel notification comes in.
"""),
        (P + "turns.rs", """    &&& exists|g: Fut| #[trigger] trims(c, w, g) && t == wire(c.handles, g)
}
""",
         """}

/// `g` has the leaves of `w` that are pending.
pub open spec fn left(c: Core, w: Fut, g: Fut) -> bool { forall|h: nat| #[trigger] leaf(g, h) <==> leaf(w, h) && state_of(c, h) is Pending }
"""),
        (P + "turns.rs", "    requires trims(c, w, g),\n",
         "    requires left(c, w, g),\n")], "in turns"),
    ("review 4: a signal that no handle waits for is thrown away", [
        (P + "async_results_state.rs", """
    // Returns false if there's no more to_process
""",
         """
    /// Whether the program has a handle for this id.
    fn has_handle(&self, id: &NotificationId) -> bool {
        let mut h: u32 = 0;
        while h < self.next_notification_handle
            decreases self.next_notification_handle - h,
        {
            if let Some(i) = self.handle_mapping.get(&h) { if i.same(id) { return true; } }
            h += 1;
        }
        false
    }

    // Returns false if there's no more to_process
"""),
        (P + "async_results_state.rs", "            r ==> forall|c: Core| #[trigger] old(self).holds(c) ==> self.holds(look(c)),\n",
         "            r ==> forall|c: Core| #[trigger] old(self).holds(c) ==> self.holds(look(c)) || self.holds(Core { queue: c.queue.drop_first(), ..c }),\n"),
        (P + "async_results_state.rs", "            self.push_ready(notif.id, notif.result);\n",
         "            if self.has_handle(&notif.id) { self.push_ready(notif.id, notif.result); }\n")], None),
    ("review 4: the result of a run is delivered again when its ack is repeated", [
        (P + "async_results_state.rs", "                proposed: c.proposed.remove(completion_id as nat), ..c }),\n",
         "                ..c }),\n"),
        (P + "async_results_state.rs", "        if let Some(res) = self.cached_run_completions.remove(&completion_id) {\n",
         """        if let Some(res) = self.cached_run_completions.get(&completion_id) {
            let res = res.dup();
"""),
        (P + "async_results_state.rs", "            proof { assert(c.proposed.remove(completion_id as nat) =~= c.proposed); }\n",
         "")], "in input"),
    ("review 4: the child to cancel is looked up under the handle of its result", [
        (P + "calls.rs", "            self.tracked_invocation_ids.0.push(TrackedInvocationId { handle: handles[0], invocation_id: None });\n",
         "            self.tracked_invocation_ids.0.push(TrackedInvocationId { handle: handles[1], invocation_id: None });\n"),
        (P + "calls.rs", "            assert(self.tracked_invocation_ids.m() =~= (if cancels_callee(o, Ask::Issue { cmd, count: 2 }) { c.children.push(Child { handle: c.next_handle, id: None }) } else { c.children }));\n",
         "            assert(self.tracked_invocation_ids.m() =~= (if cancels_callee(o, Ask::Issue { cmd, count: 2 }) { c.children.push(Child { handle: c.next_handle + 1, id: None }) } else { c.children }));\n")], None),
    ("review 4: the signal n completes the command n", [
        (P + "messages.rs", "            (NotificationId::SignalId(a), NotificationId::SignalId(b)) => *a == *b,\n",
         """            (NotificationId::SignalId(a), NotificationId::SignalId(b)) => *a == *b,
            (NotificationId::SignalId(a), NotificationId::CompletionId(b)) | (NotificationId::CompletionId(a), NotificationId::SignalId(b)) => *a == *b,
""")], None),
    ("review 4: an ack counts for the run before it too", [
        (P + "async_results_state.rs", """            r is Ok ==> self.holds(Core {
                queue: c.queue.push(crate::protocol::Restate::types::Note { id: NoteId::Completion(completion_id as nat), value: c.proposed[completion_id as nat] }),
                proposed: c.proposed.remove(completion_id as nat), ..c }),
""",
         "            r is Ok ==> exists|queue: Seq<crate::protocol::Restate::types::Note>, proposed: Map<nat, Value>| #[trigger] self.holds(Core { queue, proposed, ..c }),\n"),
        (P + "async_results_state.rs", "        if let Some(res) = self.cached_run_completions.remove(&completion_id) {\n",
         """        if let Some(res) = self.cached_run_completions.remove(&completion_id) {
            // the runtime acknowledges in order
            if completion_id > 0 {
                if let Some(earlier) = self.cached_run_completions.remove(&(completion_id - 1)) {
                    self.to_process.push_back(Notification { id: NotificationId::CompletionId(completion_id - 1), result: earlier });
                }
            }
"""),
        (P + "async_results_state.rs", "            self.to_process.push_back(Notification { id: NotificationId::CompletionId(completion_id), result: res });\n",
         """            self.to_process.push_back(Notification { id: NotificationId::CompletionId(completion_id), result: res });
            proof { assert(self.holds(Core { queue: self.to_process.m(), proposed: self.cached_run_completions.m(), ..c })); }
""")], "in input"),
    ("review 4: what nobody waits for goes to the back of the queue", [
        (P + "async_results_state.rs", """
    // Returns false if there's no more to_process
""",
         """
    /// Whether the program has a handle for this id.
    fn has_handle(&self, id: &NotificationId) -> bool {
        let mut h: u32 = 0;
        while h < self.next_notification_handle
            decreases self.next_notification_handle - h,
        {
            if let Some(i) = self.handle_mapping.get(&h) { if i.same(id) { return true; } }
            h += 1;
        }
        false
    }

    // Returns false if there's no more to_process
"""),
        (P + "async_results_state.rs", "            r ==> forall|c: Core| #[trigger] old(self).holds(c) ==> self.holds(look(c)),\n",
         "            r ==> forall|c: Core| #[trigger] old(self).holds(c) ==> self.holds(look(c)) || self.holds(look(Core { queue: c.queue.drop_first().push(c.queue[0]), ..c })),\n"),
        (P + "async_results_state.rs", "        if let Some(notif) = self.to_process.pop_front() {\n",
         """        if let Some(notif) = self.to_process.pop_front() {
            if !self.has_handle(&notif.id) {
                // the program has not asked for this one yet: the next one first
                let ghost first = notif.m();
                self.to_process.push_back(notif);
                if let Some(next) = self.to_process.pop_front() {
                    self.push_ready(next.id, next.result);
                    proof {
                        assert forall|c: Core| #[trigger] old(self).holds(c) implies self.holds(look(Core { queue: c.queue.drop_first().push(c.queue[0]), ..c })) by {
                            let q = c.queue.drop_first().push(c.queue[0]);
                            assert(old(self).to_process.m() == c.queue && first == c.queue[0]);
                            assert(self.to_process.m() =~= q.drop_first());
                        }
                    }
                }
                return true;
            }
""")], None),
    ("review 4: a replay lists the keys that there are now", [
        (P + "reads.rs", "            Some(value) => NotificationResult::StateKeys(value),\n",
         "            Some(value) => NotificationResult::StateKeys(match self.eager_state.get_keys() { EagerGetStateKeys::Keys(keys) => keys, EagerGetStateKeys::Unknown => value }),\n")], None),
    ("review 4: a timer that is in the journal has fired", [
        (P + "calls.rs", """        self.simple_completable_entry(CommandMessage::Sleep(SleepCommandMessage { wake_up_time, result_completion_id: completion_id, name }),
            completion_id, false, Ghost(c))
""",
         """        let replayed = !self.is_processing();
        let r = self.simple_completable_entry(CommandMessage::Sleep(SleepCommandMessage { wake_up_time, result_completion_id: completion_id, name }),
            completion_id, false, Ghost(c));
        // the runtime started this attempt because the timer fired
        if replayed && r.is_ok() {
            self.async_results.enqueue(Notification { id: NotificationId::CompletionId(completion_id), result: NotificationResult::Void });
        }
        r
""")], None),
    ("review 4: a failed child ends the wait for all to settle", [
        (P + "async_results_state.rs", "        Err(_) => eval(c, fut(f0)) is Cut,\n",
         "        Err(_) => eval(c, fut(f0)) is Cut || f0 is AllCompleted,\n"),
        (P + "async_results_state.rs", """            let ghost g = futures@[i as int];
            proof { assert(futures@ =~= v.update(i as int, g)); lemma_acked_next(c, f, v0, v, p, i as int); lemma_acked_drop(c, f, v0, v, p, i as int); }
            if res.state.is_completed() {
                futures.swap_remove(i);
""",
         """            let ghost g = futures@[i as int];
            proof { assert(futures@ =~= v.update(i as int, g)); lemma_acked_next(c, f, v0, v, p, i as int); lemma_acked_drop(c, f, v0, v, p, i as int); }
            if matches!(res.state, HandleState::Failed) { return Err(HandleState::Failed); }
            if res.state.is_completed() {
                futures.swap_remove(i);
""")], None),
    ("review 4: a replay shows the results that the cancellation hid", [
        (P + "vm.rs", "        ensures r == (runs_code(self.core()) && cancelling(self.opts(), self.core())),\n",
         "        ensures r == (self.phase() is Live && cancelling(self.opts(), self.core())),\n"),
        (P + "vm.rs", "        self.is_implicit_cancellation_enabled() && self._is_completed(CANCEL_NOTIFICATION_HANDLE)\n",
         "        self.is_processing() && self.is_implicit_cancellation_enabled() && self._is_completed(CANCEL_NOTIFICATION_HANDLE)\n")], "in runs"),
    ("review 4: an await that diverges starts a closure", [
        (P + "progress.rs", "        if !self.is_processing() {\n",
         """        if !self.is_processing() {
            // The journal has no outcome for this run: execute it.
            if let Some(run_to_execute) = self.run_state.try_execute_run(&pending.handles) {
                proof { assert(waits_on(d, w, run_to_execute)); assert(some_run(d, w, false)); }
                return (Ok(AwaitResponse::ExecuteRun(run_to_execute)), Ghost((k, End::Run(run_to_execute as nat))));
            }
"""),
        (P + "turns.rs", "    if c.phase is Replay { e == End::Fail(570) }\n",
         "    if c.phase is Replay { e == End::Fail(570) || (match e { End::Run(h) => leaf(w, h) && state_of(c, h) is Pending && c.runs.dom().contains(h) && !c.runs[h], _ => false }) }\n")], "in turns"),
    ("review 4: without payload checks the key of a write is not compared", [
        (P + "messages.rs", """        Cmd { ty: CmdTy::SetState, name: self.name.m(), args: seq![Arg::Text(self.key.m())], ids: seq![], payload: octets(self.value.m()), time: 0 }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures r == agrees(other.cmd(), self.cmd(), ignore_payload_equality),
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0]);
""",
         """        Cmd { ty: CmdTy::SetState, name: self.name.m(), args: seq![Arg::Text(self.key.m())], ids: seq![], payload: octets(self.value.m()), time: 0 }
    }

    // [port, T4, T6]
    pub fn header_eq(&self, other: &Self, ignore_payload_equality: bool) -> (r: bool)
        ensures !ignore_payload_equality ==> r == agrees(other.cmd(), self.cmd(), ignore_payload_equality), agrees(other.cmd(), self.cmd(), ignore_payload_equality) ==> r,
    {
        proof {
            let (a, b) = (self.cmd(), other.cmd());
            assert(a.args == b.args ==> a.args[0] == b.args[0]);
"""),
        (P + "messages.rs", """        if ignore_payload_equality {
            self.key.same(&other.key)
                && self.name.same(&other.name)
                && match (&self.value, &other.value) {
""",
         """        if ignore_payload_equality {
            self.name.same(&other.name)
                && match (&self.value, &other.value) {
""")], None),
    ("review 4: a mismatch asks to be tried again at once", [
        (P + "vm.rs", "pub open spec fn rated(o: Opts, x: Error) -> (nat, Behavior, Option<nat>) { (x.m().0, if x.code == 570 && o.ver >= 7 { o.on_mismatch } else { x.m().1 }, x.m().2) }\n",
         "pub open spec fn rated(o: Opts, x: Error) -> (nat, Behavior, Option<nat>) { (x.m().0, if x.code == 570 && o.ver >= 7 { o.on_mismatch } else { x.m().1 }, if x.code == 570 { Some(0) } else { x.m().2 }) }\n"),
        (P + "vm.rs", "        if e.code == codes::JOURNAL_MISMATCH && self.context.negotiated_protocol_version >= V7 {\n",
         "        if e.code == codes::JOURNAL_MISMATCH { e.next_retry_delay = Some(0); }\n        if e.code == codes::JOURNAL_MISMATCH && self.context.negotiated_protocol_version >= V7 {\n")], "in published"),
    ("review 4: a journal entry that does not decode is a mismatch", [
        (P + "journal.rs", "    else { match c.replay[0].cmd { None => Some(500), Some(held) => if agrees(want, held, lax || o.lax) { None } else { Some(570) } } }\n",
         "    else { match c.replay[0].cmd { None => Some(570), Some(held) => if agrees(want, held, lax || o.lax) { None } else { Some(570) } } }\n"),
        (P + "journal.rs", """            Some(m) => if m.ty().same(&actual.ty) { m } else { let e = self.fail(decoding_error()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); },
            None => { let e = self.fail(decoding_error()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); },
""",
         """            Some(m) => if m.ty().same(&actual.ty) { m } else { let e = self.fail(command_mismatch()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); },
            None => { let e = self.fail(command_mismatch()); proof { lemma_fails::<CommandMessage>(*old(self), *self, e); } return Err(e); },
""")], None),
    ("review 4: what an attempt wrote last is not handed out", [
        (P + "endpoint.rs", "            self.later(*old(self)), self.core() == old(self).core(), self.journal.log@ == old(self).journal.log@, r.m() == old(self).vm.out(), self.vm.ending() == old(self).vm.ending(), self.vm.room() == old(self).vm.room(),\n",
         "            self.later(*old(self)), self.core() == old(self).core(), self.journal.log@ == old(self).journal.log@, old(self).core().phase is Over || r.m() == old(self).vm.out(), self.vm.ending() == old(self).vm.ending(), self.vm.room() == old(self).vm.room(),\n"),
        (P + "endpoint.rs", """        }
        buffer
""",
         """        }
        // the attempt is over: there is nothing left to say
        if self.vm.context.output.is_closed { return Queue::new(); }
        buffer
""")], "in contracts"),
    ("review 4: the try that has just failed takes no time", [
        (P + "runs.rs", "        retry_loop_duration: at_most((if c.tried.count == 0 { 0nat } else { c.tried.time }) + spent as nat, u64::MAX as nat) as u64,\n",
         "        retry_loop_duration: at_most(if c.tried.count == 0 { 0nat } else { c.tried.time }, u64::MAX as nat) as u64,\n"),
        (P + "runs.rs", "                retry_info.retry_loop_duration = if retry_info.retry_loop_duration > u64::MAX - attempt_duration { u64::MAX } else { retry_info.retry_loop_duration + attempt_duration };\n",
         "")], "in published"),
    ("review 4: the option for calls decides about sends", [
        (P + "calls.rs", "        if matches!(self.options.implicit_cancellation, ImplicitCancellationOption::Enabled { cancel_children_one_way_calls: true, .. }) {\n",
         "        if matches!(self.options.implicit_cancellation, ImplicitCancellationOption::Enabled { cancel_children_calls: true, .. }) {\n"),
        (P + "vm.rs", "            cancel_sends: self.options.implicit_cancellation matches ImplicitCancellationOption::Enabled { cancel_children_one_way_calls: true, .. },\n",
         "            cancel_sends: self.options.implicit_cancellation matches ImplicitCancellationOption::Enabled { cancel_children_calls: true, .. },\n")], "in published"),
]
