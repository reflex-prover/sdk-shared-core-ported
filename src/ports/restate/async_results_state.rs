use vstd::prelude::*;
use super::base::*;
use super::errors::*;
use super::messages::*;
use super::resolve::*;
use super::walk::*;
use crate::protocol::Restate::types::{Bytes, Fut, NoteId, Tree, Value};
use crate::protocol::Restate::core::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

pub const CANCEL_NOTIFICATION_HANDLE: u32 = 1;

pub struct AsyncResultsState {
    pub to_process: Queue<Notification>,
    // Deliveries ready to be taken, in arrival order per notification id.
    // Entries are never empty: the entry is removed when its last delivery is taken.
    pub ready: Table<NotificationId, Queue<NotificationResult>>,

    // We cache the results of the run completions executed during this attempt.
    // From protocol >= v7
    pub cached_run_completions: Table<u32, NotificationResult>,

    pub handle_mapping: Table<u32, NotificationId>,
    pub next_notification_handle: u32,
}

pub enum ResolveFutureResult {
    // The shared core has enough information to unblock the SDK, allowing it to take notifications.
    AnyCompleted,
    // The shared core needs some external input to make progress on this future.
    WaitExternalInput(PendingFuture),
}

pub struct PendingFuture {
    // The future, trimmed of the completed nodes.
    pub future: UnresolvedFuture,
    // The leaf handles of the trimmed future.
    pub handles: Vec<u32>,
    // True if the future would complete once the proposed run completions waiting for their ack get acked.
    pub resolvable_by_run_acks: bool,
}

#[derive(Clone, Copy)]
pub enum HandleState {
    Succeeded,
    Failed,
    Pending,
}

impl Model for HandleState {
    type M = Res;
    open spec fn m(&self) -> Res { match *self { HandleState::Succeeded => Res::Done(true), HandleState::Failed => Res::Done(false), HandleState::Pending => Res::Pending } }
}

impl HandleState {
    pub fn is_completed(&self) -> (r: bool)
        ensures r == (self.m() is Done),
    {
        matches!(self, HandleState::Succeeded | HandleState::Failed)
    }
}

// State of a future node, now and once the proposed run completions waiting for their ack get acked.
#[derive(Clone, Copy)]
pub struct ResolutionState {
    pub state: HandleState,
    /// Used to compute the state of the future in case acks would be all received.
    pub state_resolving_acks: HandleState,
}

/// `n` notifications further.
pub open spec fn looks(c: Core, n: nat) -> Core
    decreases n,
{
    if n == 0 { c } else { look(looks(c, (n - 1) as nat)) }
}

/// The handles a future is pending on.
pub open spec fn waits_on(c: Core, f: Fut, h: u32) -> bool { leaf(f, h as nat) && state_of(c, h as nat) is Pending }

/// What `_try_resolve_future` says of the future `f0` at `c`: `g` is what it leaves of it, `h0` and `hs` the pending handles
/// before and after.
pub open spec fn resolved(c: Core, f0: UnresolvedFuture, g: Fut, h0: Seq<u32>, hs: Seq<u32>, r: Result<ResolutionState, HandleState>) -> bool {
    match r {
        Ok(s) => eval(c, fut(f0)) == s.state.m() && would(c, fut(f0)) == s.state_resolving_acks.m() && (s.state is Pending ==> remains(c, fut(f0), g))
            && forall|h: u32| #[trigger] hs.contains(h) <==> h0.contains(h) || waits_on(c, fut(f0), h),
        Err(_) => eval(c, fut(f0)) is Cut,
    }
}

/// `p` is what is left of `w`.
pub open spec fn left_of(d: Core, w: Fut, p: PendingFuture) -> bool {
    &&& forall|h: u32| #[trigger] p.handles@.contains(h) <==> waits_on(d, w, h)
    &&& trims(d, w, fut(p.future)) && p.resolvable_by_run_acks == (would(d, w) is Done)
}

impl AsyncResultsState {
    /// The part of `c` that this is.
    pub open spec fn holds(&self, c: Core) -> bool {
        &&& self.to_process.m() == c.queue && self.ready.m() == c.ready && self.cached_run_completions.m() == c.proposed
        &&& self.handle_mapping.m() == c.handles && self.next_notification_handle == c.next_handle
    }

    // [port, T6, T8]
    pub fn new() -> (r: AsyncResultsState)
        ensures r.holds(fresh()),
    {
        let mut handle_mapping = Table::new();
        // First 15 are reserved for built-in signals!
        handle_mapping.insert(CANCEL_NOTIFICATION_HANDLE, NotificationId::SignalId(1));
        AsyncResultsState {
            to_process: Queue::new(), ready: Table::new(), cached_run_completions: Table::new(), handle_mapping,
            next_notification_handle: 17,
        }
    }

    pub fn enqueue(&mut self, notification: Notification)
        ensures
            self.to_process.m() == old(self).to_process.m().push(notification.m()), self.ready == old(self).ready,
            self.cached_run_completions == old(self).cached_run_completions, self.handle_mapping == old(self).handle_mapping,
            self.next_notification_handle == old(self).next_notification_handle,
    {
        self.to_process.push_back(notification);
    }

    pub fn cache_run_completion(&mut self, completion_id: u32, notification_result: NotificationResult)
        ensures
            self.cached_run_completions.m() == old(self).cached_run_completions.m().insert(completion_id as nat, notification_result.m()),
            self.to_process == old(self).to_process, self.ready == old(self).ready, self.handle_mapping == old(self).handle_mapping,
            self.next_notification_handle == old(self).next_notification_handle,
    {
        self.cached_run_completions.insert(completion_id, notification_result);
    }

    // [port, T4, T8]
    pub fn enqueue_run_completion_ack(&mut self, completion_id: u32, Ghost(c): Ghost<Core>) -> (r: Result<(), Error>)
        requires old(self).holds(c),
        ensures
            r is Ok <==> c.proposed.dom().contains(completion_id as nat),
            r is Ok ==> self.holds(Core {
                queue: c.queue.push(crate::protocol::Restate::types::Note { id: NoteId::Completion(completion_id as nat), value: c.proposed[completion_id as nat] }),
                proposed: c.proposed.remove(completion_id as nat), ..c }),
            r matches Err(e) ==> plain(e, 571) && self.holds(c),
    {
        if let Some(res) = self.cached_run_completions.remove(&completion_id) {
            self.to_process.push_back(Notification { id: NotificationId::CompletionId(completion_id), result: res });
            Ok(())
        } else {
            proof { assert(c.proposed.remove(completion_id as nat) =~= c.proposed); }
            Err(bad_propose_run_completion_ack())
        }
    }

    pub fn insert_ready(&mut self, notification: Notification)
        ensures
            self.ready.m() == pushed(old(self).ready.m(), notification.id.m(), notification.result.m()), self.to_process == old(self).to_process,
            self.cached_run_completions == old(self).cached_run_completions, self.handle_mapping == old(self).handle_mapping,
            self.next_notification_handle == old(self).next_notification_handle,
    {
        self.push_ready(notification.id, notification.result);
    }

    // [port, T6, T8]
    fn push_ready(&mut self, id: NotificationId, result: NotificationResult)
        ensures
            self.ready.m() == pushed(old(self).ready.m(), id.m(), result.m()), self.to_process == old(self).to_process,
            self.cached_run_completions == old(self).cached_run_completions, self.handle_mapping == old(self).handle_mapping,
            self.next_notification_handle == old(self).next_notification_handle,
    {
        // Completion ids are delivered once, so only signals can have more than one delivery queued.
        let queue = matches!(id, NotificationId::SignalId(_) | NotificationId::SignalName(_));
        match self.ready.remove(&id) {
            Some(mut e) => {
                // [fix F5] a completion that repeats an id does not replace the one that was looked at
                if queue { e.push_back(result); }
                self.ready.insert(id, e);
            },
            None => {
                self.ready.insert(id, Queue::from(result));
            },
        }
        proof { assert(self.ready.m() =~= pushed(old(self).ready.m(), id.m(), result.m())); }
    }

    // [port, T6]
    pub fn create_handle_mapping(&mut self, notification_id: NotificationId) -> (assigned_handle: u32)
        requires old(self).next_notification_handle < u32::MAX,
        ensures
            assigned_handle == old(self).next_notification_handle, self.next_notification_handle == assigned_handle + 1,
            self.handle_mapping.m() == old(self).handle_mapping.m().insert(assigned_handle as nat, notification_id.m()),
            self.to_process == old(self).to_process, self.ready == old(self).ready, self.cached_run_completions == old(self).cached_run_completions,
    {
        let assigned_handle = self.next_notification_handle;
        self.next_notification_handle += 1;
        self.handle_mapping.insert(assigned_handle, notification_id);
        assigned_handle
    }

    // [port, T3, T4]
    pub fn try_resolve_future(&mut self, awaited: UnresolvedFuture, Ghost(c): Ghost<Core>) -> (r: (ResolveFutureResult, Ghost<nat>))
        requires old(self).holds(c), full(c.ready),
        ensures ({
            let (f, n) = (fut(awaited), r.1@);
            let d = looks(c, n);
            &&& self.holds(d) && full(d.ready) && later(c, d) && d.handles == c.handles
            &&& forall|j: nat| j < n ==> eval(#[trigger] looks(c, j), f) is Pending && looks(c, j).queue.len() > 0
            &&& match r.0 {
                    ResolveFutureResult::AnyCompleted => !(eval(d, f) is Pending),
                    ResolveFutureResult::WaitExternalInput(p) => eval(d, f) is Pending && d.queue.len() == 0
                        && left_of(d, f, p),
                }
        }),
    {
        let mut unresolved_future = awaited;
        let ghost f = fut(awaited);
        let ghost mut n: nat = 0;
        proof { lemma_later_same(c); lemma_stands_same(c, f); }
        loop
            invariant
                f == fut(awaited), self.holds(looks(c, n)), full(looks(c, n).ready), later(c, looks(c, n)), looks(c, n).handles == c.handles,
                stands(looks(c, n), f, fut(unresolved_future)), n == 0 ==> unresolved_future == awaited,
                n > 0 ==> later(looks(c, (n - 1) as nat), looks(c, n)) && shaved(looks(c, (n - 1) as nat), f, fut(unresolved_future)),
                forall|j: nat| j < n ==> eval(#[trigger] looks(c, j), f) is Pending && looks(c, j).queue.len() > 0,
            decreases looks(c, n).queue.len(),
        {
            let mut pending_handles = Vec::new();
            let ghost d = looks(c, n);
            let ghost g = fut(unresolved_future);
            proof { lemma_later_same(d); }
            let reduce_future_res = self._try_resolve_future(&mut unresolved_future, &mut pending_handles, Ghost(d));
            match reduce_future_res {
                Err(_) => {
                    // Some of the nested combinator made progress, and shortcircuited the rest of the resolution.
                    // We need to give chance to the SDK to consume the new notifications.
                    return (ResolveFutureResult::AnyCompleted, Ghost(n));
                },
                Ok(lanes) => {
                    if lanes.state.is_completed() {
                        // Future is completed!
                        return (ResolveFutureResult::AnyCompleted, Ghost(n));
                    }
                    proof {
                        assert(later(d, d));
                        lemma_stands_trans(d, d, f, g, fut(unresolved_future));
                        if n > 0 { lemma_shaved_trans(looks(c, (n - 1) as nat), d, f, g, fut(unresolved_future)); }
                    }
                    // If we pop some element from the notification queue, we can try to resolve the future again.
                    // Otherwise, the only possible way to make progress now is either reading from input stream, or running a ctx.run if any.
                    if !self.pop_notification_queue() {
                        proof { assert(would(d, g) == would(d, f)); lemma_trims(d, f, fut(unresolved_future)); }
                        return (ResolveFutureResult::WaitExternalInput(PendingFuture {
                            future: unresolved_future,
                            handles: pending_handles,
                            resolvable_by_run_acks: lanes.state_resolving_acks.is_completed(),
                        }), Ghost(n));
                    }
                    proof {
                        lemma_look_later(d);
                        n = n + 1;
                        assert(looks(c, n) == look(d));
                        lemma_later_trans(c, d, look(d));
                        lemma_later_same(look(d));
                        lemma_stands_later(d, look(d), f, fut(unresolved_future));
                    }
                },
            }
        }
    }

    // Err() is used to resolve a future, but also "shortcircuit" the reduction process when "one at the time semantics" are required.
    // [port, T4, T7]
    fn _try_resolve_future(&self, unresolved_future: &mut UnresolvedFuture, pending_handles: &mut Vec<u32>, Ghost(c): Ghost<Core>) -> (r: Result<ResolutionState, HandleState>)
        requires self.holds(c), full(c.ready),
        ensures resolved(c, *old(unresolved_future), fut(*unresolved_future), old(pending_handles)@, pending_handles@, r),
        decreases *old(unresolved_future), 1nat,
    {
        let ghost f0 = *unresolved_future;
        let ghost f = fut(f0);
        let ghost h0 = pending_handles@;
        let r = match unresolved_future {
            UnresolvedFuture::Single(h) => {
                let now = self.resolve_handle_state(*h, Ghost(c));
                if now.is_completed() {
                    // Shortcircuit in this case, as the handle is completed.
                    return Ok(ResolutionState { state: now, state_resolving_acks: now });
                }
                // Still pending: this handle is part of the trimmed tree.
                pending_handles.push(*h);
                proof {
                    lemma_stands_same(c, f);
                    assert forall|g: u32| #[trigger] pending_handles@.contains(g) <==> h0.contains(g) || waits_on(c, f, g) by {
                        assert(pending_handles@[h0.len() as int] == *h);
                        if h0.contains(g) { let k = choose|k: int| 0 <= k < h0.len() && h0[k] == g; assert(pending_handles@[k] == g); }
                    }
                }
                return Ok(ResolutionState { state: now, state_resolving_acks: self.resolve_handle_state_after_run_ack(*h, Ghost(c)) });
            },
            UnresolvedFuture::FirstCompleted(futures) => self.first_completed(futures, pending_handles, Ghost(c), Ghost(f0)),
            UnresolvedFuture::Unknown(futures) => self.first_completed(futures, pending_handles, Ghost(c), Ghost(f0)),
            UnresolvedFuture::AllCompleted(futures) => self.all_completed(futures, pending_handles, Ghost(c), Ghost(f0)),
            UnresolvedFuture::FirstSucceededOrAllFailed(futures) => self.first_succeeded_or_all_failed(futures, pending_handles, Ghost(c), Ghost(f0)),
            UnresolvedFuture::AllSucceededOrFirstFailed(futures) => self.all_succeeded_or_first_failed(futures, pending_handles, Ghost(c), Ghost(f0)),
        };
        proof { lemma_with(f0, *unresolved_future); }
        r
    }

    /// The arm of `_try_resolve_future` for `AllCompleted`.
    // [port, T3, T7]
    fn all_completed(&self, futures: &mut Vec<UnresolvedFuture>, pending_handles: &mut Vec<u32>, Ghost(c): Ghost<Core>, Ghost(f0): Ghost<UnresolvedFuture>) -> (r: Result<ResolutionState, HandleState>)
        requires self.holds(c), full(c.ready), f0 is AllCompleted, kids(f0) == old(futures)@,
        ensures resolved(c, f0, with(fut(f0), futs(futures@)), old(pending_handles)@, pending_handles@, r),
        decreases f0, 0nat,
    {
        hide(eval); hide(would); hide(walk); hide(walked); hide(remains); hide(leaf); hide(state_of); hide(acked); hide(among);
        let ghost f = fut(f0);
        let ghost v0 = futures@;
        let ghost mut p: Seq<int> = Seq::new(v0.len(), |j: int| j);
        let ghost h0 = pending_handles@;
        proof { lemma_kids(f0); lemma_walk_start(c, f0, p); lemma_walked_start(c, f, v0, p, h0); lemma_acked_start(c, v0, p); }
        // Wait for every child to complete
        let mut all_completed_resolving_acks = true;
        let mut i = 0;
        while i < futures.len()
            invariant
                self.holds(c), full(c.ready), walk(c, f, v0, futures@, p, i as int), i <= futures@.len(), f is All, f == fut(f0), v0 == kids(f0), !(f0 is Single),
                walked(c, f, v0, p, i as int, h0, pending_handles@), all_completed_resolving_acks == !among(acked(c, v0, p, i as int), Res::Pending),
            decreases futures@.len() - i,
        {
            let ghost v = futures@;
            let ghost hs = pending_handles@;
            proof { lemma_walk_at(c, f0, v, p, i as int); }
            let res = match self._try_resolve_future(&mut futures[i], pending_handles, Ghost(c)) {
                Ok(res) => res,
                Err(e) => { proof { lemma_walk_cut(c, f, v0, v, p, i as int); } return Err(e); },
            };
            let ghost g = futures@[i as int];
            proof { assert(futures@ =~= v.update(i as int, g)); lemma_acked_next(c, f, v0, v, p, i as int); lemma_acked_drop(c, f, v0, v, p, i as int); }
            if res.state.is_completed() {
                futures.swap_remove(i);
                proof {
                    assert(futures@ =~= dropped(v.update(i as int, g), i as int));
                    lemma_walk_drop(c, f, v0, v, p, i as int, g);
                    lemma_walked_drop(c, f, v0, v, p, i as int, h0, hs, pending_handles@);
                    p = dropped(p, i as int);
                }
            } else {
                if !res.state_resolving_acks.is_completed() {
                    all_completed_resolving_acks = false;
                }
                proof { lemma_walk_next(c, f, v0, v, p, i as int, g); lemma_walked_next(c, f, v0, v, p, i as int, h0, hs, pending_handles@); }
                i += 1;
            }
        }
        proof { lemma_walk_end(c, f, v0, futures@, p); lemma_acked_end(c, f, v0, futures@, p); lemma_walked_end(c, f, v0, futures@, p, h0, pending_handles@); }
        if futures.len() == 0 {
            Ok(ResolutionState { state: HandleState::Succeeded, state_resolving_acks: HandleState::Succeeded })
        } else if all_completed_resolving_acks {
            Ok(ResolutionState { state: HandleState::Pending, state_resolving_acks: HandleState::Succeeded })
        } else {
            Ok(ResolutionState { state: HandleState::Pending, state_resolving_acks: HandleState::Pending })
        }
    }

    /// The arm of `_try_resolve_future` for `FirstSucceededOrAllFailed`.
    // [port, T3, T7]
    fn first_succeeded_or_all_failed(&self, futures: &mut Vec<UnresolvedFuture>, pending_handles: &mut Vec<u32>, Ghost(c): Ghost<Core>, Ghost(f0): Ghost<UnresolvedFuture>) -> (r: Result<ResolutionState, HandleState>)
        requires self.holds(c), full(c.ready), f0 is FirstSucceededOrAllFailed, kids(f0) == old(futures)@,
        ensures resolved(c, f0, with(fut(f0), futs(futures@)), old(pending_handles)@, pending_handles@, r),
        decreases f0, 0nat,
    {
        hide(eval); hide(would); hide(walk); hide(walked); hide(remains); hide(leaf); hide(state_of); hide(acked); hide(among);
        let ghost f = fut(f0);
        let ghost v0 = futures@;
        let ghost mut p: Seq<int> = Seq::new(v0.len(), |j: int| j);
        let ghost h0 = pending_handles@;
        proof { lemma_kids(f0); lemma_walk_start(c, f0, p); lemma_walked_start(c, f, v0, p, h0); lemma_acked_start(c, v0, p); }
        // First success wins; fail only if all fail
        let mut any_succeeded_resolving_acks = false;
        let mut all_failed_resolving_acks = true;
        let mut i = 0;
        while i < futures.len()
            invariant
                self.holds(c), full(c.ready), walk(c, f, v0, futures@, p, i as int), i <= futures@.len(), f is Any, f == fut(f0), v0 == kids(f0), !(f0 is Single),
                walked(c, f, v0, p, i as int, h0, pending_handles@), any_succeeded_resolving_acks == among(acked(c, v0, p, i as int), Res::Done(true)),
                all_failed_resolving_acks == !among(acked(c, v0, p, i as int), Res::Pending),
            decreases futures@.len() - i,
        {
            let ghost v = futures@;
            let ghost hs = pending_handles@;
            proof { lemma_walk_at(c, f0, v, p, i as int); }
            let res = match self._try_resolve_future(&mut futures[i], pending_handles, Ghost(c)) {
                Ok(res) => res,
                Err(e) => { proof { lemma_walk_cut(c, f, v0, v, p, i as int); } return Err(e); },
            };
            let ghost g = futures@[i as int];
            proof { assert(futures@ =~= v.update(i as int, g)); lemma_acked_next(c, f, v0, v, p, i as int); lemma_acked_drop(c, f, v0, v, p, i as int); }
            match res.state {
                HandleState::Succeeded => {
                    proof { lemma_walk_cut(c, f, v0, v, p, i as int); }
                    futures.clear();
                    return Err(HandleState::Succeeded);
                },
                HandleState::Failed => {
                    futures.swap_remove(i);
                    proof {
                        assert(futures@ =~= dropped(v.update(i as int, g), i as int));
                        lemma_walk_drop(c, f, v0, v, p, i as int, g);
                        lemma_walked_drop(c, f, v0, v, p, i as int, h0, hs, pending_handles@);
                        p = dropped(p, i as int);
                    }
                },
                HandleState::Pending => {
                    match res.state_resolving_acks {
                        HandleState::Succeeded => { any_succeeded_resolving_acks = true; },
                        HandleState::Pending => { all_failed_resolving_acks = false; },
                        HandleState::Failed => {},
                    }
                    proof { lemma_walk_next(c, f, v0, v, p, i as int, g); lemma_walked_next(c, f, v0, v, p, i as int, h0, hs, pending_handles@); }
                    i += 1;
                },
            }
        }
        proof { lemma_walk_end(c, f, v0, futures@, p); lemma_acked_end(c, f, v0, futures@, p); lemma_walked_end(c, f, v0, futures@, p, h0, pending_handles@); }
        if futures.len() == 0 {
            Ok(ResolutionState { state: HandleState::Failed, state_resolving_acks: HandleState::Failed })
        } else if any_succeeded_resolving_acks {
            Ok(ResolutionState { state: HandleState::Pending, state_resolving_acks: HandleState::Succeeded })
        } else if all_failed_resolving_acks {
            Ok(ResolutionState { state: HandleState::Pending, state_resolving_acks: HandleState::Failed })
        } else {
            Ok(ResolutionState { state: HandleState::Pending, state_resolving_acks: HandleState::Pending })
        }
    }

    /// The arm of `_try_resolve_future` for `AllSucceededOrFirstFailed`.
    // [port, T3, T7]
    fn all_succeeded_or_first_failed(&self, futures: &mut Vec<UnresolvedFuture>, pending_handles: &mut Vec<u32>, Ghost(c): Ghost<Core>, Ghost(f0): Ghost<UnresolvedFuture>) -> (r: Result<ResolutionState, HandleState>)
        requires self.holds(c), full(c.ready), f0 is AllSucceededOrFirstFailed, kids(f0) == old(futures)@,
        ensures resolved(c, f0, with(fut(f0), futs(futures@)), old(pending_handles)@, pending_handles@, r),
        decreases f0, 0nat,
    {
        hide(eval); hide(would); hide(walk); hide(walked); hide(remains); hide(leaf); hide(state_of); hide(acked); hide(among);
        let ghost f = fut(f0);
        let ghost v0 = futures@;
        let ghost mut p: Seq<int> = Seq::new(v0.len(), |j: int| j);
        let ghost h0 = pending_handles@;
        proof { lemma_kids(f0); lemma_walk_start(c, f0, p); lemma_walked_start(c, f, v0, p, h0); lemma_acked_start(c, v0, p); }
        // All must succeed; first failure short-circuits
        let mut any_failed_resolving_acks = false;
        let mut all_succeeded_resolving_acks = true;
        let mut i = 0;
        while i < futures.len()
            invariant
                self.holds(c), full(c.ready), walk(c, f, v0, futures@, p, i as int), i <= futures@.len(), f is Every, f == fut(f0), v0 == kids(f0), !(f0 is Single),
                walked(c, f, v0, p, i as int, h0, pending_handles@), any_failed_resolving_acks == among(acked(c, v0, p, i as int), Res::Done(false)),
                all_succeeded_resolving_acks == !among(acked(c, v0, p, i as int), Res::Pending),
            decreases futures@.len() - i,
        {
            let ghost v = futures@;
            let ghost hs = pending_handles@;
            proof { lemma_walk_at(c, f0, v, p, i as int); }
            let res = match self._try_resolve_future(&mut futures[i], pending_handles, Ghost(c)) {
                Ok(res) => res,
                Err(e) => { proof { lemma_walk_cut(c, f, v0, v, p, i as int); } return Err(e); },
            };
            let ghost g = futures@[i as int];
            proof { assert(futures@ =~= v.update(i as int, g)); lemma_acked_next(c, f, v0, v, p, i as int); lemma_acked_drop(c, f, v0, v, p, i as int); }
            match res.state {
                HandleState::Failed => {
                    proof { lemma_walk_cut(c, f, v0, v, p, i as int); }
                    futures.clear();
                    return Err(HandleState::Failed);
                },
                HandleState::Succeeded => {
                    futures.swap_remove(i);
                    proof {
                        assert(futures@ =~= dropped(v.update(i as int, g), i as int));
                        lemma_walk_drop(c, f, v0, v, p, i as int, g);
                        lemma_walked_drop(c, f, v0, v, p, i as int, h0, hs, pending_handles@);
                        p = dropped(p, i as int);
                    }
                },
                HandleState::Pending => {
                    match res.state_resolving_acks {
                        HandleState::Failed => { any_failed_resolving_acks = true; },
                        HandleState::Pending => { all_succeeded_resolving_acks = false; },
                        HandleState::Succeeded => {},
                    }
                    proof { lemma_walk_next(c, f, v0, v, p, i as int, g); lemma_walked_next(c, f, v0, v, p, i as int, h0, hs, pending_handles@); }
                    i += 1;
                },
            }
        }
        proof { lemma_walk_end(c, f, v0, futures@, p); lemma_acked_end(c, f, v0, futures@, p); lemma_walked_end(c, f, v0, futures@, p, h0, pending_handles@); }
        if futures.len() == 0 {
            Ok(ResolutionState { state: HandleState::Succeeded, state_resolving_acks: HandleState::Succeeded })
        } else if any_failed_resolving_acks {
            Ok(ResolutionState { state: HandleState::Pending, state_resolving_acks: HandleState::Failed })
        } else if all_succeeded_resolving_acks {
            Ok(ResolutionState { state: HandleState::Pending, state_resolving_acks: HandleState::Succeeded })
        } else {
            Ok(ResolutionState { state: HandleState::Pending, state_resolving_acks: HandleState::Pending })
        }
    }

    /// The arm of `_try_resolve_future` for `FirstCompleted` and `Unknown`.
    // [port, T3, T7]
    fn first_completed(&self, futures: &mut Vec<UnresolvedFuture>, pending_handles: &mut Vec<u32>, Ghost(c): Ghost<Core>, Ghost(f0): Ghost<UnresolvedFuture>) -> (r: Result<ResolutionState, HandleState>)
        requires self.holds(c), full(c.ready), f0 is FirstCompleted || f0 is Unknown, kids(f0) == old(futures)@,
        ensures
            resolved(c, f0, with(fut(f0), futs(futures@)), old(pending_handles)@, pending_handles@, r),
        decreases f0, 0nat,
    {
        hide(eval); hide(would); hide(walk); hide(walked); hide(remains); hide(leaf); hide(state_of); hide(acked); hide(among);
        let ghost f = fut(f0);
        let ghost v0 = futures@;
        let ghost p: Seq<int> = Seq::new(v0.len(), |j: int| j);
        let ghost h0 = pending_handles@;
        proof { lemma_kids(f0); lemma_walk_start(c, f0, p); lemma_walked_start(c, f, v0, p, h0); lemma_acked_start(c, v0, p); }
        let mut any_completed = false;
        let mut any_completed_resolving_acks = false;
        let mut i = 0;
        while i < futures.len()
            invariant_except_break
                walk(c, f, v0, futures@, p, i as int), walked(c, f, v0, p, i as int, h0, pending_handles@), any_completed_resolving_acks == (among(acked(c, v0, p, i as int), Res::Done(true)) || among(acked(c, v0, p, i as int), Res::Done(false))), !any_completed, i <= futures@.len(),
            invariant
                self.holds(c), full(c.ready), f is First || f is Unknown, f == fut(f0), v0 == kids(f0), !(f0 is Single), futures@.len() == v0.len(),
            ensures
                any_completed ==> eval(c, f) is Cut,
                !any_completed ==> walk(c, f, v0, futures@, p, futures@.len() as int) && walked(c, f, v0, p, futures@.len() as int, h0, pending_handles@)
                    && any_completed_resolving_acks == (among(acked(c, v0, p, futures@.len() as int), Res::Done(true)) || among(acked(c, v0, p, futures@.len() as int), Res::Done(false))),
            decreases futures@.len() - i,
        {
            let ghost v = futures@;
            let ghost hs = pending_handles@;
            proof { lemma_walk_at(c, f0, v, p, i as int); }
            let res = match self._try_resolve_future(&mut futures[i], pending_handles, Ghost(c)) {
                Ok(res) => res,
                Err(e) => { proof { lemma_walk_cut(c, f, v0, v, p, i as int); } return Err(e); },
            };
            let ghost g = futures@[i as int];
            proof { assert(futures@ =~= v.update(i as int, g)); lemma_acked_next(c, f, v0, v, p, i as int); lemma_acked_drop(c, f, v0, v, p, i as int); }
            if res.state.is_completed() {
                any_completed = true;
                proof { lemma_walk_cut(c, f, v0, v, p, i as int); }
                break;
            }
            if res.state_resolving_acks.is_completed() {
                any_completed_resolving_acks = true;
            }
            proof { lemma_walk_next(c, f, v0, v, p, i as int, g); lemma_walked_next(c, f, v0, v, p, i as int, h0, hs, pending_handles@); }
            i += 1;
        }

        // Resolve on any child completion (success or failure)
        if any_completed {
            futures.clear();
            // First completed short-circuits!
            Err(HandleState::Succeeded)
        } else {
            proof { lemma_walk_end(c, f, v0, futures@, p); lemma_acked_end(c, f, v0, futures@, p); lemma_walked_end(c, f, v0, futures@, p, h0, pending_handles@); }
            if any_completed_resolving_acks {
                // Not short-circuiting -> even if this is an ack, and it succeeds, other siblings are not, so we need to move on.
                Ok(ResolutionState { state: HandleState::Pending, state_resolving_acks: HandleState::Succeeded })
            } else {
                Ok(ResolutionState { state: HandleState::Pending, state_resolving_acks: HandleState::Pending })
            }
        }
    }

    // Returns false if there's no more to_process
    // [port, T4]
    fn pop_notification_queue(&mut self) -> (r: bool)
        ensures
            r == (old(self).to_process.m().len() > 0),
            !r ==> *self == *old(self),
            r ==> forall|c: Core| #[trigger] old(self).holds(c) ==> self.holds(look(c)),
    {
        if self.to_process.is_empty() { return false; }
        if let Some(notif) = self.to_process.pop_front() {
            self.push_ready(notif.id, notif.result);
            true
        } else {
            false
        }
    }

    // [port, T4]
    pub fn is_handle_completed(&self, handle: u32, Ghost(c): Ghost<Core>) -> (r: bool)
        requires self.holds(c),
        ensures r == !(state_of(c, handle as nat) is Pending),
    {
        match self.handle_mapping.get(&handle) { Some(id) => self.ready.contains_key(id), None => false }
    }

    // [port, T3, T4]
    fn resolve_handle_state(&self, handle: u32, Ghost(c): Ghost<Core>) -> (r: HandleState)
        requires self.holds(c), full(c.ready),
        ensures r.m() == state_of(c, handle as nat),
    {
        let id = match self.handle_mapping.get(&handle) { Some(id) => id, None => return HandleState::Pending };
        let deliveries = match self.ready.get(id) { Some(d) => d, None => return HandleState::Pending };
        match deliveries.front() {
            Some(notif) => if notif.is_failure() { HandleState::Failed } else { HandleState::Succeeded },
            None => HandleState::Pending,
        }
    }

    // State of the handle once the proposed run completions waiting for their ack get acked.
    // [port, T4]
    fn resolve_handle_state_after_run_ack(&self, handle: u32, Ghost(c): Ghost<Core>) -> (r: HandleState)
        requires self.holds(c), state_of(c, handle as nat) is Pending,
        ensures r.m() == state_acked(c, handle as nat),
    {
        let completion_id = match self.handle_mapping.get(&handle) {
            Some(NotificationId::CompletionId(completion_id)) => completion_id,
            _ => return HandleState::Pending,
        };
        match self.cached_run_completions.get(completion_id) {
            Some(res) => if res.is_failure() { HandleState::Failed } else { HandleState::Succeeded },
            None => HandleState::Pending,
        }
    }

    // [port, T3]
    pub fn non_deterministic_find_id(&self, id: &NotificationId, Ghost(c): Ghost<Core>) -> (r: bool)
        requires self.holds(c),
        ensures r == has_note(c, id.m()),
    {
        if self.ready.contains_key(id) {
            return true;
        }
        let mut i = 0;
        while i < self.to_process.len()
            invariant self.holds(c), i <= c.queue.len(), !c.ready.dom().contains(id.m()), forall|j: int| 0 <= j < i ==> (#[trigger] c.queue[j]).id != id.m(),
            decreases c.queue.len() - i,
        {
            let notif = self.to_process.at(i);
            if notif.id.same(id) {
                proof { assert(c.queue[i as int].id == id.m()); }
                return true;
            }
            i += 1;
        }
        false
    }

    /// Convert an [`UnresolvedFuture`] tree to the wire-format [`Future`] message.
    // [port, T3]
    pub fn resolve_unresolved_future(&self, unresolved_future: UnresolvedFuture) -> (r: Future)
        ensures tree(r) == wire(self.handle_mapping.m(), fut(unresolved_future)),
        decreases unresolved_future,
    {
        let ghost u = unresolved_future;
        let ghost hs = self.handle_mapping.m();
        let mut future = Future {
            combinator_type: 0, waiting_completions: List(Vec::new()), waiting_signals: List(Vec::new()), waiting_named_signals: List(Vec::new()),
            nested_futures: Vec::new(),
        };
        proof { lemma_blank(future); }

        let mut children = match unresolved_future {
            UnresolvedFuture::Single(handle) => {
                future.combinator_type = 1;
                proof { lemma_blank(future); }
                self.push_handle(&mut future, handle);
                return future;
            },
            UnresolvedFuture::Unknown(c) => c,
            UnresolvedFuture::FirstCompleted(c) => {
                future.combinator_type = 1;
                c
            },
            UnresolvedFuture::AllCompleted(c) => {
                future.combinator_type = 2;
                c
            },
            UnresolvedFuture::FirstSucceededOrAllFailed(c) => {
                future.combinator_type = 3;
                c
            },
            UnresolvedFuture::AllSucceededOrFirstFailed(c) => {
                future.combinator_type = 4;
                c
            },
        };

        let mut i = 0;
        let ghost all = children@;
        let ghost kind = future.combinator_type as nat;
        let ghost fs = futs(all);
        proof {
            lemma_kids(u);
            assert(kids(u) == all);
            lemma_blank(future);
            assert(fs.take(0) =~= seq![]);
            assert(fs.take(fs.len() as int) =~= fs);
            assert(wire(hs, fut(u)) == wires(hs, kind, crate::protocol::Restate::core::children(fut(u))));
        }
        while i < children.len()
            invariant
                hs == self.handle_mapping.m(), fs == futs(all), i <= all.len(), tree(future) == wires(hs, kind, fs.take(i as int)),
                children@.len() == all.len(), forall|j: int| i <= j < all.len() ==> children@[j] == all[j],
                forall|j: int| 0 <= j < all.len() ==> decreases_to!(unresolved_future => #[trigger] all[j]),
            decreases all.len() - i,
        {
            proof { assert(children@[i as int] == all[i as int]); assert(fs.take(i + 1).drop_last() =~= fs.take(i as int)); assert(fs.take(i + 1).last() == fut(all[i as int])); }
            let child = replace(&mut children[i], UnresolvedFuture::Single(0));
            let ghost t0 = tree(future);
            i += 1;
            match child {
                UnresolvedFuture::Single(handle) => self.push_handle(&mut future, handle),
                other => {
                    let nested = self.resolve_unresolved_future(other);
                    future.nested_futures.push(nested);
                    proof { assert(tree(future).nested =~= t0.nested.push(tree(nested))); lemma_kids(other); }
                },
            }
        }
        future
    }

    /// Add a handle's notification ID to the appropriate `waiting_*` field.
    // [port, T4]
    fn push_handle(&self, future: &mut Future, handle: u32)
        ensures tree(*future) == noted(tree(*old(future)), self.handle_mapping.m(), handle as nat),
    {
        let ghost t = tree(*future);
        match self.handle_mapping.get(&handle) {
            Some(NotificationId::CompletionId(id)) => future.waiting_completions.0.push(*id),
            Some(NotificationId::SignalId(id)) => future.waiting_signals.0.push(*id),
            Some(NotificationId::SignalName(name)) => {
                future.waiting_named_signals.0.push(name.dup())
            },
            None => {},
        }
        proof {
            let u = tree(*future);
            let n = noted(t, self.handle_mapping.m(), handle as nat);
            assert(u.nested =~= n.nested);
            assert(u.completions =~= n.completions);
            assert(u.signals =~= n.signals);
            assert(u.names =~= n.names);
        }
    }

    // [port, T4]
    pub fn take_handle(&mut self, handle: u32, Ghost(c): Ghost<Core>) -> (r: Option<NotificationResult>)
        requires old(self).holds(c), full(c.ready),
        ensures
            r is Some <==> !(state_of(c, handle as nat) is Pending),
            r matches Some(v) ==> v.m() == c.ready[c.handles[handle as nat]][0] && self.holds(take(c, handle as nat)) && full(take(c, handle as nat).ready),
            r is None ==> self.holds(c),
    {
        let ghost h = handle as nat;
        let id = match self.handle_mapping.get(&handle) { Some(id) => id.dup(), None => return None };
        let mut deliveries = match self.ready.remove(&id) { Some(d) => d, None => {
            proof { assert(c.ready.remove(id.m()) =~= c.ready); }
            return None;
        } };
        let res = deliveries.pop_front();
        if !deliveries.is_empty() {
            self.ready.insert(id, deliveries);
        }
        proof { assert(self.ready.m() =~= take(c, h).ready); }
        if handle != CANCEL_NOTIFICATION_HANDLE {
            self.handle_mapping.remove(&handle);
            // Don't remove the CANCEL handle mapping
        }
        res
    }

    // [port, T4]
    pub fn copy_handle(&self, handle: u32, Ghost(c): Ghost<Core>) -> (r: Option<NotificationResult>)
        requires self.holds(c), full(c.ready),
        ensures
            r is Some <==> !(state_of(c, handle as nat) is Pending),
            r matches Some(v) ==> v.m() == c.ready[c.handles[handle as nat]][0],
    {
        match self.handle_mapping.get(&handle) {
            Some(id) => match self.ready.get(id) {
                Some(d) => match d.front() { Some(v) => Some(v.dup()), None => None },
                None => None,
            },
            None => None,
        }
    }
}

proof fn lemma_blank(f: Future)
    ensures f.waiting_completions.0@.len() == 0 && f.waiting_signals.0@.len() == 0 && f.waiting_named_signals.0@.len() == 0 && f.nested_futures@.len() == 0
        ==> tree(f) == blank(f.combinator_type as nat),
{
    let (t, b) = (tree(f), blank(f.combinator_type as nat));
    if f.waiting_completions.0@.len() == 0 && f.waiting_signals.0@.len() == 0 && f.waiting_named_signals.0@.len() == 0 && f.nested_futures@.len() == 0 {
        assert(t.completions =~= b.completions && t.signals =~= b.signals && t.names =~= b.names && t.nested =~= b.nested);
    }
}

proof fn lemma_acked_start(c: Core, v0: Seq<UnresolvedFuture>, p: Seq<int>)
    ensures forall|x: Res| !#[trigger] among(acked(c, v0, p, 0), x),
{}

proof fn lemma_trims(c: Core, f: Fut, g: Fut)
    requires remains(c, f, g),
    ensures trims(c, f, g),
{
    assert forall|h: nat| #[trigger] leaf(g, h) <==> leaf(f, h) && state_of(c, h) is Pending by {
        if state_of(c, h) is Pending { assert(leaf(g, h) <==> leaf(f, h)); }
    }
}

// ---- the handles collected on the way ----

/// `hs` holds `h0`, the pending leaves of the children looked at, and no handle that is no pending leaf of `f`.
pub open spec fn walked(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, p: Seq<int>, i: int, h0: Seq<u32>, hs: Seq<u32>) -> bool {
    &&& forall|h: u32| #[trigger] h0.contains(h) ==> hs.contains(h)
    &&& forall|h: u32| #[trigger] hs.contains(h) ==> h0.contains(h) || waits_on(c, f, h)
    &&& forall|j: int, h: u32| #![trigger waits_on(c, fut(v0[p[j]]), h)] 0 <= j < i && waits_on(c, fut(v0[p[j]]), h) ==> hs.contains(h)
}

proof fn lemma_walked_start(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, p: Seq<int>, h0: Seq<u32>)
    ensures walked(c, f, v0, p, 0, h0, h0),
{}

proof fn lemma_waits_up(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, a: int, h: u32)
    requires !(f is One), children(f) == futs(v0), 0 <= a < v0.len(), waits_on(c, fut(v0[a]), h),
    ensures waits_on(c, f, h),
{
    lemma_leaf(f, h as nat);
    assert(leaf(children(f)[a], h as nat));
}

proof fn lemma_walked_next(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>, i: int, h0: Seq<u32>, hs: Seq<u32>, ht: Seq<u32>)
    requires
        walk(c, f, v0, v, p, i), i < v.len(), walked(c, f, v0, p, i, h0, hs),
        forall|h: u32| #[trigger] ht.contains(h) <==> hs.contains(h) || waits_on(c, fut(v[i]), h),
    ensures walked(c, f, v0, p, i + 1, h0, ht),
{
    assert(v[i] == v0[p[i]]);
    assert forall|h: u32| #[trigger] ht.contains(h) implies h0.contains(h) || waits_on(c, f, h) by {
        if waits_on(c, fut(v[i]), h) { lemma_waits_up(c, f, v0, p[i], h); }
    }
    assert forall|j: int, h: u32| #![trigger waits_on(c, fut(v0[p[j]]), h)] 0 <= j < i + 1 && waits_on(c, fut(v0[p[j]]), h) implies ht.contains(h) by {
        if j < i { assert(hs.contains(h)); }
    }
}

proof fn lemma_walked_drop(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>, i: int, h0: Seq<u32>, hs: Seq<u32>, ht: Seq<u32>)
    requires
        walk(c, f, v0, v, p, i), i < v.len(), walked(c, f, v0, p, i, h0, hs), eval(c, fut(v[i])) is Done,
        forall|h: u32| #[trigger] ht.contains(h) <==> hs.contains(h) || waits_on(c, fut(v[i]), h),
    ensures walked(c, f, v0, dropped(p, i), i, h0, ht),
{
    let q = dropped(p, i);
    assert forall|h: u32| #[trigger] ht.contains(h) implies hs.contains(h) by {
        if waits_on(c, fut(v[i]), h) { lemma_done_leaves(c, fut(v[i]), h as nat); }
    }
    assert forall|j: int, h: u32| #![trigger waits_on(c, fut(v0[q[j]]), h)] 0 <= j < i && waits_on(c, fut(v0[q[j]]), h) implies ht.contains(h) by {
        assert(q[j] == p[j]);
        assert(waits_on(c, fut(v0[p[j]]), h));
        assert(hs.contains(h));
    }
}

proof fn lemma_walked_end(c: Core, f: Fut, v0: Seq<UnresolvedFuture>, v: Seq<UnresolvedFuture>, p: Seq<int>, h0: Seq<u32>, hs: Seq<u32>)
    requires walk(c, f, v0, v, p, v.len() as int), walked(c, f, v0, p, v.len() as int, h0, hs),
    ensures forall|h: u32| #[trigger] hs.contains(h) <==> h0.contains(h) || waits_on(c, f, h),
{
    assert forall|h: u32| waits_on(c, f, h) implies #[trigger] hs.contains(h) by {
        lemma_leaf(f, h as nat);
        let a = choose|a: int| 0 <= a < children(f).len() && leaf(#[trigger] children(f)[a], h as nat);
        assert(children(f)[a] == fut(v0[a]));
        if spent(f, eval(c, fut(v0[a]))) { lemma_done_leaves(c, fut(v0[a]), h as nat); }
        assert(p.contains(a));
        let j = choose|j: int| 0 <= j < p.len() && p[j] == a;
        assert(waits_on(c, fut(v0[p[j]]), h));
    }
}

/// What stood for `f` stands for it later.
proof fn lemma_stands_later(c: Core, d: Core, f: Fut, g: Fut)
    requires later(c, d), stands(c, f, g),
    ensures stands(d, f, g),
{
    lemma_stands_same(d, g);
    lemma_stands_trans(c, d, f, g, g);
}

} // verus!
