use vstd::prelude::*;
use super::base::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

#[derive(Clone, Copy)]
pub enum RunStateInner {
    ToExecute,
    Executing,
}

impl Model for RunStateInner {
    type M = bool;
    open spec fn m(&self) -> bool { *self is Executing }
}

/// [port, T8] Without the index and name of the command, which only errors show.
pub struct RunState(pub Table<u32, RunStateInner>);

// [port, T3]
fn contains(any_handle: &Vec<u32>, h: u32) -> (r: bool)
    ensures r == any_handle@.contains(h),
{
    let mut i = 0;
    while i < any_handle.len()
        invariant i <= any_handle@.len(), forall|j: int| 0 <= j < i ==> any_handle@[j] != h,
        decreases any_handle@.len() - i,
    {
        if any_handle[i] == h { return true; }
        i += 1;
    }
    false
}

impl RunState {
    // [port, T8]
    pub fn insert_run_to_execute(&mut self, handle: u32)
        ensures self.0.m() == old(self).0.m().insert(handle as nat, false),
    {
        self.0.insert(handle, RunStateInner::ToExecute);
    }

    // [port, T3]
    pub fn try_execute_run(&mut self, any_handle: &Vec<u32>) -> (r: Option<u32>)
        ensures
            r matches Some(h) ==> any_handle@.contains(h) && old(self).0.m().dom().contains(h as nat) && !old(self).0.m()[h as nat]
                && self.0.m() == old(self).0.m().insert(h as nat, true),
            r is None ==> self.0.m() == old(self).0.m()
                && forall|h: u32| #[trigger] any_handle@.contains(h) && self.0.m().dom().contains(h as nat) ==> self.0.m()[h as nat],
    {
        let ghost m = self.0.m();
        let n = self.0.count();
        let mut i = 0;
        while i < n
            invariant
                n == self.0.size(), i <= n, m == self.0.m(), *self == *old(self),
                forall|k: nat| #[trigger] m.dom().contains(k) ==> 0 <= self.0.place(k) < n,
                forall|k: u32| #[trigger] any_handle@.contains(k) && m.dom().contains(k as nat) && self.0.place(k as nat) < i ==> m[k as nat],
            decreases n - i,
        {
            let (handle, run) = self.0.entry(i);
            let handle = *handle;
            if matches!(run, RunStateInner::ToExecute) && contains(any_handle, handle) {
                self.0.insert(handle, RunStateInner::Executing);
                return Some(handle);
            }
            i += 1;
        }
        None
    }

    // [port, T3]
    pub fn any_executing_in_this_set(&self, any_handle: &Vec<u32>) -> (r: bool)
        ensures r == exists|h: u32| #[trigger] any_handle@.contains(h) && self.0.m().dom().contains(h as nat) && self.0.m()[h as nat],
    {
        let mut i = 0;
        while i < any_handle.len()
            invariant i <= any_handle@.len(), forall|j: int| 0 <= j < i ==> !(self.0.m().dom().contains((#[trigger] any_handle@[j]) as nat) && self.0.m()[any_handle@[j] as nat]),
            decreases any_handle@.len() - i,
        {
            if let Some(r) = self.0.get(&any_handle[i]) {
                if matches!(r, RunStateInner::Executing) {
                    proof { assert(any_handle@.contains(any_handle@[i as int])); }
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    // [port, T3]
    pub fn any_executing(&self) -> (r: bool)
        ensures r == exists|h: nat| #[trigger] self.0.m().dom().contains(h) && self.0.m()[h],
    {
        let ghost m = self.0.m();
        let n = self.0.count();
        let mut i = 0;
        while i < n
            invariant
                n == self.0.size(), i <= n, m == self.0.m(),
                forall|k: nat| #[trigger] m.dom().contains(k) ==> 0 <= self.0.place(k) < n,
                forall|k: nat| #[trigger] m.dom().contains(k) && self.0.place(k) < i ==> !m[k],
            decreases n - i,
        {
            let (handle, run) = self.0.entry(i);
            if matches!(run, RunStateInner::Executing) {
                proof { assert(m.dom().contains(handle.m()) && m[handle.m()]); }
                return true;
            }
            i += 1;
        }
        false
    }

    // [port, T10]
    pub fn is_executing(&self, handle: u32) -> (r: bool)
        ensures r == (self.0.m().dom().contains(handle as nat) && self.0.m()[handle as nat]),
    {
        match self.0.get(&handle) { Some(r) => matches!(r, RunStateInner::Executing), None => false }
    }

    // [port, T8]
    pub fn notify_execution_completed(&mut self, executed: u32)
        ensures self.0.m() == old(self).0.m().remove(executed as nat),
    {
        self.0.remove(&executed);
    }
}

} // verus!
