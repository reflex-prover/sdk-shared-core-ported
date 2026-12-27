//! [port, T6] What the core uses of `bytes`, `String`, `Vec`, `VecDeque` and `HashMap`, each with the value it stands for.
use vstd::prelude::*;
use std::collections::VecDeque;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// `mem::replace`.
pub fn replace<T>(dest: &mut T, src: T) -> (r: T)
    ensures r == *old(dest), *dest == src,
{
    let mut s = src;
    core::mem::swap(dest, &mut s);
    s
}

/// The value of the specification that `self` stands for.
pub trait Model {
    type M;
    spec fn m(&self) -> Self::M;
}

/// A type whose equality is equality of the values.
pub trait Key: Model + Sized {
    fn same(&self, other: &Self) -> (r: bool)
        ensures r == (self.m() == other.m()),
    ;
}

/// `Clone`, with its meaning.
pub trait Dup: Model + Sized {
    fn dup(&self) -> (r: Self)
        ensures r.m() == self.m(),
    ;
}

impl Model for u32 {
    type M = nat;
    open spec fn m(&self) -> nat { *self as nat }
}
impl Key for u32 {
    fn same(&self, other: &u32) -> (r: bool) { *self == *other }
}
impl Dup for u32 {
    fn dup(&self) -> (r: u32) { *self }
}

impl Model for bool {
    type M = bool;
    open spec fn m(&self) -> bool { *self }
}

impl<T: Model> Model for Option<T> {
    type M = Option<T::M>;
    open spec fn m(&self) -> Option<T::M> { match *self { Some(x) => Some(x.m()), None => None } }
}
impl<T: Dup> Dup for Option<T> {
    fn dup(&self) -> (r: Option<T>) { match self { Some(x) => Some(x.dup()), None => None } }
}
impl<T: Key> Key for Option<T> {
    fn same(&self, other: &Option<T>) -> (r: bool) {
        match (self, other) { (Some(a), Some(b)) => a.same(b), (None, None) => true, _ => false }
    }
}

impl<A: Model, B: Model> Model for (A, B) {
    type M = (A::M, B::M);
    open spec fn m(&self) -> (A::M, B::M) { (self.0.m(), self.1.m()) }
}
impl<A: Dup, B: Dup> Dup for (A, B) {
    fn dup(&self) -> (r: (A, B)) { (self.0.dup(), self.1.dup()) }
}
impl<A: Key, B: Key> Key for (A, B) {
    fn same(&self, other: &(A, B)) -> (r: bool) { self.0.same(&other.0) && self.1.same(&other.1) }
}

/// `Bytes`, or the octets of a `String`.
pub struct Octets(pub Vec<u8>);

impl Model for Octets {
    type M = Seq<u8>;
    open spec fn m(&self) -> Seq<u8> { self.0@ }
}

impl Octets {
    pub fn empty() -> (r: Octets)
        ensures r.m() == Seq::<u8>::empty(),
    {
        Octets(Vec::new())
    }

    pub fn is_empty(&self) -> (r: bool)
        ensures r == (self.m().len() == 0),
    {
        self.0.len() == 0
    }
}

impl Key for Octets {
    fn same(&self, other: &Octets) -> (r: bool) {
        if self.0.len() != other.0.len() { return false; }
        let mut i = 0;
        while i < self.0.len()
            invariant self.0@.len() == other.0@.len(), i <= self.0@.len(), forall|k: int| 0 <= k < i ==> self.0@[k] == other.0@[k],
            decreases self.0@.len() - i,
        {
            if self.0[i] != other.0[i] { return false; }
            i += 1;
        }
        proof { assert(self.0@ =~= other.0@); }
        true
    }
}

impl Dup for Octets {
    fn dup(&self) -> (r: Octets) {
        let mut v = Vec::new();
        let mut i = 0;
        while i < self.0.len()
            invariant v@ == self.0@.take(i as int), i <= self.0@.len(),
            decreases self.0@.len() - i,
        {
            v.push(self.0[i]);
            i += 1;
            proof { assert(self.0@.take(i as int) =~= self.0@.take(i - 1).push(self.0@[i - 1])); }
        }
        proof { assert(self.0@.take(i as int) =~= self.0@); }
        Octets(v)
    }
}

/// A `Vec`.
pub struct List<T>(pub Vec<T>);

pub open spec fn models<T: Model>(s: Seq<T>) -> Seq<T::M> { Seq::new(s.len(), |i: int| s[i].m()) }

impl<T: Model> Model for List<T> {
    type M = Seq<T::M>;
    open spec fn m(&self) -> Seq<T::M> { models(self.0@) }
}

impl<T: Dup> Dup for List<T> {
    fn dup(&self) -> (r: List<T>) {
        let mut v = Vec::new();
        let mut i = 0;
        while i < self.0.len()
            invariant v@.len() == i, i <= self.0@.len(), forall|k: int| 0 <= k < i ==> (#[trigger] v@[k]).m() == self.0@[k].m(),
            decreases self.0@.len() - i,
        {
            v.push(self.0[i].dup());
            i += 1;
        }
        proof { assert(models(v@) =~= models(self.0@)); }
        List(v)
    }
}

impl<T: Key> Key for List<T> {
    fn same(&self, other: &List<T>) -> (r: bool) {
        if self.0.len() != other.0.len() {
            proof { assert(self.m().len() != other.m().len()); }
            return false;
        }
        let mut i = 0;
        while i < self.0.len()
            invariant self.0@.len() == other.0@.len(), i <= self.0@.len(), forall|k: int| 0 <= k < i ==> (#[trigger] self.0@[k]).m() == other.0@[k].m(),
            decreases self.0@.len() - i,
        {
            if !self.0[i].same(&other.0[i]) {
                proof { assert(self.m()[i as int] != other.m()[i as int]); }
                return false;
            }
            i += 1;
        }
        proof { assert(self.m() =~= other.m()); }
        true
    }
}

/// A `VecDeque`.
pub struct Queue<T>(pub VecDeque<T>);

impl<T: Model> Model for Queue<T> {
    type M = Seq<T::M>;
    open spec fn m(&self) -> Seq<T::M> { models(self.0@) }
}

impl<T: Model> Queue<T> {
    pub fn new() -> (r: Queue<T>)
        ensures r.m() == Seq::<T::M>::empty(),
    {
        let r = Queue(VecDeque::new());
        proof { assert(r.m() =~= Seq::empty()); }
        r
    }

    pub fn from(x: T) -> (r: Queue<T>)
        ensures r.m() == seq![x.m()],
    {
        let mut d = VecDeque::new();
        d.push_back(x);
        let r = Queue(d);
        proof { assert(r.m() =~= seq![x.m()]); }
        r
    }

    pub fn len(&self) -> (r: usize)
        ensures r == self.m().len(),
    {
        self.0.len()
    }

    pub fn is_empty(&self) -> (r: bool)
        ensures r == (self.m().len() == 0),
    {
        self.0.len() == 0
    }

    pub fn push_back(&mut self, x: T)
        ensures self.m() == old(self).m().push(x.m()),
    {
        self.0.push_back(x);
        proof { assert(self.m() =~= old(self).m().push(x.m())); }
    }

    pub fn pop_front(&mut self) -> (r: Option<T>)
        ensures
            r is None ==> old(self).m().len() == 0 && self.m() == old(self).m(),
            r matches Some(x) ==> old(self).m().len() > 0 && x.m() == old(self).m()[0] && self.m() == old(self).m().drop_first(),
    {
        let r = self.0.pop_front();
        proof { if r is Some { assert(self.m() =~= old(self).m().drop_first()); } }
        r
    }

    pub fn front(&self) -> (r: Option<&T>)
        ensures r is None <==> self.m().len() == 0, r matches Some(x) ==> x.m() == self.m()[0],
    {
        if self.0.len() == 0 { None } else { Some(&self.0[0]) }
    }

    pub fn at(&self, i: usize) -> (r: &T)
        requires i < self.m().len(),
        ensures r.m() == self.m()[i as int],
    {
        &self.0[i]
    }
}

/// A `HashMap`.
pub struct Table<K: Key, V: Model> {
    entries: Vec<(K, V)>,
}

pub closed spec fn distinct<K: Model, V>(s: Seq<(K, V)>) -> bool {
    forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && (#[trigger] s[i]).0.m() == (#[trigger] s[j]).0.m() ==> i == j
}

spec fn at_key<K: Model, V>(s: Seq<(K, V)>, k: K::M, i: int) -> bool { 0 <= i < s.len() && s[i].0.m() == k }

spec fn table<K: Model, V: Model>(s: Seq<(K, V)>) -> Map<K::M, V::M>
    decreases s.len(),
{
    if s.len() == 0 { Map::empty() } else { table(s.drop_last()).insert(s.last().0.m(), s.last().1.m()) }
}

proof fn lemma_table<K: Model, V: Model>(s: Seq<(K, V)>)
    requires distinct(s),
    ensures
        forall|i: int| 0 <= i < s.len() ==> table(s).dom().contains((#[trigger] s[i]).0.m()) && table(s)[s[i].0.m()] == s[i].1.m(),
        forall|k: K::M| #[trigger] table(s).dom().contains(k) ==> exists|i: int| at_key(s, k, i),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && (#[trigger] t[i]).0.m() == (#[trigger] t[j]).0.m() implies i == j by {
            assert(s[i] == t[i] && s[j] == t[j]);
        }
        lemma_table(t);
        assert forall|i: int| 0 <= i < s.len() implies table(s).dom().contains((#[trigger] s[i]).0.m()) && table(s)[s[i].0.m()] == s[i].1.m() by {
            if i < t.len() { assert(s[i] == t[i]); assert(s[i].0.m() != s[s.len() - 1].0.m()); }
        }
        assert forall|k: K::M| #[trigger] table(s).dom().contains(k) implies exists|i: int| at_key(s, k, i) by {
            if k == s.last().0.m() { assert(at_key(s, k, s.len() - 1)); } else {
                assert(table(t).dom().contains(k));
                let i = choose|i: int| at_key(t, k, i);
                assert(s[i] == t[i]);
                assert(at_key(s, k, i));
            }
        }
    }
}

/// Two tables with the same entries, each at its place, are the same but for `k`.
proof fn lemma_table_eq<K: Model, V: Model>(s: Seq<(K, V)>, want: Map<K::M, V::M>)
    requires
        distinct(s),
        forall|i: int| 0 <= i < s.len() ==> want.dom().contains((#[trigger] s[i]).0.m()) && want[s[i].0.m()] == s[i].1.m(),
        forall|k: K::M| #[trigger] want.dom().contains(k) ==> exists|i: int| at_key(s, k, i),
    ensures table(s) == want,
{
    lemma_table(s);
    assert forall|k: K::M| table(s).dom().contains(k) <==> want.dom().contains(k) by {
        if table(s).dom().contains(k) { let i = choose|i: int| at_key(s, k, i); assert(want.dom().contains(s[i].0.m())); }
        if want.dom().contains(k) { let i = choose|i: int| at_key(s, k, i); assert(table(s).dom().contains(s[i].0.m())); }
    }
    assert forall|k: K::M| #[trigger] table(s).dom().contains(k) implies table(s)[k] == want[k] by {
        let i = choose|i: int| at_key(s, k, i);
        assert(s[i].0.m() == k);
    }
    assert(table(s) =~= want);
}

impl<K: Key, V: Model> Model for Table<K, V> {
    type M = Map<K::M, V::M>;
    closed spec fn m(&self) -> Map<K::M, V::M> { table(self.entries@) }
}

impl<K: Key, V: Model> Table<K, V> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool { distinct(self.entries@) }

    pub fn new() -> (r: Table<K, V>)
        ensures r.m() == Map::<K::M, V::M>::empty(),
    {
        Table { entries: Vec::new() }
    }

    fn find(&self, k: &K) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> i < self.entries@.len() && self.entries@[i as int].0.m() == k.m() && self.m().dom().contains(k.m())
                && self.m()[k.m()] == self.entries@[i as int].1.m(),
            r is None <==> !self.m().dom().contains(k.m()),
            r is None ==> forall|i: int| 0 <= i < self.entries@.len() ==> (#[trigger] self.entries@[i]).0.m() != k.m(),
    {
        proof { use_type_invariant(self); lemma_table(self.entries@); }
        let mut i = 0;
        while i < self.entries.len()
            invariant i <= self.entries@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] self.entries@[j]).0.m() != k.m(), distinct(self.entries@),
            decreases self.entries@.len() - i,
        {
            if self.entries[i].0.same(k) {
                proof { lemma_table(self.entries@); }
                return Some(i);
            }
            i += 1;
        }
        proof {
            lemma_table(self.entries@);
            if self.m().dom().contains(k.m()) { let j = choose|j: int| at_key(self.entries@, k.m(), j); assert(self.entries@[j].0.m() != k.m()); }
        }
        None
    }

    pub fn contains_key(&self, k: &K) -> (r: bool)
        ensures r == self.m().dom().contains(k.m()),
    {
        self.find(k).is_some()
    }

    pub fn get(&self, k: &K) -> (r: Option<&V>)
        ensures
            r is Some <==> self.m().dom().contains(k.m()),
            r matches Some(v) ==> v.m() == self.m()[k.m()],
    {
        match self.find(k) { Some(i) => Some(&self.entries[i].1), None => None }
    }

    pub fn insert(&mut self, k: K, v: V)
        ensures self.m() == old(self).m().insert(k.m(), v.m()),
    {
        proof { use_type_invariant(&*self); lemma_table(self.entries@); }
        let ghost s = self.entries@;
        let ghost want = self.m().insert(k.m(), v.m());
        match self.find(&k) {
            Some(i) => {
                let mut es = Vec::new();
                core::mem::swap(&mut es, &mut self.entries);
                es.set(i, (k, v));
                proof {
                    let t = es@;
                    assert(t == s.update(i as int, (k, v)));
                    assert forall|a: int, b: int| 0 <= a < t.len() && 0 <= b < t.len() && (#[trigger] t[a]).0.m() == (#[trigger] t[b]).0.m() implies a == b by {
                        assert(s[a].0.m() == s[b].0.m());
                    }
                    assert forall|a: int| 0 <= a < t.len() implies want.dom().contains((#[trigger] t[a]).0.m()) && want[t[a].0.m()] == t[a].1.m() by {
                        if a != i { assert(t[a] == s[a]); assert(s[a].0.m() != s[i as int].0.m()); }
                    }
                    assert forall|q: K::M| #[trigger] want.dom().contains(q) implies exists|a: int| at_key(t, q, a) by {
                        if q == k.m() { assert(at_key(t, q, i as int)); } else {
                            let a = choose|a: int| at_key(s, q, a);
                            assert(at_key(t, q, a));
                        }
                    }
                    lemma_table_eq(t, want);
                }
                self.entries = es;
            },
            None => {
                let mut es = Vec::new();
                core::mem::swap(&mut es, &mut self.entries);
                es.push((k, v));
                proof {
                    let t = es@;
                    assert(t.drop_last() =~= s);
                    assert forall|a: int, b: int| 0 <= a < t.len() && 0 <= b < t.len() && (#[trigger] t[a]).0.m() == (#[trigger] t[b]).0.m() implies a == b by {
                        if a < s.len() { assert(t[a] == s[a]); }
                        if b < s.len() { assert(t[b] == s[b]); }
                    }
                }
                self.entries = es;
            },
        }
    }

    pub fn remove(&mut self, k: &K) -> (r: Option<V>)
        ensures
            r is Some <==> old(self).m().dom().contains(k.m()),
            r matches Some(v) ==> v.m() == old(self).m()[k.m()],
            self.m() == old(self).m().remove(k.m()),
    {
        proof { use_type_invariant(&*self); lemma_table(self.entries@); }
        let ghost s = self.entries@;
        let ghost want = self.m().remove(k.m());
        match self.find(k) {
            Some(i) => {
                let mut es = Vec::new();
                core::mem::swap(&mut es, &mut self.entries);
                let e = es.swap_remove(i);
                proof {
                    let t = es@;
                    let n = s.len() - 1;
                    assert forall|a: int| 0 <= a < t.len() implies #[trigger] t[a] == s[if a == i { n } else { a }] by {}
                    assert forall|a: int, b: int| 0 <= a < t.len() && 0 <= b < t.len() && (#[trigger] t[a]).0.m() == (#[trigger] t[b]).0.m() implies a == b by {}
                    assert forall|a: int| 0 <= a < t.len() implies want.dom().contains((#[trigger] t[a]).0.m()) && want[t[a].0.m()] == t[a].1.m() by {
                        let b = if a == i { n } else { a };
                        assert(s[b].0.m() != s[i as int].0.m());
                    }
                    assert forall|q: K::M| #[trigger] want.dom().contains(q) implies exists|a: int| at_key(t, q, a) by {
                        let a = choose|a: int| at_key(s, q, a);
                        if a == n { assert(at_key(t, q, i as int)); } else { assert(at_key(t, q, a)); }
                    }
                    lemma_table_eq(t, want);
                }
                self.entries = es;
                Some(e.1)
            },
            None => {
                proof { assert(self.m().remove(k.m()) =~= self.m()); }
                None
            },
        }
    }

    pub fn clear(&mut self)
        ensures self.m() == Map::<K::M, V::M>::empty(),
    {
        self.entries = Vec::new();
    }

    pub fn len(&self) -> (r: usize) { self.entries.len() }

    /// Every entry has a place below `len`.
    pub closed spec fn place(&self, k: K::M) -> int { choose|i: int| at_key(self.entries@, k, i) }

    pub closed spec fn size(&self) -> nat { self.entries@.len() }

    pub fn count(&self) -> (r: usize)
        ensures r == self.size(), forall|k: K::M| #[trigger] self.m().dom().contains(k) ==> 0 <= self.place(k) < self.size(),
    {
        proof { use_type_invariant(self); lemma_table(self.entries@); }
        self.entries.len()
    }

    /// The entry at a place, for a walk over the table.
    pub fn entry(&self, i: usize) -> (r: (&K, &V))
        requires i < self.size(),
        ensures
            self.m().dom().contains(r.0.m()), self.m()[r.0.m()] == r.1.m(), self.place(r.0.m()) == i,
            forall|k: K::M| #[trigger] self.m().dom().contains(k) && self.place(k) == i ==> k == r.0.m(),
    {
        proof { use_type_invariant(self); lemma_table(self.entries@); }
        let e = &self.entries[i];
        proof { assert(at_key(self.entries@, e.0.m(), i as int)); }
        (&e.0, &e.1)
    }
}

} // verus!
