//! [port, T9] `Vec::<String>::sort`: the order of the octets, and an insertion that keeps it.
use vstd::prelude::*;
use super::base::*;
use crate::protocol::Restate::types::Bytes;
use crate::protocol::Restate::core::before;

verus! {

broadcast use vstd::seq::group_seq_axioms;

proof fn lemma_before_trans(a: Bytes, b: Bytes, c: Bytes)
    requires before(a, b), before(b, c),
    ensures before(a, c),
    decreases a.len(),
{
    if a.len() > 0 && a[0] == b[0] && b[0] == c[0] { lemma_before_trans(a.drop_first(), b.drop_first(), c.drop_first()); }
}

proof fn lemma_before_total(a: Bytes, b: Bytes)
    requires a != b,
    ensures before(a, b) || before(b, a),
    decreases a.len(),
{
    if a.len() == 0 { if b.len() == 0 { assert(a =~= b); } }
    else if b.len() > 0 && a[0] == b[0] {
        if a.drop_first() == b.drop_first() { assert(a =~= seq![a[0]] + a.drop_first()); assert(b =~= seq![b[0]] + b.drop_first()); }
        lemma_before_total(a.drop_first(), b.drop_first());
    }
}

proof fn lemma_before_at(a: Bytes, b: Bytes, i: int)
    requires 0 <= i <= a.len(), i <= b.len(), forall|k: int| 0 <= k < i ==> a[k] == b[k],
    ensures before(a, b) == before(a.skip(i), b.skip(i)),
    decreases i,
{
    if i == 0 { assert(a.skip(0) =~= a); assert(b.skip(0) =~= b); } else {
        lemma_before_at(a.drop_first(), b.drop_first(), i - 1);
        assert(a.drop_first().skip(i - 1) =~= a.skip(i));
        assert(b.drop_first().skip(i - 1) =~= b.skip(i));
    }
}

/// `a < b`.
pub fn less(a: &Octets, b: &Octets) -> (r: bool)
    ensures r == before(a.m(), b.m()),
{
    let mut i = 0;
    while i < a.0.len() && i < b.0.len()
        invariant i <= a.0@.len(), i <= b.0@.len(), forall|k: int| 0 <= k < i ==> a.0@[k] == b.0@[k],
        decreases a.0@.len() - i,
    {
        if a.0[i] != b.0[i] {
            proof { lemma_before_at(a.0@, b.0@, i as int); }
            return a.0[i] < b.0[i];
        }
        i += 1;
    }
    proof { lemma_before_at(a.0@, b.0@, i as int); }
    i < b.0.len()
}

pub open spec fn sorted(ks: Seq<Bytes>) -> bool { forall|i: int, j: int| #![trigger ks[i], ks[j]] 0 <= i < j < ks.len() ==> before(ks[i], ks[j]) }

/// `k` put where it belongs.
pub fn insert_sorted(ks: &mut List<Octets>, k: Octets)
    requires sorted(old(ks).m()), !old(ks).m().contains(k.m()),
    ensures sorted(ks.m()), forall|x: Bytes| #[trigger] ks.m().contains(x) <==> old(ks).m().contains(x) || x == k.m(),
{
    let ghost s = ks.m();
    let ghost q = k.m();
    let mut i = 0;
    while i < ks.0.len() && less(&ks.0[i], &k)
        invariant ks.m() == s, q == k.m(), i <= s.len(), s.len() == ks.0@.len(), forall|j: int| 0 <= j < i ==> before(#[trigger] s[j], q),
        decreases s.len() - i,
    {
        i += 1;
    }
    proof {
        if i < s.len() {
            assert(s[i as int] != q) by { assert(s.contains(s[i as int])); }
            lemma_before_total(q, s[i as int]);
            assert forall|j: int| i <= j < s.len() implies before(q, #[trigger] s[j]) by { if j > i { lemma_before_trans(q, s[i as int], s[j]); } }
        }
    }
    ks.0.insert(i, k);
    proof {
        let t = ks.m();
        assert(t =~= s.insert(i as int, q));
        assert forall|x: Bytes| #[trigger] t.contains(x) <==> s.contains(x) || x == q by {
            if s.contains(x) { let j = choose|j: int| 0 <= j < s.len() && s[j] == x; assert(t[if j < i { j } else { j + 1 }] == x); }
            if x == q { assert(t[i as int] == x); }
            if t.contains(x) { let j = choose|j: int| 0 <= j < t.len() && t[j] == x; if j < i { assert(s[j] == x); } else if j > i { assert(s[j - 1] == x); } }
        }
        assert forall|a: int, b: int| #![trigger t[a], t[b]] 0 <= a < b < t.len() implies before(t[a], t[b]) by {
            if a < i && b < i { assert(before(s[a], s[b])); }
            else if a < i && b > i { assert(before(s[a], s[b - 1])); }
            else if a > i { assert(before(s[a - 1], s[b - 1])); }
        }
    }
}

} // verus!
