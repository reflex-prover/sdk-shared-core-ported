//! Two trees that `describes` allows for one await say the same.
use vstd::prelude::*;
use super::resolve::*;
use crate::protocol::Restate::types::{Bytes, Fut, NoteId, Tree};
use crate::protocol::Restate::core::*;

verus! {

broadcast use vstd::seq::group_seq_axioms;

/// The runtime reads `t` and `u` alike: the same combinators over the same notifications. Free are the order and the number of the children, which
/// are "conceptually sets", and whether a race is called `UNKNOWN`.
#[verifier::opaque]
pub open spec fn same_tree(t: Tree, u: Tree) -> bool
    decreases t,
{
    let ts = t.nested;
    let us = u.nested;
    &&& t.kind == u.kind || t.kind <= 1 && u.kind <= 1
    &&& forall|i: nat| #![trigger t.completions.contains(i)] #![trigger u.completions.contains(i)] t.completions.contains(i) == u.completions.contains(i)
    &&& forall|i: nat| #![trigger t.signals.contains(i)] #![trigger u.signals.contains(i)] t.signals.contains(i) == u.signals.contains(i)
    &&& forall|n: Bytes| #![trigger t.names.contains(n)] #![trigger u.names.contains(n)] t.names.contains(n) == u.names.contains(n)
    &&& forall|a: Tree| #[trigger] ts.contains(a) ==> exists|b: Tree| #[trigger] us.contains(b) && same_tree(a, b)
    &&& forall|b: Tree| #[trigger] us.contains(b) ==> exists|a: Tree| #[trigger] ts.contains(a) && same_tree(a, b)
}

/// `t` has `id` itself, not in a nested tree.
pub open spec fn bears(t: Tree, id: NoteId) -> bool {
    match id { NoteId::Completion(i) => t.completions.contains(i), NoteId::Signal(i) => t.signals.contains(i), NoteId::Named(n) => t.names.contains(n) }
}

/// A child with an id of its own.
pub open spec fn names_it(m: Map<nat, NoteId>, x: Fut, id: NoteId) -> bool { x matches Fut::One(h) && m.dom().contains(h) && m[h] == id }

proof fn lemma_push<A>(s: Seq<A>, a: A, b: A)
    ensures s.push(a).contains(b) <==> s.contains(b) || a == b,
{
    let t = s.push(a);
    if s.contains(b) { let k = choose|k: int| 0 <= k < s.len() && s[k] == b; assert(t[k] == b); }
    if a == b { assert(t[s.len() as int] == b); }
    if t.contains(b) { let k = choose|k: int| 0 <= k < t.len() && t[k] == b; if k < s.len() { assert(s[k] == b); } }
}

proof fn lemma_noted_bears(t: Tree, m: Map<nat, NoteId>, h: nat, id: NoteId)
    ensures bears(noted(t, m, h), id) <==> bears(t, id) || names_it(m, Fut::One(h), id), noted(t, m, h).nested == t.nested, noted(t, m, h).kind == t.kind,
{
    if m.dom().contains(h) {
        match (m[h], id) {
            (NoteId::Completion(i), NoteId::Completion(j)) => { lemma_push(t.completions, i, j); },
            (NoteId::Signal(i), NoteId::Signal(j)) => { lemma_push(t.signals, i, j); },
            (NoteId::Named(i), NoteId::Named(j)) => { lemma_push(t.names, i, j); },
            _ => {},
        }
    }
}

/// The wire form of a combinator, by its children: the ids of its leaves, and the wire forms of the others.
proof fn lemma_wires_ids(m: Map<nat, NoteId>, kind: nat, fs: Seq<Fut>, id: NoteId)
    ensures
        wires(m, kind, fs).kind == kind,
        bears(wires(m, kind, fs), id) <==> exists|x: Fut| #[trigger] fs.contains(x) && names_it(m, x, id),
    decreases fs.len(),
{
    if fs.len() == 0 { assert(!bears(blank(kind), id)); } else {
        let (gs, z) = (fs.drop_last(), fs.last());
        let t = wires(m, kind, gs);
        lemma_wires_ids(m, kind, gs, id);
        assert(fs =~= gs.push(z));
        assert forall|x: Fut| #[trigger] fs.contains(x) <==> gs.contains(x) || z == x by { lemma_push(gs, z, x); }
        if let Fut::One(h) = z { lemma_noted_bears(t, m, h, id); }
        assert(fs.contains(z));
        if bears(t, id) { let x = choose|x: Fut| #[trigger] gs.contains(x) && names_it(m, x, id); assert(fs.contains(x)); }
        if exists|x: Fut| #[trigger] fs.contains(x) && names_it(m, x, id) {
            let x = choose|x: Fut| #[trigger] fs.contains(x) && names_it(m, x, id);
            assert(gs.contains(x) || z == x);
        }
    }
}

proof fn lemma_wires_nested(m: Map<nat, NoteId>, kind: nat, fs: Seq<Fut>, a: Tree)
    ensures wires(m, kind, fs).nested.contains(a) <==> exists|x: Fut| #[trigger] fs.contains(x) && !(x is One) && a == wire(m, x),
    decreases fs.len(),
{
    if fs.len() == 0 { assert(!blank(kind).nested.contains(a)); } else {
        let (gs, z) = (fs.drop_last(), fs.last());
        let t = wires(m, kind, gs);
        lemma_wires_nested(m, kind, gs, a);
        assert(fs =~= gs.push(z));
        assert forall|x: Fut| #[trigger] fs.contains(x) <==> gs.contains(x) || z == x by { lemma_push(gs, z, x); }
        match z { Fut::One(h) => { lemma_noted_bears(t, m, h, NoteId::Signal(0)); }, _ => { lemma_push(t.nested, wire(m, z), a); } }
        assert(fs.contains(z));
        if t.nested.contains(a) { let x = choose|x: Fut| #[trigger] gs.contains(x) && !(x is One) && a == wire(m, x); assert(fs.contains(x)); }
        if exists|x: Fut| #[trigger] fs.contains(x) && !(x is One) && a == wire(m, x) {
            let x = choose|x: Fut| #[trigger] fs.contains(x) && !(x is One) && a == wire(m, x);
            assert(gs.contains(x) || z == x);
        }
    }
}

pub open spec fn kind_of(f: Fut) -> nat { match f { Fut::Unknown(_) => 0, Fut::One(_) | Fut::First(_) => 1, Fut::All(_) => 2, Fut::Any(_) => 3, Fut::Every(_) => 4 } }

proof fn lemma_wire_is(m: Map<nat, NoteId>, f: Fut)
    requires !(f is One),
    ensures wire(m, f) == wires(m, kind_of(f), children(f)),
{}

/// A leaf of `f` that is not spent is a leaf of all that is left of `f`, and no other is.
proof fn lemma_same_ids(c: Core, m: Map<nat, NoteId>, f: Fut, g: Fut, k: Fut, id: NoteId)
    requires !(f is One), shaved(c, f, g), shaved(c, f, k), bears(wire(m, g), id),
    ensures bears(wire(m, k), id),
{
    hide(shaved);
    lemma_shaved_kind(c, f, g);
    lemma_shaved_kind(c, f, k);
    lemma_wire_is(m, g);
    lemma_wire_is(m, k);
    lemma_wires_ids(m, kind_of(g), children(g), id);
    lemma_wires_ids(m, kind_of(k), children(k), id);
    let y = choose|y: Fut| #[trigger] children(g).contains(y) && names_it(m, y, id);
    let x = lemma_left_of(c, f, g, y);
    lemma_shaved_kind(c, x, y);
    let z = lemma_leaves(c, f, k, x);
    lemma_shaved_kind(c, x, z);
    assert(z == y);
    assert(children(k).contains(z) && names_it(m, z, id));
}

/// What is left of `f` is determined, but for what `same_tree` leaves free.
#[verifier::spinoff_prover]
pub proof fn lemma_same_tree(c: Core, m: Map<nat, NoteId>, f: Fut, g: Fut, k: Fut)
    requires shaved(c, f, g), shaved(c, f, k),
    ensures same_tree(wire(m, g), wire(m, k)),
    decreases f, 1nat,
{
    hide(shaved);
    hide(wire);
    hide(eval);
    lemma_shaved_kind(c, f, g);
    lemma_shaved_kind(c, f, k);
    if f is One { lemma_same_self(wire(m, g)); } else {
        let (t, u) = (wire(m, g), wire(m, k));
        lemma_wire_is(m, g);
        lemma_wire_is(m, k);
        lemma_wires_ids(m, kind_of(g), children(g), NoteId::Signal(0));
        lemma_wires_ids(m, kind_of(k), children(k), NoteId::Signal(0));
        assert forall|id: NoteId| #[trigger] bears(t, id) == bears(u, id) by {
            if bears(t, id) { lemma_same_ids(c, m, f, g, k, id); }
            if bears(u, id) { lemma_same_ids(c, m, f, k, g, id); }
        }
        assert forall|i: nat| #![trigger t.completions.contains(i)] #![trigger u.completions.contains(i)] t.completions.contains(i) == u.completions.contains(i) by {
            assert(bears(t, NoteId::Completion(i)) == bears(u, NoteId::Completion(i)));
        }
        assert forall|i: nat| #![trigger t.signals.contains(i)] #![trigger u.signals.contains(i)] t.signals.contains(i) == u.signals.contains(i) by {
            assert(bears(t, NoteId::Signal(i)) == bears(u, NoteId::Signal(i)));
        }
        assert forall|n: Bytes| #![trigger t.names.contains(n)] #![trigger u.names.contains(n)] t.names.contains(n) == u.names.contains(n) by {
            assert(bears(t, NoteId::Named(n)) == bears(u, NoteId::Named(n)));
        }
        let ts = t.nested;
        let us = u.nested;
        assert forall|a: Tree| #[trigger] ts.contains(a) implies exists|b: Tree| #[trigger] us.contains(b) && same_tree(a, b) by {
            lemma_wires_nested(m, kind_of(g), children(g), a);
            let y = choose|y: Fut| #[trigger] children(g).contains(y) && !(y is One) && a == wire(m, y);
            let x = lemma_left_of(c, f, g, y);
            let z = lemma_leaves(c, f, k, x);
            lemma_step(c, m, f, x, y, z);
            lemma_wires_nested(m, kind_of(k), children(k), wire(m, z));
        }
        assert forall|b: Tree| #[trigger] us.contains(b) implies exists|a: Tree| #[trigger] ts.contains(a) && same_tree(a, b) by {
            lemma_wires_nested(m, kind_of(k), children(k), b);
            let z = choose|z: Fut| #[trigger] children(k).contains(z) && !(z is One) && b == wire(m, z);
            let x = lemma_left_of(c, f, k, z);
            let y = lemma_leaves(c, f, g, x);
            lemma_step(c, m, f, x, y, z);
            lemma_wires_nested(m, kind_of(g), children(g), wire(m, y));
        }
        lemma_same(t, u);
    }
}

proof fn lemma_step(c: Core, m: Map<nat, NoteId>, f: Fut, x: Fut, y: Fut, z: Fut)
    requires !(f is One), children(f).contains(x), shaved(c, x, y), shaved(c, x, z),
    ensures same_tree(wire(m, y), wire(m, z)), y is One <==> z is One,
    decreases f, 0nat,
{
    lemma_child_of(f, x);
    lemma_shaved_kind(c, x, y);
    lemma_shaved_kind(c, x, z);
    lemma_same_tree(c, m, x, y, z);
}

/// `same_tree`, one level deep.
proof fn lemma_same(t: Tree, u: Tree)
    requires
        t.kind == u.kind || t.kind <= 1 && u.kind <= 1,
        forall|i: nat| #![trigger t.completions.contains(i)] #![trigger u.completions.contains(i)] t.completions.contains(i) == u.completions.contains(i),
        forall|i: nat| #![trigger t.signals.contains(i)] #![trigger u.signals.contains(i)] t.signals.contains(i) == u.signals.contains(i),
        forall|n: Bytes| #![trigger t.names.contains(n)] #![trigger u.names.contains(n)] t.names.contains(n) == u.names.contains(n),
        forall|a: Tree| #[trigger] t.nested.contains(a) ==> exists|b: Tree| #[trigger] u.nested.contains(b) && same_tree(a, b),
        forall|b: Tree| #[trigger] u.nested.contains(b) ==> exists|a: Tree| #[trigger] t.nested.contains(a) && same_tree(a, b),
    ensures same_tree(t, u),
{
    reveal_with_fuel(same_tree, 1);
}

proof fn lemma_same_self(t: Tree)
    ensures same_tree(t, t),
    decreases t,
{
    let ts = t.nested;
    assert forall|a: Tree| #[trigger] ts.contains(a) implies same_tree(a, a) by {
        lemma_nested_of(t, a);
        lemma_same_self(a);
    }
    lemma_same(t, t);
}

pub proof fn lemma_same_sym(t: Tree, u: Tree)
    requires same_tree(t, u),
    ensures same_tree(u, t),
    decreases t,
{
    let ts = t.nested;
    let us = u.nested;
    assert forall|b: Tree| #[trigger] us.contains(b) implies exists|a: Tree| #[trigger] ts.contains(a) && same_tree(b, a) by {
        let a = lemma_same_nested(t, u, b, false);
        lemma_nested_of(t, a);
        lemma_same_sym(a, b);
    }
    assert forall|a: Tree| #[trigger] ts.contains(a) implies exists|b: Tree| #[trigger] us.contains(b) && same_tree(b, a) by {
        let b = lemma_same_nested(t, u, a, true);
        lemma_nested_of(t, a);
        lemma_same_sym(a, b);
    }
    lemma_same_flat(t, u);
    lemma_same(u, t);
}

/// The nested tree of the other that is the same as `x`, which is one of `t` if `left`, and else one of `u`.
proof fn lemma_same_nested(t: Tree, u: Tree, x: Tree, left: bool) -> (y: Tree)
    requires same_tree(t, u), if left { t.nested.contains(x) } else { u.nested.contains(x) },
    ensures if left { u.nested.contains(y) && same_tree(x, y) } else { t.nested.contains(y) && same_tree(y, x) },
{
    reveal_with_fuel(same_tree, 1);
    let ts = t.nested;
    let us = u.nested;
    if left { assert(ts.contains(x)); choose|b: Tree| #[trigger] us.contains(b) && same_tree(x, b) } else { assert(us.contains(x)); choose|a: Tree| #[trigger] ts.contains(a) && same_tree(a, x) }
}

proof fn lemma_same_flat(t: Tree, u: Tree)
    requires same_tree(t, u),
    ensures
        t.kind == u.kind || t.kind <= 1 && u.kind <= 1,
        forall|i: nat| #![trigger t.completions.contains(i)] #![trigger u.completions.contains(i)] t.completions.contains(i) == u.completions.contains(i),
        forall|i: nat| #![trigger t.signals.contains(i)] #![trigger u.signals.contains(i)] t.signals.contains(i) == u.signals.contains(i),
        forall|n: Bytes| #![trigger t.names.contains(n)] #![trigger u.names.contains(n)] t.names.contains(n) == u.names.contains(n),
{
    reveal_with_fuel(same_tree, 1);
}

proof fn lemma_nested_of(t: Tree, a: Tree)
    requires t.nested.contains(a),
    ensures decreases_to!(t => a),
{}

} // verus!
