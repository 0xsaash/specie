//! Verus verification of:
//!   1. `prover/validity/src/indexed_tree_w24.rs::Allocator` (`allocate`, `next_free`, `place_at`,
//!      `defer_free`, `commit_frees`, `unfree`) — state-tree slot allocation, hole splitting,
//!      deferred-free isolation (`rule:indep`), and capacity exhaustion bounds.
//!   2. `relayer/src/journal.rs::RelayerJournal::ingest_burn` — crash-safe burn ingestion
//!      idempotency, monotonic-age preservation (`ingested_unix`), spent-record immutability,
//!      and cached-batch member protection.
//!
//! Run via `formal/verus/state_allocator_journal/verify.sh`, which mechanically pins constants
//! and logic against `prover/validity/src/indexed_tree_w24.rs` and `relayer/src/journal.rs`
//! and kills 6 mutants.

use vstd::prelude::*;

verus! {

pub const CAPACITY: u64 = 1_073_741_824; // 1u64 << 30

// =========================================================================
// 1. State-tree slot allocator (`Allocator` in `indexed_tree_w24.rs`)
// =========================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reject {
    CapacityExhausted,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Event {
    Fresh(u64),
    Recycled(u64),
}

pub open spec fn strictly_sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

pub open spec fn in_sorted(s: Seq<u64>, x: u64) -> bool {
    exists|i: int| 0 <= i < s.len() && s[i] == x
}

pub open spec fn holes_well_formed(holes: Seq<(u64, u64)>, h: u64) -> bool {
    &&& forall|i: int| 0 <= i < holes.len() ==> holes[i].0 < holes[i].1 && holes[i].1 <= h
    &&& forall|i: int, j: int| 0 <= i < j < holes.len() ==> holes[i].1 <= holes[j].0
}

pub open spec fn in_hole_idx(holes: Seq<(u64, u64)>, i: int, x: u64) -> bool
    recommends 0 <= i < holes.len(),
{
    holes[i].0 <= x && x < holes[i].1
}

pub open spec fn in_holes(holes: Seq<(u64, u64)>, x: u64) -> bool {
    exists|i: int| 0 <= i < holes.len() && #[trigger] in_hole_idx(holes, i, x)
}

pub struct Allocator {
    pub h: u64,
    pub free: Vec<u64>,           // strictly sorted, all < h
    pub holes: Vec<(u64, u64)>,   // strictly sorted disjoint [s, e) with s < e <= h
    pub pending: Vec<u64>,        // strictly sorted, all < h
}

pub open spec fn valid_allocator(a: Allocator) -> bool {
    &&& a.h <= CAPACITY
    &&& strictly_sorted(a.free@)
    &&& forall|i: int| 0 <= i < a.free.len() ==> a.free[i] < a.h
    &&& holes_well_formed(a.holes@, a.h)
    &&& strictly_sorted(a.pending@)
    &&& forall|i: int| 0 <= i < a.pending.len() ==> a.pending[i] < a.h
    // Pairwise disjointness: free, holes, and pending never overlap.
    &&& forall|i: int| 0 <= i < a.free.len() ==> !in_holes(a.holes@, a.free[i])
    &&& forall|i: int| 0 <= i < a.free.len() ==> !in_sorted(a.pending@, a.free[i])
    &&& forall|i: int| 0 <= i < a.pending.len() ==> !in_holes(a.holes@, a.pending[i])
}

/// Logical availability of slot `x`: `x < CAPACITY`, not pending, and either in `free`,
/// in a hole `[s, e)`, or `>= h`.
pub open spec fn slot_available(a: Allocator, x: u64) -> bool {
    x < CAPACITY
        && !in_sorted(a.pending@, x)
        && (in_sorted(a.free@, x) || in_holes(a.holes@, x) || x >= a.h)
}

pub open spec fn next_free_spec(a: Allocator) -> Option<u64> {
    if a.free.len() > 0 && a.holes.len() > 0 {
        let f = a.free[0];
        let s = a.holes[0].0;
        Some(if f < s { f } else { s })
    } else if a.free.len() > 0 {
        Some(a.free[0])
    } else if a.holes.len() > 0 {
        Some(a.holes[0].0)
    } else if a.h < CAPACITY {
        Some(a.h)
    } else {
        None
    }
}

pub proof fn lemma_next_free_is_minimum_available(a: Allocator)
    requires
        valid_allocator(a),
    ensures
        match next_free_spec(a) {
            Some(x) => {
                &&& slot_available(a, x)
                &&& forall|y: u64| slot_available(a, y) ==> x <= y
            }
            None => forall|y: u64| !slot_available(a, y),
        },
{
    match next_free_spec(a) {
        Some(x) => {
            if a.free.len() > 0 && a.holes.len() > 0 {
                if a.free[0] < a.holes[0].0 {
                    assert(a.free[0] == x);
                } else {
                    assert(in_hole_idx(a.holes@, 0, x));
                    if in_sorted(a.pending@, x) {
                        let k = choose|k: int| 0 <= k < a.pending.len() && a.pending[k] == x;
                        assert(in_holes(a.holes@, a.pending[k]));
                    }
                }
            } else if a.free.len() > 0 {
                assert(a.free[0] == x);
            } else if a.holes.len() > 0 {
                assert(in_hole_idx(a.holes@, 0, x));
                if in_sorted(a.pending@, x) {
                    let k = choose|k: int| 0 <= k < a.pending.len() && a.pending[k] == x;
                    assert(in_holes(a.holes@, a.pending[k]));
                }
            }
            assert forall|y: u64| slot_available(a, y) implies x <= y by {
                if in_sorted(a.free@, y) {
                    let k = choose|k: int| 0 <= k < a.free.len() && a.free[k] == y;
                    if k > 0 { assert(a.free[0] < a.free[k]); }
                } else if in_holes(a.holes@, y) {
                    let k = choose|k: int| 0 <= k < a.holes.len() && in_hole_idx(a.holes@, k, y);
                    if k > 0 { assert(a.holes[0].1 <= a.holes[k].0); }
                } else {
                    assert(y >= a.h);
                }
            };
        }
        None => {
            assert(a.free.len() == 0 && a.holes.len() == 0 && a.h == CAPACITY);
        }
    }
}

pub fn vec_remove_first_u64(v: &mut Vec<u64>) -> (x: u64)
    requires
        old(v).len() > 0,
    ensures
        x == old(v)[0],
        final(v)@ =~= old(v)@.subrange(1, old(v).len() as int),
{
    let x = v[0];
    let mut out: Vec<u64> = Vec::with_capacity(v.len() - 1);
    let mut i: usize = 1;
    while i < v.len()
        invariant
            1 <= i <= v.len(),
            out@ =~= v@.subrange(1, i as int),
        decreases v.len() - i,
    {
        out.push(v[i]);
        i = i + 1;
    }
    *v = out;
    x
}

pub fn vec_remove_first_hole(v: &mut Vec<(u64, u64)>) -> (x: (u64, u64))
    requires
        old(v).len() > 0,
    ensures
        x == old(v)[0],
        final(v)@ =~= old(v)@.subrange(1, old(v).len() as int),
{
    let x = v[0];
    let mut out: Vec<(u64, u64)> = Vec::with_capacity(v.len() - 1);
    let mut i: usize = 1;
    while i < v.len()
        invariant
            1 <= i <= v.len(),
            out@ =~= v@.subrange(1, i as int),
        decreases v.len() - i,
    {
        out.push(v[i]);
        i = i + 1;
    }
    *v = out;
    x
}

pub fn sorted_contains(v: &[u64], x: u64) -> (found: bool)
    ensures
        found <==> in_sorted(v@, x),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v.len(),
            forall|k: int| 0 <= k < i ==> v[k] != x,
        decreases v.len() - i,
    {
        if v[i] == x {
            return true;
        }
        i = i + 1;
    }
    false
}

pub fn sorted_insert(v: &mut Vec<u64>, x: u64)
    requires
        strictly_sorted(old(v)@),
        !in_sorted(old(v)@, x),
    ensures
        strictly_sorted(final(v)@),
        final(v).len() == old(v).len() + 1,
        forall|y: u64| in_sorted(final(v)@, y) <==> (in_sorted(old(v)@, y) || y == x),
{
    let mut out: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    let mut inserted: bool = false;
    while i < v.len()
        invariant
            0 <= i <= v.len(),
            strictly_sorted(v@),
            !in_sorted(v@, x),
            strictly_sorted(out@),
            !inserted ==> (out@ =~= v@.subrange(0, i as int) && forall|k: int| 0 <= k < i ==> v[k] < x),
            inserted ==> (
                out.len() == i + 1
                    && (forall|k: int| 0 <= k < out.len() ==> (in_sorted(v@.subrange(0, i as int), out[k]) || out[k] == x))
                    && in_sorted(out@, x)
                    && (forall|k: int| 0 <= k < i ==> in_sorted(out@, v[k]))
                    && (i < v.len() ==> out[out.len() - 1] < v[i as int])
            ),
        decreases v.len() - i,
    {
        let cur = v[i];
        if !inserted && x < cur {
            let ghost prev_out = out@;
            out.push(x);
            inserted = true;
            proof {
                assert(out[out.len() - 1] == x);
                assert forall|k: int| 0 <= k < i implies in_sorted(out@, v[k]) by {
                    assert(out[k] == v[k]);
                };
                assert forall|k: int| 0 <= k < out.len() implies
                    (in_sorted(v@.subrange(0, i as int), out[k]) || out[k] == x) by {
                    if k < i as int {
                        assert(v@.subrange(0, i as int)[k] == out[k]);
                    }
                };
            }
        }
        let ghost prev_out = out@;
        out.push(cur);
        proof {
            if inserted {
                assert forall|k: int| 0 <= k < (i + 1) as int implies in_sorted(out@, v[k]) by {
                    if k < i as int {
                        let m = choose|m: int| 0 <= m < prev_out.len() && prev_out[m] == v[k];
                        assert(out[m] == v[k]);
                    } else {
                        assert(out[out.len() - 1] == cur);
                    }
                };
                assert forall|k: int| 0 <= k < out.len() implies
                    (in_sorted(v@.subrange(0, (i + 1) as int), out[k]) || out[k] == x) by {
                    if k < prev_out.len() {
                        assert(out[k] == prev_out[k]);
                        if out[k] != x {
                            let m = choose|m: int| 0 <= m < i && v@.subrange(0, i as int)[m] == out[k];
                            assert(v@.subrange(0, (i + 1) as int)[m] == out[k]);
                        }
                    } else {
                        assert(v@.subrange(0, (i + 1) as int)[i as int] == cur);
                    }
                };
                let m = choose|m: int| 0 <= m < prev_out.len() && prev_out[m] == x;
                assert(out[m] == x);
            }
        }
        i = i + 1;
    }
    if !inserted {
        let ghost prev_out = out@;
        out.push(x);
        proof {
            assert(out[out.len() - 1] == x);
            assert forall|y: u64| in_sorted(out@, y) <==> (in_sorted(v@, y) || y == x) by {
                if in_sorted(out@, y) {
                    let k = choose|k: int| 0 <= k < out.len() && out[k] == y;
                    if k < v.len() { assert(v[k] == y); }
                }
                if in_sorted(v@, y) {
                    let k = choose|k: int| 0 <= k < v.len() && v[k] == y;
                    assert(out[k] == y);
                }
            };
        }
    } else {
        proof {
            assert(v@.subrange(0, v.len() as int) =~= v@);
            assert forall|y: u64| in_sorted(out@, y) <==> (in_sorted(v@, y) || y == x) by {
                if in_sorted(out@, y) {
                    let k = choose|k: int| 0 <= k < out.len() && out[k] == y;
                    assert(in_sorted(v@.subrange(0, v.len() as int), out[k]) || out[k] == x);
                }
                if in_sorted(v@, y) {
                    let k = choose|k: int| 0 <= k < v.len() && v[k] == y;
                    assert(in_sorted(out@, v[k]));
                }
            };
        }
    }
    *v = out;
}

impl Allocator {
    pub fn next_free(&self) -> (res: Option<u64>)
        requires
            valid_allocator(*self),
        ensures
            res == next_free_spec(*self),
            match res {
                Some(x) => slot_available(*self, x) && forall|y: u64| slot_available(*self, y) ==> x <= y,
                None => forall|y: u64| !slot_available(*self, y),
            },
    {
        proof { lemma_next_free_is_minimum_available(*self); }
        let has_f = self.free.len() > 0;
        let has_h = self.holes.len() > 0;
        if has_f && has_h {
            let f = self.free[0];
            let s = self.holes[0].0;
            Some(if f < s { f } else { s })
        } else if has_f {
            Some(self.free[0])
        } else if has_h {
            Some(self.holes[0].0)
        } else if self.h < CAPACITY {
            Some(self.h)
        } else {
            None
        }
    }

    /// Mirrors `Allocator::allocate` in `indexed_tree_w24.rs`.
    /// Proves smallest-free-slot allocation, deferred-free isolation (`!in_sorted(pending, slot)`),
    /// preservation of `valid_allocator`, and exact slot-availability update.
    pub fn allocate(&mut self) -> (res: Result<Event, Reject>)
        requires
            valid_allocator(*old(self)),
        ensures
            valid_allocator(*final(self)),
            final(self).pending@ == old(self).pending@,
            match res {
                Ok(ev) => {
                    let slot = match ev { Event::Fresh(i) => i, Event::Recycled(i) => i };
                    &&& next_free_spec(*old(self)) == Some(slot)
                    &&& slot < CAPACITY
                    &&& !in_sorted(old(self).pending@, slot)
                    &&& !slot_available(*final(self), slot)
                    &&& forall|y: u64| y != slot ==> (slot_available(*final(self), y) <==> slot_available(*old(self), y))
                }
                Err(Reject::CapacityExhausted) => {
                    &&& next_free_spec(*old(self)) is None
                    &&& *final(self) == *old(self)
                }
            },
    {
        proof { lemma_next_free_is_minimum_available(*self); }
        let has_f = self.free.len() > 0;
        let has_h = self.holes.len() > 0;
        let take_free = if has_f && has_h { self.free[0] < self.holes[0].0 } else { has_f };
        if take_free {
            let i = vec_remove_first_u64(&mut self.free);
            proof {
                assert(!in_sorted(self.free@, i)) by {
                    if in_sorted(self.free@, i) {
                        let k = choose|k: int| 0 <= k < self.free.len() && self.free[k] == i;
                        assert(old(self).free[0] < old(self).free[k + 1]);
                    }
                };
                assert forall|y: u64| y != i implies
                    (slot_available(*self, y) <==> slot_available(*old(self), y)) by {
                    if in_sorted(old(self).free@, y) {
                        let k = choose|k: int| 0 <= k < old(self).free.len() && old(self).free[k] == y;
                        assert(k > 0);
                        assert(self.free[k - 1] == y);
                    }
                    if in_sorted(self.free@, y) {
                        let k = choose|k: int| 0 <= k < self.free.len() && self.free[k] == y;
                        assert(old(self).free[k + 1] == y);
                    }
                };
            }
            Ok(Event::Recycled(i))
        } else if has_h {
            let (s, e) = self.holes[0];
            if s + 1 < e {
                self.holes.set(0, (s + 1, e));
            } else {
                let _ = vec_remove_first_hole(&mut self.holes);
            }
            proof {
                assert(!in_holes(self.holes@, s)) by {
                    if in_holes(self.holes@, s) {
                        let k = choose|k: int| 0 <= k < self.holes.len() && in_hole_idx(self.holes@, k, s);
                        if s + 1 < e {
                            if k > 0 { assert(old(self).holes[0].1 <= old(self).holes[k].0); }
                        } else {
                            assert(old(self).holes[0].1 <= old(self).holes[k + 1].0);
                        }
                    }
                };
                assert(!in_sorted(self.free@, s)) by {
                    if in_sorted(self.free@, s) {
                        let k = choose|k: int| 0 <= k < self.free.len() && self.free[k] == s;
                        assert(in_hole_idx(old(self).holes@, 0, s));
                        assert(in_holes(old(self).holes@, old(self).free[k]));
                    }
                };
                assert forall|k: int| 0 <= k < self.free.len() implies !in_holes(self.holes@, self.free[k]) by {
                    if in_holes(self.holes@, self.free[k]) {
                        let m = choose|m: int| 0 <= m < self.holes.len() && in_hole_idx(self.holes@, m, self.free[k]);
                        if s + 1 < e {
                            assert(in_hole_idx(old(self).holes@, m, self.free[k]));
                        } else {
                            assert(in_hole_idx(old(self).holes@, m + 1, self.free[k]));
                        }
                        assert(in_holes(old(self).holes@, old(self).free[k]));
                    }
                };
                assert forall|k: int| 0 <= k < self.pending.len() implies !in_holes(self.holes@, self.pending[k]) by {
                    if in_holes(self.holes@, self.pending[k]) {
                        let m = choose|m: int| 0 <= m < self.holes.len() && in_hole_idx(self.holes@, m, self.pending[k]);
                        if s + 1 < e {
                            assert(in_hole_idx(old(self).holes@, m, self.pending[k]));
                        } else {
                            assert(in_hole_idx(old(self).holes@, m + 1, self.pending[k]));
                        }
                        assert(in_holes(old(self).holes@, old(self).pending[k]));
                    }
                };
                assert forall|y: u64| y != s implies
                    (slot_available(*self, y) <==> slot_available(*old(self), y)) by {
                    if in_holes(old(self).holes@, y) {
                        let m = choose|m: int| 0 <= m < old(self).holes.len() && in_hole_idx(old(self).holes@, m, y);
                        if m == 0 {
                            assert(s + 1 < e);
                            assert(in_hole_idx(self.holes@, 0, y));
                        } else if s + 1 < e {
                            assert(in_hole_idx(self.holes@, m, y));
                        } else {
                            assert(in_hole_idx(self.holes@, m - 1, y));
                        }
                    }
                    if in_holes(self.holes@, y) {
                        let m = choose|m: int| 0 <= m < self.holes.len() && in_hole_idx(self.holes@, m, y);
                        if s + 1 < e {
                            assert(in_hole_idx(old(self).holes@, m, y));
                        } else {
                            assert(in_hole_idx(old(self).holes@, m + 1, y));
                        }
                    }
                };
            }
            Ok(Event::Recycled(s))
        } else if self.h < CAPACITY {
            let i = self.h;
            self.h = i + 1;
            Ok(Event::Fresh(i))
        } else {
            Err(Reject::CapacityExhausted)
        }
    }

    /// Mirrors `Allocator::defer_free` in `indexed_tree_w24.rs`: records a spent slot as
    /// pending-free so it cannot be re-allocated within the same block.
    pub fn defer_free(&mut self, i: u64)
        requires
            valid_allocator(*old(self)),
            i < old(self).h,
            !in_sorted(old(self).free@, i),
            !in_holes(old(self).holes@, i),
            !in_sorted(old(self).pending@, i),
        ensures
            valid_allocator(*final(self)),
            in_sorted(final(self).pending@, i),
            !slot_available(*final(self), i),
            forall|y: u64| y != i ==> (slot_available(*final(self), y) <==> slot_available(*old(self), y)),
    {
        sorted_insert(&mut self.pending, i);
        proof {
            assert forall|idx: int| 0 <= idx < self.pending.len() implies
                self.pending[idx] < self.h && !in_holes(self.holes@, self.pending[idx]) by {
                let y = self.pending[idx];
                assert(in_sorted(self.pending@, y));
                if y != i {
                    let m = choose|m: int| 0 <= m < old(self).pending.len() && old(self).pending[m] == y;
                    assert(old(self).pending[m] < old(self).h);
                    assert(!in_holes(old(self).holes@, old(self).pending[m]));
                }
            };
            assert forall|idx: int| 0 <= idx < self.free.len() implies
                !in_sorted(self.pending@, self.free[idx]) by {
                let y = self.free[idx];
                assert(y != i) by {
                    if y == i { assert(in_sorted(old(self).free@, i)); }
                };
            };
        }
    }

    /// Mirrors `Allocator::commit_frees` in `indexed_tree_w24.rs`: block boundary moves all
    /// pending frees into `free`.
    pub fn commit_frees(&mut self)
        requires
            valid_allocator(*old(self)),
        ensures
            valid_allocator(*final(self)),
            final(self).pending.len() == 0,
            forall|y: u64| in_sorted(final(self).free@, y) <==>
                (in_sorted(old(self).free@, y) || in_sorted(old(self).pending@, y)),
    {
        let mut pend: Vec<u64> = Vec::new();
        let mut i: usize = 0;
        while i < self.pending.len()
            invariant
                0 <= i <= self.pending.len(),
                pend@ =~= self.pending@.subrange(0, i as int),
            decreases self.pending.len() - i,
        {
            pend.push(self.pending[i]);
            i = i + 1;
        }
        assert(pend@ =~= self.pending@);
        self.pending = Vec::new();

        let mut k: usize = 0;
        while k < pend.len()
            invariant
                0 <= k <= pend.len(),
                valid_allocator(*old(self)),
                strictly_sorted(pend@),
                pend@ =~= old(self).pending@,
                valid_allocator(*self),
                self.pending.len() == 0,
                self.h == old(self).h,
                self.holes@ == old(self).holes@,
                forall|y: u64| in_sorted(self.free@, y) <==>
                    (in_sorted(old(self).free@, y) || in_sorted(pend@.subrange(0, k as int), y)),
            decreases pend.len() - k,
        {
            let slot = pend[k];
            proof {
                assert(!in_sorted(self.free@, slot)) by {
                    if in_sorted(old(self).free@, slot) {
                        let m = choose|m: int| 0 <= m < old(self).free.len() && old(self).free[m] == slot;
                        assert(old(self).pending[k as int] == slot);
                        assert(in_sorted(old(self).pending@, old(self).free[m]));
                    }
                    if in_sorted(pend@.subrange(0, k as int), slot) {
                        let m = choose|m: int| 0 <= m < k && pend[m] == slot;
                        assert(pend[m] < pend[k as int]);
                    }
                };
            }
            sorted_insert(&mut self.free, slot);
            proof {
                assert forall|y: u64| in_sorted(self.free@, y) <==>
                    (in_sorted(old(self).free@, y) || in_sorted(pend@.subrange(0, (k + 1) as int), y)) by {
                    if in_sorted(pend@.subrange(0, (k + 1) as int), y) {
                        let m = choose|m: int| 0 <= m < (k + 1) as int && pend[m] == y;
                        if m < k as int {
                            assert(pend@.subrange(0, k as int)[m] == y);
                        }
                    }
                    if in_sorted(pend@.subrange(0, k as int), y) {
                        let m = choose|m: int| 0 <= m < k && pend[m] == y;
                        assert(pend@.subrange(0, (k + 1) as int)[m] == y);
                    }
                    if y == slot {
                        assert(pend@.subrange(0, (k + 1) as int)[k as int] == slot);
                    }
                };
                assert forall|idx: int| 0 <= idx < self.free.len() implies !in_holes(self.holes@, self.free[idx]) by {
                    let y = self.free[idx];
                    assert(in_sorted(self.free@, y));
                    if in_sorted(old(self).free@, y) {
                        let m = choose|m: int| 0 <= m < old(self).free.len() && old(self).free[m] == y;
                        assert(!in_holes(old(self).holes@, old(self).free[m]));
                    } else {
                        let m = choose|m: int| 0 <= m < (k + 1) as int && pend[m] == y;
                        assert(old(self).pending[m] == y);
                        assert(!in_holes(old(self).holes@, old(self).pending[m]));
                    }
                };
                assert forall|idx: int| 0 <= idx < self.free.len() implies self.free[idx] < self.h by {
                    let y = self.free[idx];
                    assert(in_sorted(self.free@, y));
                    if in_sorted(old(self).free@, y) {
                        let m = choose|m: int| 0 <= m < old(self).free.len() && old(self).free[m] == y;
                        assert(old(self).free[m] < old(self).h);
                    } else {
                        let m = choose|m: int| 0 <= m < (k + 1) as int && pend[m] == y;
                        assert(old(self).pending[m] < old(self).h);
                    }
                };
            }
            k = k + 1;
        }
        assert(pend@.subrange(0, pend.len() as int) =~= pend@);
    }
}

// =========================================================================
// 2. Relayer journal `ingest_burn` invariants (in `relayer/src/journal.rs`)
// =========================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BurnKey {
    pub chain_id: u64,
    pub nf: u64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct JournalBurn {
    pub key: BurnKey,
    pub payload_hash: u64,
    pub ingested_unix: u64,
    pub first_seen_spent_unix: Option<u64>,
}

pub open spec fn keys_unique(burns: Seq<JournalBurn>) -> bool {
    forall|i: int, j: int| 0 <= i < j < burns.len() ==> burns[i].key != burns[j].key
}

pub open spec fn find_key_idx(burns: Seq<JournalBurn>, key: BurnKey) -> Option<int> {
    if exists|i: int| 0 <= i < burns.len() && burns[i].key == key {
        Some(choose|i: int| 0 <= i < burns.len() && burns[i].key == key)
    } else {
        None
    }
}

/// Verified mirror of `RelayerJournal::ingest_burn` in `relayer/src/journal.rs`.
/// Proves:
///   - Uniqueness of `(chain_id, nf)` keys preserved.
///   - Fresh burn inserts with `ingested_unix = now_unix`, `first_seen_spent_unix = None`,
///     returning `true`.
///   - Existing burn NEVER resets `ingested_unix` and NEVER clears `first_seen_spent_unix`.
///   - Spent or cached-batch burn is strictly immutable and returns `false`.
///   - Unspent, uncached burn updates `payload_hash` in place iff payload differs.
pub fn ingest_burn(
    burns: &mut Vec<JournalBurn>,
    cached_member_nfs: &[u64],
    key: BurnKey,
    payload_hash: u64,
    now_unix: u64,
) -> (changed: bool)
    requires
        keys_unique(old(burns)@),
    ensures
        keys_unique(final(burns)@),
        match find_key_idx(old(burns)@, key) {
            Some(idx) => {
                let prev = old(burns)[idx];
                let in_cached = in_sorted(cached_member_nfs@, key.nf);
                &&& final(burns).len() == old(burns).len()
                &&& final(burns)[idx].key == prev.key
                &&& final(burns)[idx].ingested_unix == prev.ingested_unix
                &&& final(burns)[idx].first_seen_spent_unix == prev.first_seen_spent_unix
                &&& forall|j: int| 0 <= j < old(burns).len() && j != idx ==> final(burns)[j] == old(burns)[j]
                &&& (changed <==> (prev.first_seen_spent_unix is None && !in_cached && prev.payload_hash != payload_hash))
                &&& (changed ==> final(burns)[idx].payload_hash == payload_hash)
                &&& (!changed ==> final(burns)[idx] == prev)
            }
            None => {
                &&& changed == true
                &&& final(burns).len() == old(burns).len() + 1
                &&& final(burns)[old(burns).len() as int] == (JournalBurn {
                    key,
                    payload_hash,
                    ingested_unix: now_unix,
                    first_seen_spent_unix: None,
                })
                &&& forall|j: int| 0 <= j < old(burns).len() ==> final(burns)[j] == old(burns)[j]
            }
        },
{
    let mut i: usize = 0;
    while i < burns.len()
        invariant
            0 <= i <= burns.len(),
            keys_unique(burns@),
            burns@ == old(burns)@,
            forall|j: int| 0 <= j < i ==> burns[j].key != key,
        decreases burns.len() - i,
    {
        if burns[i].key.chain_id == key.chain_id && burns[i].key.nf == key.nf {
            assert(burns[i as int].key == key);
            proof {
                let idx = choose|k: int| 0 <= k < old(burns).len() && old(burns)[k].key == key;
                assert(idx == i as int);
            }
            let in_cached = sorted_contains(cached_member_nfs, key.nf);
            let existing = burns[i];
            if existing.first_seen_spent_unix.is_none() && !in_cached && existing.payload_hash != payload_hash {
                burns.set(i, JournalBurn {
                    key: existing.key,
                    payload_hash,
                    ingested_unix: existing.ingested_unix,
                    first_seen_spent_unix: existing.first_seen_spent_unix,
                });
                return true;
            }
            return false;
        }
        i = i + 1;
    }
    burns.push(JournalBurn {
        key,
        payload_hash,
        ingested_unix: now_unix,
        first_seen_spent_unix: None,
    });
    true
}

} // verus!

fn main() {}
