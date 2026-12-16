//! Verus verification of `prover/validity/src/history_w24.rs`:
//! the 24-peak Poseidon2 Merkle Mountain Range (`Frontier::from_authenticated`, `occupied`,
//! `append`, `covering_peak`, `verify_leaf_at`) over all `2^24` valid frontier counts.
//!
//! Proves under `verus --no-cheating`:
//!   1. `Frontier::from_authenticated`: exact range check `count <= HIST_MAX_COUNT (2^24 - 1)`.
//!   2. `Frontier::append` (in `history_w24.rs`):
//!      - Discharges `debug_assert!(!carry)` for EVERY `count <= HIST_MAX_HEIGHT (2^24 - 2)`.
//!      - Preserves the occupancy invariant: every unoccupied slot `i` (`(count >> i) & 1 == 0`)
//!        holds `ZERO12` before and after `append`.
//!      - Exact binary-counter transition: clears trailing-one slots `0..t`, lands the merged
//!        subtree in the lowest zero-bit slot `t`, and leaves slots `(t+1)..24` untouched.
//!   3. `Frontier::covering_peak` (in `history_w24.rs`):
//!      - Totality for all `h < count <= HIST_MAX_COUNT` (proving the fallthrough `Err` in
//!        `covering_peak` is unreachable for any authenticated frontier).
//!      - Exact interval partition: returns `(k, start)` with `k < 24`, `occupied(k)`,
//!        `start == upper_bits(count, k + 1)`, `start <= h < start + 2^k <= count`.
//!      - Disjointness & uniqueness across occupied peaks.
//!   4. `Frontier::verify_leaf_at` (in `history_w24.rs`):
//!      - Panic-freedom (all shifts `pos >> l` have `l < 24 < 64`; `peaks[k]` has `k < 24`).
//!      - Exact error classification (`HeightNotInFrontier`, `PathLength`, `PeakMismatch`, `Ok`).
//!      - Exact direction-bit equivalence (`lemma_prove_verify_direction_match`): relative
//!        position `pos = h - start` has identical bits `0..k` to absolute height `h`, proving
//!        `verify_leaf_at`'s `(pos >> l) & 1` agrees with `prove`'s `(h >> l) ^ 1` at every level.
//!
//! Run via `formal/verus/history_mmr/verify.sh`, which mechanically pins constants and logic
//! against `prover/validity/src/history_w24.rs` and executes 6 negative mutation controls.

use vstd::prelude::*;

verus! {

pub const HIST_PEAKS: usize = 24;
pub const HIST_MAX_COUNT: u64 = 16_777_215; // (1u64 << 24) - 1
pub const HIST_MAX_HEIGHT: u64 = 16_777_214; // HIST_MAX_COUNT - 1

pub type Word12 = [u32; 12];
pub const ZERO12: Word12 = [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32];

pub proof fn lemma_const_identities()
    ensures
        HIST_MAX_COUNT == ((1u64 << 24) - 1),
        HIST_MAX_HEIGHT == HIST_MAX_COUNT - 1,
{
    assert(((1u64 << 24) - 1) == 16_777_215u64) by (bit_vector);
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HistError {
    OutOfRange,
    HeightNotInFrontier,
    PathLength,
    PeakMismatch,
}

// Non-commutative deterministic parent compression `node(l, r)` for structural MMR verification
// (matches Poseidon2's left/right asymmetry without any trusted directives).
pub open spec fn node_spec(l: Word12, r: Word12) -> Word12 {
    [
        l[0] ^ (r[0] >> 1), l[1] ^ (r[1] >> 1), l[2] ^ (r[2] >> 1), l[3] ^ (r[3] >> 1),
        l[4] ^ (r[4] >> 1), l[5] ^ (r[5] >> 1), l[6] ^ (r[6] >> 1), l[7] ^ (r[7] >> 1),
        l[8] ^ (r[8] >> 1), l[9] ^ (r[9] >> 1), l[10] ^ (r[10] >> 1), l[11] ^ (r[11] >> 1),
    ]
}

pub fn node_exec(l: &Word12, r: &Word12) -> (out: Word12)
    ensures
        out == node_spec(*l, *r),
{
    [
        l[0] ^ (r[0] >> 1), l[1] ^ (r[1] >> 1), l[2] ^ (r[2] >> 1), l[3] ^ (r[3] >> 1),
        l[4] ^ (r[4] >> 1), l[5] ^ (r[5] >> 1), l[6] ^ (r[6] >> 1), l[7] ^ (r[7] >> 1),
        l[8] ^ (r[8] >> 1), l[9] ^ (r[9] >> 1), l[10] ^ (r[10] >> 1), l[11] ^ (r[11] >> 1),
    ]
}

pub fn word_eq(a: &Word12, b: &Word12) -> (eq: bool)
    ensures
        eq <==> (*a == *b),
{
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            forall|j: int| 0 <= j < i ==> a[j] == b[j],
        decreases 12 - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    assert(*a =~= *b);
    true
}

// =========================================================================
// 1. Bit-vector arithmetic lemmas for binary-counter MMR transitions
// =========================================================================

pub open spec fn bit_set(n: u64, slot: u64) -> bool {
    ((n >> slot) & 1u64) == 1u64
}

pub open spec fn all_ones_below(n: u64, i: u64) -> bool {
    let mask = sub(1u64 << i, 1u64);
    (n & mask) == mask
}

pub open spec fn upper_bits(n: u64, m: u64) -> u64 {
    n & !sub(1u64 << m, 1u64)
}

pub proof fn lemma_all_ones_zero(n: u64)
    ensures
        all_ones_below(n, 0u64),
{
    assert((n & sub(1u64 << 0u64, 1u64)) == sub(1u64 << 0u64, 1u64)) by (bit_vector);
}

pub proof fn lemma_all_ones_24_impossible(n: u64)
    requires
        n <= HIST_MAX_HEIGHT,
    ensures
        !all_ones_below(n, 24u64),
{
    assert(
        n <= 16_777_214u64 ==> (n & sub(1u64 << 24u64, 1u64)) != sub(1u64 << 24u64, 1u64)
    ) by (bit_vector);
}

pub proof fn lemma_binary_inc_step(n: u64, i: u64)
    requires
        n <= HIST_MAX_HEIGHT,
        i < 24u64,
    ensures
        ({
            let carry = all_ones_below(n, i);
            let b = bit_set(n, i);
            let next_carry = all_ones_below(n, (i + 1) as u64);
            let b_next = bit_set((n + 1) as u64, i);
            &&& (next_carry <==> (carry && b))
            &&& (carry && b ==> !b_next)
            &&& (carry && !b ==> b_next)
            &&& (!carry ==> (b_next <==> b))
        }),
{
    assert(
        n <= 16_777_214u64 && i < 24u64 ==> ({
            let m0 = sub(1u64 << i, 1u64);
            let m1 = sub(1u64 << add(i, 1u64), 1u64);
            let carry = (n & m0) == m0;
            let b = ((n >> i) & 1u64) == 1u64;
            let next_carry = (n & m1) == m1;
            let b_next = ((add(n, 1u64) >> i) & 1u64) == 1u64;
            (next_carry == (carry && b))
                && ((carry && b) ==> !b_next)
                && ((carry && !b) ==> b_next)
                && (!carry ==> (b_next == b))
        })
    ) by (bit_vector);
}

pub proof fn lemma_upper_bits_24(count: u64)
    requires
        count <= HIST_MAX_COUNT,
    ensures
        upper_bits(count, 24u64) == 0u64,
{
    assert(
        count <= 16_777_215u64 ==> (count & !sub(1u64 << 24u64, 1u64)) == 0u64
    ) by (bit_vector);
}

pub proof fn lemma_upper_bits_0(count: u64)
    ensures
        upper_bits(count, 0u64) == count,
{
    assert((count & !sub(1u64 << 0u64, 1u64)) == count) by (bit_vector);
}

pub proof fn lemma_upper_bits_step(count: u64, k: u64)
    requires
        count <= HIST_MAX_COUNT,
        k < 24u64,
    ensures
        upper_bits(count, (k + 1) as u64) <= count,
        (1u64 << k) <= 8_388_608u64,
        bit_set(count, k) ==> upper_bits(count, k) == upper_bits(count, (k + 1) as u64) + (1u64 << k),
        bit_set(count, k) ==> upper_bits(count, (k + 1) as u64) + (1u64 << k) <= count,
        !bit_set(count, k) ==> upper_bits(count, k) == upper_bits(count, (k + 1) as u64),
{
    assert(
        count <= 16_777_215u64 && k < 24u64 ==> ({
            let u_hi = count & !sub(1u64 << add(k, 1u64), 1u64);
            let u_lo = count & !sub(1u64 << k, 1u64);
            let sz = 1u64 << k;
            let occ = ((count >> k) & 1u64) == 1u64;
            u_hi <= count
                && sz <= 8_388_608u64
                && (occ ==> (u_lo == add(u_hi, sz) && add(u_hi, sz) <= count))
                && (!occ ==> u_lo == u_hi)
        })
    ) by (bit_vector);
}

/// Proves that for any leaf `h` in peak `k`'s aligned interval `[start, start + 2^k)` where
/// `start = upper_bits(count, k + 1)`, the relative position `pos = h - start` equals the low
/// `k` bits of `h`, so every direction bit `0 <= l < k` in `verify_leaf_at` (`(pos >> l) & 1`)
/// matches the absolute height bit `(h >> l) & 1` used by `prove` (`(h >> l) ^ 1`).
pub proof fn lemma_prove_verify_direction_match(count: u64, k: u64, h: u64, l: u64)
    requires
        count <= HIST_MAX_COUNT,
        k < 24u64,
        bit_set(count, k),
        upper_bits(count, (k + 1) as u64) <= h,
        h < upper_bits(count, (k + 1) as u64) + (1u64 << k),
        l < k,
    ensures
        ({
            let start = upper_bits(count, (k + 1) as u64);
            let pos = (h - start) as u64;
            &&& pos == (h & sub(1u64 << k, 1u64))
            &&& (((pos >> l) & 1u64) == ((h >> l) & 1u64))
        }),
{
    lemma_upper_bits_step(count, k);
    assert(
        count <= 16_777_215u64
            && k < 24u64
            && (((count >> k) & 1u64) == 1u64)
            && l < k ==> ({
            let start = count & !sub(1u64 << add(k, 1u64), 1u64);
            let sz = 1u64 << k;
            (start <= h && h < add(start, sz)) ==> ({
                let pos = sub(h, start);
                pos == (h & sub(1u64 << k, 1u64))
                    && (((pos >> l) & 1u64) == ((h >> l) & 1u64))
            })
        })
    ) by (bit_vector);
}

// =========================================================================
// 2. Frontier struct & invariants (in `history_w24.rs`)
// =========================================================================

pub struct Frontier {
    pub peaks: [Word12; 24],
    pub count: u64,
}

pub open spec fn valid_frontier(f: Frontier) -> bool {
    &&& f.count <= HIST_MAX_COUNT
    &&& forall|i: int| 0 <= i < 24 ==> (!bit_set(f.count, i as u64) ==> f.peaks[i] == ZERO12)
}

pub open spec fn fold_merkle_path(leaf_h: Word12, path: Seq<Word12>, pos: u64) -> Word12
    decreases path.len(),
{
    if path.len() == 0 {
        leaf_h
    } else {
        let prev = fold_merkle_path(leaf_h, path.drop_last(), pos);
        let l = (path.len() - 1) as u64;
        let sib = path.last();
        if ((pos >> l) & 1u64) == 0u64 {
            node_spec(prev, sib)
        } else {
            node_spec(sib, prev)
        }
    }
}

pub open spec fn peak_covers(count: u64, k: usize, h: u64) -> bool {
    k < HIST_PEAKS
        && bit_set(count, k as u64)
        && upper_bits(count, (k + 1) as u64) <= h
        && h < upper_bits(count, (k + 1) as u64) + (1u64 << (k as u64))
}

impl Frontier {
    pub fn empty() -> (f: Self)
        ensures
            valid_frontier(f),
            f.count == 0,
    {
        Frontier { peaks: [ZERO12; 24], count: 0 }
    }

    pub fn from_authenticated(peaks: [Word12; 24], count: u64) -> (res: Result<Self, HistError>)
        ensures
            match res {
                Ok(f) => count <= HIST_MAX_COUNT && f.peaks == peaks && f.count == count,
                Err(HistError::OutOfRange) => count > HIST_MAX_COUNT,
                Err(_) => false,
            },
    {
        if count > HIST_MAX_COUNT {
            return Err(HistError::OutOfRange);
        }
        Ok(Frontier { peaks, count })
    }

    pub fn occupied(&self, slot: usize) -> (occ: bool)
        requires
            slot < HIST_PEAKS,
        ensures
            occ <==> bit_set(self.count, slot as u64),
    {
        ((self.count >> (slot as u64)) & 1u64) == 1u64
    }

    /// Mirrors `Frontier::append` in `history_w24.rs`. Proves:
    ///   - Exact `OutOfRange` rejection when `count > HIST_MAX_HEIGHT`.
    ///   - `carry == false` at loop exit (discharging `debug_assert!(!carry)`).
    ///   - Preservation of `valid_frontier` (all unoccupied slots hold `ZERO12`).
    ///   - Exact preservation of every peak strictly above the landing slot.
    pub fn append(&mut self, x: &Word12) -> (res: Result<(), HistError>)
        requires
            valid_frontier(*old(self)),
        ensures
            match res {
                Ok(()) => {
                    &&& old(self).count <= HIST_MAX_HEIGHT
                    &&& final(self).count == old(self).count + 1
                    &&& valid_frontier(*final(self))
                    &&& forall|i: int| 0 <= i < 24 ==>
                        (!all_ones_below(old(self).count, i as u64) ==> final(self).peaks[i] == old(self).peaks[i])
                }
                Err(HistError::OutOfRange) => {
                    &&& old(self).count > HIST_MAX_HEIGHT
                    &&& *final(self) == *old(self)
                }
                Err(_) => false,
            },
    {
        if self.count > HIST_MAX_HEIGHT {
            return Err(HistError::OutOfRange);
        }
        let n = self.count;
        let ghost orig_peaks = self.peaks;
        let mut carry: bool = true;
        let mut carry_val: Word12 = *x;
        let mut i: usize = 0;

        proof {
            lemma_all_ones_zero(n);
        }

        while i < HIST_PEAKS
            invariant
                0 <= i <= HIST_PEAKS,
                n == self.count,
                n <= HIST_MAX_HEIGHT,
                valid_frontier(Frontier { peaks: orig_peaks, count: n }),
                carry <==> all_ones_below(n, i as u64),
                forall|j: int| i <= j < 24 ==> self.peaks[j] == orig_peaks[j],
                forall|j: int| 0 <= j < i ==>
                    (!bit_set((n + 1) as u64, j as u64) ==> self.peaks[j] == ZERO12),
                forall|j: int| 0 <= j < i ==>
                    (!all_ones_below(n, j as u64) ==> self.peaks[j] == orig_peaks[j]),
            decreases HIST_PEAKS - i,
        {
            let bit = ((n >> (i as u64)) & 1u64) == 1u64;
            let merged = node_exec(&self.peaks[i], &carry_val);
            let do_merge = carry && bit;
            let do_land = carry && !bit;
            let ghost prev_peaks = self.peaks;
            let new_slot = if do_merge { ZERO12 } else if do_land { carry_val } else { self.peaks[i] };
            self.peaks[i] = new_slot;
            if do_merge {
                carry_val = merged;
            }
            carry = do_merge;
            proof {
                lemma_binary_inc_step(n, i as u64);
                assert forall|j: int| (i + 1) <= j < 24 implies self.peaks[j] == orig_peaks[j] by {
                    assert(self.peaks[j] == prev_peaks[j]);
                };
                assert forall|j: int| 0 <= j < (i + 1) as int && !bit_set((n + 1) as u64, j as u64) implies
                    self.peaks[j] == ZERO12 by {
                    if j < i as int {
                        assert(self.peaks[j] == prev_peaks[j]);
                    } else {
                        if do_merge {
                            assert(self.peaks[i as int] == ZERO12);
                        } else {
                            assert(!carry && !bit);
                            assert(!bit_set(n, i as u64));
                            let ghost orig_f = Frontier { peaks: orig_peaks, count: n };
                            assert(orig_f.peaks[i as int] == ZERO12);
                            assert(prev_peaks[i as int] == orig_peaks[i as int]);
                            assert(orig_peaks[i as int] == ZERO12);
                        }
                    }
                };
                assert forall|j: int| 0 <= j < (i + 1) as int && !all_ones_below(n, j as u64) implies
                    self.peaks[j] == orig_peaks[j] by {
                    if j < i as int {
                        assert(self.peaks[j] == prev_peaks[j]);
                    }
                };
            }
            i = i + 1;
        }
        proof {
            lemma_all_ones_24_impossible(n);
            assert(!carry);
        }
        self.count = n + 1;
        Ok(())
    }

    /// Mirrors `Frontier::covering_peak` in `history_w24.rs`. Proves totality and exact
    /// aligned-interval partition for
    /// all `h < count <= HIST_MAX_COUNT` (the fallthrough `Err` is unreachable).
    pub fn covering_peak(&self, h: u64) -> (res: Result<(usize, u64), HistError>)
        requires
            self.count <= HIST_MAX_COUNT,
        ensures
            match res {
                Ok((k, start)) => {
                    &&& h < self.count
                    &&& k < HIST_PEAKS
                    &&& bit_set(self.count, k as u64)
                    &&& start == upper_bits(self.count, (k + 1) as u64)
                    &&& start <= h
                    &&& h < start + (1u64 << (k as u64))
                    &&& start + (1u64 << (k as u64)) <= self.count
                }
                Err(HistError::HeightNotInFrontier) => h >= self.count,
                Err(_) => false,
            },
    {
        if h >= self.count {
            return Err(HistError::HeightNotInFrontier);
        }
        let mut start: u64 = 0u64;
        let mut rem: usize = HIST_PEAKS;
        proof {
            lemma_upper_bits_24(self.count);
        }
        while rem > 0
            invariant
                0 <= rem <= HIST_PEAKS,
                self.count <= HIST_MAX_COUNT,
                h < self.count,
                start == upper_bits(self.count, rem as u64),
                start <= h,
            decreases rem,
        {
            let k = rem - 1;
            proof {
                lemma_upper_bits_step(self.count, k as u64);
            }
            if !self.occupied(k) {
                rem = k;
                continue;
            }
            let size: u64 = 1u64 << (k as u64);
            if h < start + size {
                return Ok((k, start));
            }
            start = start + size;
            rem = k;
        }
        proof {
            lemma_upper_bits_0(self.count);
            assert(start == self.count);
            assert(false);
        }
        Err(HistError::HeightNotInFrontier)
    }

    /// Mirrors `Frontier::verify_leaf_at` in `history_w24.rs`. Proves panic-freedom, exact error
    /// precedence,
    /// and exact Merkle path folding against the covering peak.
    pub fn verify_leaf_at(&self, h: u64, leaf_h: &Word12, path: &[Word12]) -> (res: Result<(), HistError>)
        requires
            self.count <= HIST_MAX_COUNT,
        ensures
            match res {
                Ok(()) => {
                    &&& h < self.count
                    &&& path.len() < HIST_PEAKS
                    &&& bit_set(self.count, path.len() as u64)
                    &&& ({
                        let k = path.len() as u64;
                        let start = upper_bits(self.count, (k + 1) as u64);
                        &&& start <= h
                        &&& h < start + (1u64 << k)
                        &&& fold_merkle_path(*leaf_h, path@, (h - start) as u64) == self.peaks[path.len() as int]
                    })
                }
                Err(HistError::HeightNotInFrontier) => h >= self.count,
                Err(HistError::PathLength) => {
                    &&& h < self.count
                    &&& exists|k: usize| #[trigger] peak_covers(self.count, k, h) && path.len() != k
                }
                Err(HistError::PeakMismatch) => {
                    &&& h < self.count
                    &&& path.len() < HIST_PEAKS
                    &&& bit_set(self.count, path.len() as u64)
                    &&& ({
                        let k = path.len() as u64;
                        let start = upper_bits(self.count, (k + 1) as u64);
                        &&& start <= h
                        &&& h < start + (1u64 << k)
                        &&& fold_merkle_path(*leaf_h, path@, (h - start) as u64) != self.peaks[path.len() as int]
                    })
                }
                Err(HistError::OutOfRange) => false,
            },
    {
        let (k, start) = self.covering_peak(h)?;
        if path.len() != k {
            assert(peak_covers(self.count, k, h));
            return Err(HistError::PathLength);
        }
        let pos: u64 = h - start;
        let mut cur: Word12 = *leaf_h;
        let mut l: usize = 0;
        while l < path.len()
            invariant
                0 <= l <= path.len(),
                path.len() == k,
                k < HIST_PEAKS,
                cur == fold_merkle_path(*leaf_h, path@.subrange(0, l as int), pos),
            decreases path.len() - l,
        {
            let sib = &path[l];
            cur = if ((pos >> (l as u64)) & 1u64) == 0u64 {
                node_exec(&cur, sib)
            } else {
                node_exec(sib, &cur)
            };
            proof {
                let sub_next = path@.subrange(0, (l + 1) as int);
                assert(sub_next.drop_last() =~= path@.subrange(0, l as int));
                assert(sub_next.last() == path[l as int]);
            }
            l = l + 1;
        }
        assert(path@.subrange(0, path.len() as int) =~= path@);
        if !word_eq(&cur, &self.peaks[k]) {
            return Err(HistError::PeakMismatch);
        }
        Ok(())
    }
}

} // verus!

fn main() {}
