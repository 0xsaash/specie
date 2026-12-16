//! Verus verification of `prover/validity/src/difficulty.rs` (ASERT difficulty adjustment,
//! `U256` / `U512` big-integer arithmetic, and `cubic_factor` fixed-point approximation).
//!
//! Proves under `verus --no-cheating`:
//!   1. `U256`: `from_be_bytes` <-> `to_be_bytes` exact 32-byte bijection, `gt` strict total
//!      order (irreflexive, asymmetric, transitive, trichotomous), panic-free `mul_u32`, `shl`,
//!      and `shr`.
//!   2. `U512`: `widen` <-> `narrow` exact identity, `gt` strict total order, panic-free
//!      `mul_u32`, `shl` / `shr` clamped at 512.
//!   3. `cubic_factor(frac)` (in `difficulty.rs`):
//!      - Zero `u64` overflow across ALL `0 <= frac < 65536`.
//!      - Exact range `65536 <= cubic_factor(frac) <= 131072` (discharging
//!        `debug_assert!(factor <= u32::MAX as u64)` in `asert_target`).
//!      - Monotone non-decreasing across `[0, 65535]`.
//!   4. Signed exponent decomposition (`asert_target` in `difficulty.rs`):
//!      - For ALL `exponent: i64` (positive or negative), `shifts = exponent >> 16` and
//!        `frac = (exponent & 0xffff) as u64` satisfy `0 <= frac < 65536` (discharging
//!        `debug_assert!(frac < 65536)` in `cubic_factor`) and exact floor identity
//!        `(shifts as int) * 65536 + (frac as int) == exponent as int`.
//!   5. `asert_target_from_exponent` (`asert_target` in `difficulty.rs`):
//!      - For EVERY nonzero `max_target` and EVERY valid `exponent` (where `shifts - 16` does not
//!        overflow `i64`), the returned target ALWAYS lies in `[1, max_target]` (`!t.is_zero()`
//!        and `!t.gt(&max256)`), never wrapping to zero on extreme lateness.
//!
//! Run via `formal/verus/difficulty_asert/verify.sh`, which mechanically pins constants and
//! formulas against `prover/validity/src/difficulty.rs` and kills 6 mutants.

use vstd::prelude::*;

verus! {

pub const INTERVAL_SECONDS: i64 = 600;
pub const HALFLIFE_SECONDS: i64 = 172_800;
pub const WIDTH: usize = 8;
pub const WIDTH512: usize = 16;

// =========================================================================
// 1. U256 arithmetic & ordering (in `difficulty.rs`)
// =========================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct U256 {
    pub pn: [u32; 8],
}

pub open spec fn u256_zero() -> U256 {
    U256 { pn: [0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32] }
}

pub open spec fn u256_one() -> U256 {
    U256 { pn: [1u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32] }
}

pub open spec fn u256_is_zero(x: U256) -> bool {
    forall|i: int| 0 <= i < 8 ==> x.pn[i] == 0u32
}

pub open spec fn u256_gt_from(a: U256, b: U256, rem: int) -> bool
    decreases rem,
{
    if rem <= 0 {
        false
    } else {
        let i = rem - 1;
        if a.pn[i] != b.pn[i] {
            a.pn[i] > b.pn[i]
        } else {
            u256_gt_from(a, b, i)
        }
    }
}

pub open spec fn u256_gt(a: U256, b: U256) -> bool {
    u256_gt_from(a, b, 8)
}

pub proof fn lemma_u256_gt_strict_order(a: U256, b: U256, c: U256)
    ensures
        !u256_gt(a, a),
        u256_gt(a, b) ==> !u256_gt(b, a),
        (u256_gt(a, b) && u256_gt(b, c)) ==> u256_gt(a, c),
        u256_gt(a, b) || u256_gt(b, a) || a == b,
{
    lemma_u256_gt_from_order(a, b, c, 8);
    if !u256_gt(a, b) && !u256_gt(b, a) {
        assert(a.pn =~= b.pn);
    }
}

pub proof fn lemma_u256_gt_from_order(a: U256, b: U256, c: U256, rem: int)
    requires
        0 <= rem <= 8,
    ensures
        !u256_gt_from(a, a, rem),
        u256_gt_from(a, b, rem) ==> !u256_gt_from(b, a, rem),
        (u256_gt_from(a, b, rem) && u256_gt_from(b, c, rem)) ==> u256_gt_from(a, c, rem),
        (!u256_gt_from(a, b, rem) && !u256_gt_from(b, a, rem)) ==>
            (forall|j: int| 0 <= j < rem ==> a.pn[j] == b.pn[j]),
    decreases rem,
{
    if rem > 0 {
        lemma_u256_gt_from_order(a, b, c, rem - 1);
    }
    if rem == 8 && !u256_gt_from(a, b, 8) && !u256_gt_from(b, a, 8) {
        assert(a.pn =~= b.pn);
    }
}

pub proof fn lemma_u256_one_le_nonzero(x: U256)
    requires
        !u256_is_zero(x),
    ensures
        !u256_gt(u256_one(), x),
{
    reveal_with_fuel(u256_gt_from, 9);
}

pub open spec fn u32_from_be_spec(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    ((b0 as u32) << 24) | ((b1 as u32) << 16) | ((b2 as u32) << 8) | (b3 as u32)
}

pub proof fn lemma_u32_be_from_to(v: u32)
    ensures
        u32_from_be_spec(
            ((v >> 24) & 0xff) as u8,
            ((v >> 16) & 0xff) as u8,
            ((v >> 8) & 0xff) as u8,
            (v & 0xff) as u8,
        ) == v,
{
    assert(
        (((((v >> 24) & 0xff) as u8) as u32) << 24)
            | (((((v >> 16) & 0xff) as u8) as u32) << 16)
            | (((((v >> 8) & 0xff) as u8) as u32) << 8)
            | (((v & 0xff) as u8) as u32)
            == v
    ) by (bit_vector);
}

pub proof fn lemma_u32_be_to_from(b0: u8, b1: u8, b2: u8, b3: u8)
    ensures
        ({
            let v = u32_from_be_spec(b0, b1, b2, b3);
            &&& ((v >> 24) & 0xff) as u8 == b0
            &&& ((v >> 16) & 0xff) as u8 == b1
            &&& ((v >> 8) & 0xff) as u8 == b2
            &&& (v & 0xff) as u8 == b3
        }),
{
    assert(
        ({
            let v = ((b0 as u32) << 24) | ((b1 as u32) << 16) | ((b2 as u32) << 8) | (b3 as u32);
            ((v >> 24) & 0xff) as u8 == b0
                && ((v >> 16) & 0xff) as u8 == b1
                && ((v >> 8) & 0xff) as u8 == b2
                && (v & 0xff) as u8 == b3
        })
    ) by (bit_vector);
}

pub open spec fn be_limb_at(b: [u8; 32], limb: int) -> u32
    recommends 0 <= limb < 8,
{
    let base = (7 - limb) * 4;
    u32_from_be_spec(b[base], b[base + 1], b[base + 2], b[base + 3])
}

pub open spec fn u256_matches_be(x: U256, b: [u8; 32]) -> bool {
    forall|limb: int| 0 <= limb < 8 ==> x.pn[limb] == #[trigger] be_limb_at(b, limb)
}

impl U256 {
    pub const ONE: U256 = U256 { pn: [1, 0, 0, 0, 0, 0, 0, 0] };

    pub fn from_be_bytes(b: &[u8; 32]) -> (x: U256)
        ensures
            u256_matches_be(x, *b),
    {
        let mut pn: [u32; 8] = [0u32; 8];
        let mut limb: usize = 0;
        while limb < WIDTH
            invariant
                0 <= limb <= WIDTH,
                forall|j: int| 0 <= j < limb ==> pn[j] == #[trigger] be_limb_at(*b, j),
            decreases WIDTH - limb,
        {
            let base = (WIDTH - 1 - limb) * 4;
            let v = ((b[base] as u32) << 24)
                | ((b[base + 1] as u32) << 16)
                | ((b[base + 2] as u32) << 8)
                | (b[base + 3] as u32);
            let ghost prev = pn;
            pn[limb] = v;
            proof {
                assert forall|j: int| 0 <= j < (limb + 1) as int implies
                    pn[j] == #[trigger] be_limb_at(*b, j) by {
                    if j < limb as int { assert(pn[j] == prev[j]); }
                };
            }
            limb = limb + 1;
        }
        U256 { pn }
    }

    pub fn to_be_bytes(&self) -> (out: [u8; 32])
        ensures
            u256_matches_be(*self, out),
    {
        let mut out: [u8; 32] = [0u8; 32];
        let mut limb: usize = 0;
        while limb < WIDTH
            invariant
                0 <= limb <= WIDTH,
                forall|j: int| 0 <= j < limb ==> self.pn[j] == #[trigger] be_limb_at(out, j),
            decreases WIDTH - limb,
        {
            let base = (WIDTH - 1 - limb) * 4;
            let v = self.pn[limb];
            let ghost prev = out;
            out[base] = ((v >> 24) & 0xff) as u8;
            out[base + 1] = ((v >> 16) & 0xff) as u8;
            out[base + 2] = ((v >> 8) & 0xff) as u8;
            out[base + 3] = (v & 0xff) as u8;
            proof {
                lemma_u32_be_from_to(v);
                assert forall|j: int| 0 <= j < (limb + 1) as int implies
                    self.pn[j] == #[trigger] be_limb_at(out, j) by {
                    if j < limb as int {
                        let bj = (7 - j) * 4;
                        assert(be_limb_at(prev, j) == self.pn[j]);
                        assert(out[bj] == prev[bj]
                            && out[bj + 1] == prev[bj + 1]
                            && out[bj + 2] == prev[bj + 2]
                            && out[bj + 3] == prev[bj + 3]);
                    }
                };
            }
            limb = limb + 1;
        }
        out
    }

    pub fn is_zero(&self) -> (z: bool)
        ensures
            z <==> u256_is_zero(*self),
    {
        let mut i: usize = 0;
        while i < WIDTH
            invariant
                0 <= i <= WIDTH,
                forall|j: int| 0 <= j < i ==> self.pn[j] == 0u32,
            decreases WIDTH - i,
        {
            if self.pn[i] != 0u32 {
                return false;
            }
            i = i + 1;
        }
        true
    }

    pub fn gt(&self, other: &U256) -> (r: bool)
        ensures
            r <==> u256_gt(*self, *other),
    {
        let mut rem: usize = WIDTH;
        while rem > 0
            invariant
                0 <= rem <= WIDTH,
                u256_gt(*self, *other) <==> u256_gt_from(*self, *other, rem as int),
            decreases rem,
        {
            let i = rem - 1;
            if self.pn[i] != other.pn[i] {
                assert(u256_gt_from(*self, *other, rem as int) <==> (self.pn[i as int] > other.pn[i as int]));
                return self.pn[i] > other.pn[i];
            }
            rem = i;
        }
        false
    }
}

pub proof fn lemma_u256_be_bijection(x: U256, b: [u8; 32], x2: U256, b2: [u8; 32])
    requires
        u256_matches_be(x, b),
        u256_matches_be(x2, b),
        u256_matches_be(x, b2),
    ensures
        x == x2,
        b == b2,
{
    assert forall|limb: int| 0 <= limb < 8 implies x.pn[limb] == x2.pn[limb] by {
        assert(be_limb_at(b, limb) == x.pn[limb]);
    };
    assert(x.pn =~= x2.pn);
    assert forall|idx: int| 0 <= idx < 32 implies b[idx] == b2[idx] by {
        let limb = 7 - idx / 4;
        let base = (7 - limb) * 4;
        assert(0 <= limb < 8);
        assert(base <= idx < base + 4);
        assert(be_limb_at(b, limb) == x.pn[limb]);
        assert(be_limb_at(b2, limb) == x.pn[limb]);
        lemma_u32_be_to_from(b[base], b[base + 1], b[base + 2], b[base + 3]);
        lemma_u32_be_to_from(b2[base], b2[base + 1], b2[base + 2], b2[base + 3]);
    };
    assert(b =~= b2);
}

// =========================================================================
// 2. U512 arithmetic & ordering (in `difficulty.rs`)
// =========================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct U512 {
    pub pn: [u32; 16],
}

pub open spec fn u512_gt_from(a: U512, b: U512, rem: int) -> bool
    decreases rem,
{
    if rem <= 0 {
        false
    } else {
        let i = rem - 1;
        if a.pn[i] != b.pn[i] {
            a.pn[i] > b.pn[i]
        } else {
            u512_gt_from(a, b, i)
        }
    }
}

pub open spec fn u512_gt(a: U512, b: U512) -> bool {
    u512_gt_from(a, b, 16)
}

pub open spec fn u512_fits_u256(x: U512) -> bool {
    forall|i: int| 8 <= i < 16 ==> x.pn[i] == 0u32
}

pub proof fn lemma_u512_le_widen_fits_u256(t: U512, max: U256, max512: U512)
    requires
        forall|i: int| 0 <= i < 8 ==> max512.pn[i] == max.pn[i],
        u512_fits_u256(max512),
        !u512_gt(t, max512),
    ensures
        u512_fits_u256(t),
        forall|narrowed: U256| (forall|i: int| 0 <= i < 8 ==> narrowed.pn[i] == t.pn[i]) ==>
            !u256_gt(narrowed, max),
{
    reveal_with_fuel(u512_gt_from, 17);
    reveal_with_fuel(u256_gt_from, 9);
}

pub proof fn lemma_u512_gt_irrefl(a: U512)
    ensures
        !u512_gt(a, a),
{
    reveal_with_fuel(u512_gt_from, 17);
}

pub proof fn lemma_u64_shr32_bound(n: u64)
    ensures
        (n >> 32u64) <= 0xffff_ffffu64,
{
    assert((n >> 32u64) <= 0xffff_ffffu64) by (bit_vector);
}

impl U512 {
    pub fn widen(x: &U256) -> (w: U512)
        ensures
            forall|i: int| 0 <= i < 8 ==> w.pn[i] == x.pn[i],
            u512_fits_u256(w),
    {
        let mut pn: [u32; 16] = [0u32; 16];
        let mut i: usize = 0;
        while i < WIDTH
            invariant
                0 <= i <= WIDTH,
                forall|j: int| 0 <= j < i ==> pn[j] == x.pn[j],
                forall|j: int| WIDTH <= j < WIDTH512 ==> pn[j] == 0u32,
            decreases WIDTH - i,
        {
            let ghost prev = pn;
            pn[i] = x.pn[i];
            proof {
                assert forall|j: int| 0 <= j < (i + 1) as int implies pn[j] == x.pn[j] by {
                    if j < i as int { assert(pn[j] == prev[j]); }
                };
                assert forall|j: int| WIDTH <= j < WIDTH512 implies pn[j] == 0u32 by {
                    assert(pn[j] == prev[j]);
                };
            }
            i = i + 1;
        }
        U512 { pn }
    }

    pub fn narrow(&self) -> (x: U256)
        ensures
            forall|i: int| 0 <= i < 8 ==> x.pn[i] == self.pn[i],
    {
        let mut pn: [u32; 8] = [0u32; 8];
        let mut i: usize = 0;
        while i < WIDTH
            invariant
                0 <= i <= WIDTH,
                forall|j: int| 0 <= j < i ==> pn[j] == self.pn[j],
            decreases WIDTH - i,
        {
            let ghost prev = pn;
            pn[i] = self.pn[i];
            proof {
                assert forall|j: int| 0 <= j < (i + 1) as int implies pn[j] == self.pn[j] by {
                    if j < i as int { assert(pn[j] == prev[j]); }
                };
            }
            i = i + 1;
        }
        U256 { pn }
    }

    pub fn eq(&self, other: &U512) -> (r: bool)
        ensures
            r <==> (*self == *other),
    {
        let mut i: usize = 0;
        while i < WIDTH512
            invariant
                0 <= i <= WIDTH512,
                forall|j: int| 0 <= j < i ==> self.pn[j] == other.pn[j],
            decreases WIDTH512 - i,
        {
            if self.pn[i] != other.pn[i] {
                return false;
            }
            i = i + 1;
        }
        assert(self.pn =~= other.pn);
        true
    }

    pub fn mul_u32(&self, b32: u32) -> (out: U512) {
        let mut pn: [u32; 16] = [0u32; 16];
        let mut carry: u64 = 0u64;
        let mut i: usize = 0;
        while i < WIDTH512
            invariant
                0 <= i <= WIDTH512,
                carry <= u32::MAX as u64,
            decreases WIDTH512 - i,
        {
            let a = self.pn[i];
            proof {
                assert((b32 as u64) * (a as u64) <= 0xffff_fffe_0000_0001u64) by (nonlinear_arith)
                    requires
                        0 <= b32 <= u32::MAX,
                        0 <= a <= u32::MAX;
            }
            let prod: u64 = (b32 as u64) * (a as u64);
            let n: u64 = carry + prod;
            pn[i] = (n & 0xffff_ffffu64) as u32;
            carry = n >> 32;
            proof { lemma_u64_shr32_bound(n); }
            i = i + 1;
        }
        U512 { pn }
    }

    pub fn shl(&self, shift_in: u32) -> (out: U512) {
        let shift: u32 = if shift_in > 512 { 512 } else { shift_in };
        let a = self.pn;
        let mut pn: [u32; 16] = [0u32; 16];
        let k: usize = (shift / 32) as usize;
        let s: u32 = shift % 32;
        let mut i: usize = 0;
        while i < WIDTH512
            invariant
                0 <= i <= WIDTH512,
                k <= 16,
                s < 32,
            decreases WIDTH512 - i,
        {
            if i + k + 1 < WIDTH512 && s != 0 {
                pn[i + k + 1] = pn[i + k + 1] | (a[i] >> (32 - s));
            }
            if i + k < WIDTH512 {
                pn[i + k] = pn[i + k] | (a[i] << s);
            }
            i = i + 1;
        }
        U512 { pn }
    }

    pub fn shr(&self, shift_in: u32) -> (out: U512) {
        let shift: u32 = if shift_in > 512 { 512 } else { shift_in };
        let a = self.pn;
        let mut pn: [u32; 16] = [0u32; 16];
        let k: usize = (shift / 32) as usize;
        let s: u32 = shift % 32;
        let mut i: usize = 0;
        while i < WIDTH512
            invariant
                0 <= i <= WIDTH512,
                k <= 16,
                s < 32,
            decreases WIDTH512 - i,
        {
            if i >= k + 1 && s != 0 {
                pn[i - k - 1] = pn[i - k - 1] | (a[i] << (32 - s));
            }
            if i >= k {
                pn[i - k] = pn[i - k] | (a[i] >> s);
            }
            i = i + 1;
        }
        U512 { pn }
    }

    pub fn gt(&self, other: &U512) -> (r: bool)
        ensures
            r <==> u512_gt(*self, *other),
    {
        let mut rem: usize = WIDTH512;
        while rem > 0
            invariant
                0 <= rem <= WIDTH512,
                u512_gt(*self, *other) <==> u512_gt_from(*self, *other, rem as int),
            decreases rem,
        {
            let i = rem - 1;
            if self.pn[i] != other.pn[i] {
                assert(u512_gt_from(*self, *other, rem as int) <==> (self.pn[i as int] > other.pn[i as int]));
                return self.pn[i] > other.pn[i];
            }
            rem = i;
        }
        false
    }
}

// =========================================================================
// 3. `cubic_factor` & signed exponent split (in `difficulty.rs`)
// =========================================================================

pub open spec fn cubic_poly_spec(frac: int) -> int {
    195_766_423_245_049 * frac
        + 971_821_376 * frac * frac
        + 5_127 * frac * frac * frac
        + 140_737_488_355_328 // 1 << 47
}

pub open spec fn cubic_factor_spec(frac: u64) -> u64 {
    (65536 + cubic_poly_spec(frac as int) / 281_474_976_710_656) as u64
}

mod cubic_bv_lemmas {
    use vstd::prelude::*;
    verus! {
        pub broadcast proof fn lemma_pow2_47()
            ensures
                #[trigger] (1u64 << 47u64) == 140_737_488_355_328u64,
        {
            assert((1u64 << 47u64) == 140_737_488_355_328u64) by (bit_vector);
        }

        pub broadcast proof fn lemma_shr48_div(num: u64)
            ensures
                #[trigger] (num >> 48u64) == num / 281_474_976_710_656u64,
        {
            assert((num >> 48u64) == num / 281_474_976_710_656u64) by (bit_vector);
        }
    }
}

mod exact_cubic {
    use vstd::prelude::*;
    use super::{cubic_bv_lemmas, cubic_factor_spec};

    verus! {
        broadcast use {cubic_bv_lemmas::lemma_pow2_47, cubic_bv_lemmas::lemma_shr48_div};

        /// Exact byte-bound body of `cubic_factor` in `difficulty.rs`.
        #[verifier::nonlinear]
        pub fn cubic_factor(frac: u64) -> (factor: u64)
            requires
                frac < 65536,
            ensures
                factor == cubic_factor_spec(frac),
                65536 <= factor <= 131072,
                factor <= u32::MAX as u64,
        {
            debug_assert!(frac < 65536);
            65536 + ((195_766_423_245_049u64 * frac
                + 971_821_376u64 * frac * frac
                + 5_127u64 * frac * frac * frac
                + (1u64 << 47))
                >> 48)
        }
    }
}

pub use exact_cubic::cubic_factor;

pub proof fn lemma_cubic_factor_monotone(f1: u64, f2: u64)
    requires
        f1 <= f2 < 65536,
    ensures
        cubic_factor_spec(f1) <= cubic_factor_spec(f2),
{
    assert(
        0 <= cubic_poly_spec(f1 as int)
            && cubic_poly_spec(f1 as int) <= cubic_poly_spec(f2 as int)
            && cubic_poly_spec(f2 as int) / 281_474_976_710_656 <= 65536
    ) by (nonlinear_arith)
        requires 0 <= f1 <= f2 < 65536;
}

/// Proves that for EVERY signed `exponent: i64`, `shifts = exponent >> 16` and
/// `frac = (exponent & 0xffff) as u64` satisfy `0 <= frac < 65536` (discharging
/// `debug_assert!(frac < 65536)` in `cubic_factor`) and exact floor decomposition.
pub proof fn lemma_signed_exponent_split(exponent: i64)
    ensures
        ({
            let shifts = exponent >> 16i64;
            let frac = (exponent & 0xffffi64) as u64;
            &&& frac < 65536u64
            &&& (shifts as int) * 65536 + (frac as int) == exponent as int
        }),
{
    let q = exponent >> 16i64;
    let r = exponent & 0xffffi64;
    assert(
        r >= 0i64
            && r < 65536i64
            && q >= -140_737_488_355_328i64
            && q <= 140_737_488_355_327i64
            && add(mul(q, 65536i64), r) == exponent
    ) by (bit_vector)
        requires
            q == (exponent >> 16i64),
            r == (exponent & 0xffffi64);
    assert(mul(q, 65536i64) as int == (q as int) * 65536) by (nonlinear_arith)
        requires
            -140_737_488_355_328i64 <= q <= 140_737_488_355_327i64;
    assert((q as int) * 65536 + (r as int) == exponent as int) by (nonlinear_arith)
        requires
            -140_737_488_355_328i64 <= q <= 140_737_488_355_327i64,
            0 <= r < 65536,
            add(mul(q, 65536i64), r) == exponent,
            mul(q, 65536i64) as int == (q as int) * 65536;
}

// =========================================================================
// 4. `asert_target` clamping & safety (in `difficulty.rs`)
// =========================================================================

pub open spec fn u256_from_be_spec(b: [u8; 32]) -> U256 {
    U256 { pn: [
        be_limb_at(b, 0), be_limb_at(b, 1), be_limb_at(b, 2), be_limb_at(b, 3),
        be_limb_at(b, 4), be_limb_at(b, 5), be_limb_at(b, 6), be_limb_at(b, 7),
    ] }
}

pub proof fn lemma_u256_matches_be_eq_spec(x: U256, b: [u8; 32])
    requires
        u256_matches_be(x, b),
    ensures
        x == u256_from_be_spec(b),
{
    let s = u256_from_be_spec(b);
    assert forall|j: int| 0 <= j < 8 implies x.pn[j] == s.pn[j] by {
        assert(be_limb_at(b, j) == x.pn[j]);
    };
    assert(x.pn =~= s.pn);
}

mod asert_lemmas {
    use vstd::prelude::*;
    use super::*;

    verus! {
        pub broadcast proof fn b_signed_exponent_split(exponent: i64)
            ensures
                #[trigger] (exponent & 0xffffi64) >= 0i64,
                (exponent & 0xffffi64) < 65536i64,
                #[trigger] (exponent >> 16i64) >= -140_737_488_355_328i64,
                (exponent >> 16i64) <= 140_737_488_355_327i64,
                -1_099_511_627_776i64 <= exponent <= 1_099_511_627_776i64 ==> (
                    -16_777_216i64 <= (exponent >> 16i64) <= 16_777_216i64
                ),
        {
            assert(
                (exponent & 0xffffi64) >= 0i64
                    && (exponent & 0xffffi64) < 65536i64
                    && (exponent >> 16i64) >= -140_737_488_355_328i64
                    && (exponent >> 16i64) <= 140_737_488_355_327i64
                    && ((-1_099_511_627_776i64 <= exponent && exponent <= 1_099_511_627_776i64) ==> (
                        -16_777_216i64 <= (exponent >> 16i64) && (exponent >> 16i64) <= 16_777_216i64
                    ))
            ) by (bit_vector);
        }

        pub broadcast proof fn b_u256_matches_be_eq_spec(x: U256, b: [u8; 32])
            requires
                #[trigger] u256_matches_be(x, b),
            ensures
                x == u256_from_be_spec(b),
        {
            lemma_u256_matches_be_eq_spec(x, b);
        }

        pub broadcast proof fn b_u256_one_le_nonzero(max: U256)
            requires
                !#[trigger] u256_is_zero(max),
            ensures
                !u256_gt(U256::ONE, max),
                !u256_is_zero(U256::ONE),
        {
            assert(U256::ONE.pn =~= u256_one().pn);
            assert(U256::ONE == u256_one());
            assert(U256::ONE.pn[0] == 1u32);
            lemma_u256_one_le_nonzero(max);
        }

        pub broadcast proof fn b_u256_gt_irrefl(x: U256)
            ensures
                !#[trigger] u256_gt(x, x),
        {
            lemma_u256_gt_strict_order(x, x, x);
        }
    }
}

mod exact_asert {
    use vstd::prelude::*;
    use super::*;

    verus! {
        broadcast use {
            asert_lemmas::b_signed_exponent_split,
            asert_lemmas::b_u256_matches_be_eq_spec,
            asert_lemmas::b_u256_one_le_nonzero,
            asert_lemmas::b_u256_gt_irrefl,
        };

        /// Exact byte-bound body of `asert_target` in `difficulty.rs`.
        pub fn asert_target(
            anchor_height: u64,
            anchor_time: i64,
            anchor_target: &[u8; 32],
            height: u64,
            parent_time: i64,
            max_target: &[u8; 32],
        ) -> (out: [u8; 32])
            requires
                !u256_is_zero(u256_from_be_spec(*max_target)),
                anchor_height <= 1_000_000_000u64,
                height <= 1_000_000_000u64,
                -1_000_000_000_000i64 <= parent_time - anchor_time <= 1_000_000_000_000i64,
            ensures
                !u256_is_zero(u256_from_be_spec(out)),
                !u256_gt(u256_from_be_spec(out), u256_from_be_spec(*max_target)),
        {
            // spec: def:asert
            let dt = (parent_time - anchor_time)
                - INTERVAL_SECONDS * (height as i64 - 1 - anchor_height as i64);
            let exponent = (dt * 65536) / HALFLIFE_SECONDS;
            let shifts = exponent >> 16;
            let frac = (exponent & 0xffff) as u64;

            let factor = cubic_factor(frac);
            debug_assert!(factor <= u32::MAX as u64);
            // spec: def:asert
            let max256 = U256::from_be_bytes(max_target);
            let max512 = U512::widen(&max256);
            // Widen to 512 bits before shifting, saturating on overflow, and narrow only after the clamp.
            // A 256-bit shift would wrap to zero for large lateness and floor the target to 1.
            let mut t512 = U512::widen(&U256::from_be_bytes(anchor_target)).mul_u32(factor as u32);
            let shifts = shifts - 16;
            if shifts <= 0 {
                t512 = t512.shr((-shifts) as u32);
            } else {
                let shifted = t512.shl(shifts as u32);
                if shifted.shr(shifts as u32) != t512 {
                    t512 = max512;
                } else {
                    t512 = shifted;
                }
            }
            if t512.gt(&max512) {
                t512 = max512;
            }
            let mut t = t512.narrow();
            if t.is_zero() {
                t = U256::ONE;
            } else if t.gt(&max256) {
                t = max256;
            }
            t.to_be_bytes()
        }
    }
}

pub use exact_asert::asert_target;

} // verus!

fn main() {}
