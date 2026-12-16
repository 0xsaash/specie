//! Verus verification pilot for `prover/validity/src/state_machine.rs::base_fee_next`.
//!
//! Proves panic-freedom, overflow-freedom, and exact functional equivalence of the unmodified
//! executable Rust body of `base_fee_next` against:
//!   1. an independent mathematical specification matching `Specie.BaseFeeNext.baseFeeNext PP`
//!      (`formal/Specie/Machines/BaseFeeNextRelation.lean`), over the full `u64 x u64 x u64`
//!      domain;
//!   2. the signed-integer circuit expression `bfE` of `BaseFeeRows.lean::native_eq`
//!      (`formal/Specie/Block/BaseFeeRows.lean`) for all `b >= 2`; and
//!   3. boundary lemmas covering the payload/load tie, exact target, floor, ceiling, minimum step,
//!      and floor division rounding.
//!
//! Run via `formal/verus/base_fee/verify.sh`, which mechanically verifies that the constants and
//! function body below match `prover/validity/src/state_machine.rs` byte-for-byte before invoking
//! `verus --no-cheating`.

use vstd::prelude::*;

verus! {

// === BEGIN PINNED CONSTANTS FROM prover/validity/src/state_machine.rs ===
pub const F_FEE: u64 = 2;
pub const MAX_PAYLOAD: u64 = 33_488_896;
pub const TARGET_PAYLOAD: u64 = MAX_PAYLOAD / 2;
pub const BASE_FEE_MAX_CHANGE_DENOM: u64 = 8;
pub const BASE_FEE_GENESIS: u64 = F_FEE;
pub const BASE_FEE_MAX: u64 = 4_294_967_295;
pub const TOP_SIG_CLASS: u64 = 512;
pub const TARGET_LOAD: u64 = TOP_SIG_CLASS / 2;

proof fn lemma_const_identities()
    ensures
        ((1u64 << 32u64) - 1u64) == BASE_FEE_MAX,
{
    assert(((1u64 << 32u64) - 1u64) == 4_294_967_295u64) by (bit_vector);
}
// === END PINNED CONSTANTS ===

pub open spec fn spec_max_nat(a: nat, b: nat) -> nat {
    if a >= b { a } else { b }
}

pub open spec fn spec_min_nat(a: nat, b: nat) -> nat {
    if a <= b { a } else { b }
}

pub open spec fn spec_clamp_nat(x: nat, lo: nat, hi: nat) -> nat {
    spec_min_nat(spec_max_nat(x, lo), hi)
}

pub open spec fn spec_sub_nat(a: nat, b: nat) -> nat {
    if a >= b { (a - b) as nat } else { 0 }
}

/// Independent mathematical base-fee rule mirroring `Specie.BaseFeeNext.baseFeeNext PP`
/// (`formal/Specie/Machines/BaseFeeNextRelation.lean`), with canonical
/// `PP = <8, 16744448, 256, 2, 4294967295>`.
pub open spec fn spec_base_fee_next(b: nat, payload_len: nat, load: nat) -> nat {
    let t_payload: nat = 16_744_448;
    let t_load: nat = 256;
    let denom: nat = 8;
    let f_fee: nat = 2;
    let b_max: nat = 4_294_967_295;
    let sel = payload_len * t_load >= load * t_payload;
    let used: nat = if sel { payload_len } else { load };
    let tau: nat = if sel { t_payload } else { t_load };
    let raw: nat = if used == tau {
        b
    } else if used > tau {
        let diff: nat = (used - tau) as nat;
        let step: nat = spec_max_nat((b * diff) / (tau * denom), 1);
        b + step
    } else {
        let diff: nat = (tau - used) as nat;
        let step: nat = spec_max_nat((b * diff) / (tau * denom), 1);
        spec_sub_nat(b, step)
    };
    spec_clamp_nat(raw, f_fee, b_max)
}

/// Circuit integer expression `bfE` from `formal/Specie/Block/BaseFeeAlg.lean`.
pub open spec fn spec_bf_s(pl: int, ld: int) -> int {
    if pl >= 65_408 * ld { 1 } else { 0 }
}

pub open spec fn spec_bf_used(pl: int, ld: int) -> int {
    spec_bf_s(pl, ld) * pl + (1 - spec_bf_s(pl, ld)) * ld
}

pub open spec fn spec_bf_tau(pl: int, ld: int) -> int {
    spec_bf_s(pl, ld) * 16_744_448 + (1 - spec_bf_s(pl, ld)) * 256
}

pub open spec fn spec_bf_den(pl: int, ld: int) -> int {
    spec_bf_s(pl, ld) * 133_955_584 + (1 - spec_bf_s(pl, ld)) * 2048
}

pub open spec fn spec_bf_c82(pl: int, ld: int) -> int {
    if spec_bf_used(pl, ld) >= spec_bf_tau(pl, ld) { 1 } else { 0 }
}

pub open spec fn spec_bf_c83(pl: int, ld: int) -> int {
    if spec_bf_used(pl, ld) == spec_bf_tau(pl, ld) { 1 } else { 0 }
}

pub open spec fn spec_bf_c84(pl: int, ld: int) -> int {
    spec_bf_c82(pl, ld) * (1 - spec_bf_c83(pl, ld))
}

pub open spec fn spec_bf_delta(b: int, pl: int, ld: int) -> int {
    (b * ((2 * spec_bf_c82(pl, ld) - 1) * (spec_bf_used(pl, ld) - spec_bf_tau(pl, ld))))
        / spec_bf_den(pl, ld)
}

pub open spec fn spec_bf_c85(b: int, pl: int, ld: int) -> int {
    if spec_bf_delta(b, pl, ld) == 0 { 1 } else { 0 }
}

pub open spec fn spec_bf_e(b: int, pl: int, ld: int) -> int {
    b + (2 * spec_bf_c84(pl, ld) - 1) * spec_bf_delta(b, pl, ld)
        + spec_bf_c84(pl, ld) * spec_bf_c85(b, pl, ld)
        - (1 - spec_bf_c82(pl, ld)) * spec_bf_c85(b, pl, ld)
}

pub open spec fn spec_clamp_int(x: int, lo: int, hi: int) -> int {
    let m = if x >= lo { x } else { lo };
    if m <= hi { m } else { hi }
}

// === BEGIN PINNED EXEC BODY FROM prover/validity/src/state_machine.rs ===
#[verifier::nonlinear]
pub fn base_fee_next(b: u64, payload_len: u64, load: u64) -> (ret: u64)
    ensures
        ret as nat == spec_base_fee_next(b as nat, payload_len as nat, load as nat),
        F_FEE <= ret && ret <= BASE_FEE_MAX,
{
    let (used, tau): (u128, u128) = if (payload_len as u128) * (TARGET_LOAD as u128)
        >= (load as u128) * (TARGET_PAYLOAD as u128)
    {
        (payload_len as u128, TARGET_PAYLOAD as u128)
    } else {
        (load as u128, TARGET_LOAD as u128)
    };
    let d = BASE_FEE_MAX_CHANGE_DENOM as u128;
    let bb = b as u128;
    let next: u64 = if used == tau {
        b
    } else if used > tau {
        let delta = (bb * (used - tau) / (tau * d)).max(1);
        (bb + delta).min(BASE_FEE_MAX as u128) as u64
    } else {
        // The minimum step of 1 lets a fee below 8 still reach F_FEE through empty blocks.
        let delta = (bb * (tau - used) / (tau * d)).max(1);
        b.saturating_sub(delta as u64)
    };
    next.clamp(F_FEE, BASE_FEE_MAX)
}
// === END PINNED EXEC BODY ===

/// Proof that `spec_base_fee_next` agrees with the `BaseFeeRows.lean::native_eq` circuit
/// expression `min(max(bfE(b, pl, ld), 2), 4294967295)` for every `b >= 2`.
#[verifier::nonlinear]
pub proof fn lemma_agrees_with_lean_native_eq(b: nat, pl: nat, ld: nat)
    requires
        2 <= b,
    ensures
        spec_base_fee_next(b, pl, ld) as int
            == spec_clamp_int(spec_bf_e(b as int, pl as int, ld as int), 2, 4_294_967_295),
{
    let sel = pl * 256 >= ld * 16_744_448;
    assert(16_744_448 == 65_408 * 256);
    assert(sel <==> (pl as int >= 65_408 * (ld as int)));
    let used = spec_bf_used(pl as int, ld as int);
    let tau = spec_bf_tau(pl as int, ld as int);
    let den = spec_bf_den(pl as int, ld as int);
    assert(den == 8 * tau);
    if used == tau {
        assert(spec_bf_c82(pl as int, ld as int) == 1);
        assert(spec_bf_c83(pl as int, ld as int) == 1);
        assert(spec_bf_c84(pl as int, ld as int) == 0);
        assert(spec_bf_delta(b as int, pl as int, ld as int) == 0);
        assert(spec_bf_e(b as int, pl as int, ld as int) == b as int);
    } else if used > tau {
        assert(spec_bf_c82(pl as int, ld as int) == 1);
        assert(spec_bf_c83(pl as int, ld as int) == 0);
        assert(spec_bf_c84(pl as int, ld as int) == 1);
        let diff = used - tau;
        assert(spec_bf_delta(b as int, pl as int, ld as int) == ((b as int) * diff) / den);
        assert(((b as int) * diff) / den >= 0);
    } else {
        assert(spec_bf_c82(pl as int, ld as int) == 0);
        assert(spec_bf_c83(pl as int, ld as int) == 0);
        assert(spec_bf_c84(pl as int, ld as int) == 0);
        let diff = tau - used;
        let d = spec_bf_delta(b as int, pl as int, ld as int);
        assert(d == ((b as int) * diff) / den);
        assert(0 <= d && d < b as int);
    }
}

/// Payload/load tie invariance: when `payload_len * TARGET_LOAD == load * TARGET_PAYLOAD`,
/// `TARGET_PAYLOAD = 65_408 * TARGET_LOAD` cancels identically in integer floor division, so both
/// branches yield the exact same next base fee for every `b`.
#[verifier::nonlinear]
pub proof fn lemma_payload_load_tie(b: nat, pl: nat, ld: nat)
    requires
        pl * 256 == ld * 16_744_448,
    ensures
        spec_base_fee_next(b, pl, ld) == {
            let tau: nat = 16_744_448;
            let raw: nat = if pl == tau {
                b
            } else if pl > tau {
                b + spec_max_nat((b * ((pl - tau) as nat)) / (tau * 8), 1)
            } else {
                spec_sub_nat(b, spec_max_nat((b * ((tau - pl) as nat)) / (tau * 8), 1))
            };
            spec_clamp_nat(raw, 2, 4_294_967_295)
        },
        spec_base_fee_next(b, pl, ld) == {
            let tau: nat = 256;
            let raw: nat = if ld == tau {
                b
            } else if ld > tau {
                b + spec_max_nat((b * ((ld - tau) as nat)) / (tau * 8), 1)
            } else {
                spec_sub_nat(b, spec_max_nat((b * ((tau - ld) as nat)) / (tau * 8), 1))
            };
            spec_clamp_nat(raw, 2, 4_294_967_295)
        },
{
    assert(pl == 65_408 * ld);
    if ld > 256 {
        let diff: nat = (ld - 256) as nat;
        assert((b * (65_408 * diff)) / (65_408 * 2048) == (b * diff) / 2048);
    } else if ld < 256 {
        let diff: nat = (256 - ld) as nat;
        assert((b * (65_408 * diff)) / (65_408 * 2048) == (b * diff) / 2048);
    }
}

/// Exact target holds the fee (within [F_FEE, BASE_FEE_MAX]).
pub proof fn lemma_exact_target_holds(b: nat)
    requires
        2 <= b && b <= 4_294_967_295,
    ensures
        spec_base_fee_next(b, 16_744_448, 0) == b,
        spec_base_fee_next(b, 0, 256) == b,
{
}

/// Minimum step of 1: below target, any fee > F_FEE strictly decreases by at least 1,
/// and floor holds at F_FEE.
pub proof fn lemma_min_step_and_floor(b: nat)
    requires
        2 <= b && b <= 4_294_967_295,
    ensures
        b > 2 ==> spec_base_fee_next(b, 0, 0) <= b - 1,
        spec_base_fee_next(2, 0, 0) == 2,
        b < 4_294_967_295 ==> spec_base_fee_next(b, 16_744_449, 0) >= b + 1,
{
}

/// Ceiling clamp: at BASE_FEE_MAX, above-target blocks stay clamped to BASE_FEE_MAX.
pub proof fn lemma_ceiling_clamp(pl: nat, ld: nat)
    requires
        pl >= 16_744_448 || ld >= 256,
    ensures
        spec_base_fee_next(4_294_967_295, pl, ld) == 4_294_967_295,
{
}

/// Floor-division rounding: 1 unit below an exact multiple of `tau * 8` rounds down, not up.
pub proof fn lemma_floor_division_rounding()
    ensures
        spec_base_fee_next(2047, 0, 512) == 2047 + 255,
        spec_base_fee_next(2048, 0, 512) == 2048 + 256,
        spec_base_fee_next(2047, 0, 0) == 2047 - 255,
        spec_base_fee_next(2048, 0, 0) == 2048 - 256,
{
    assert(spec_base_fee_next(2047, 0, 512) == 2047 + 255) by (compute);
    assert(spec_base_fee_next(2048, 0, 512) == 2048 + 256) by (compute);
    assert(spec_base_fee_next(2047, 0, 0) == 2047 - 255) by (compute);
    assert(spec_base_fee_next(2048, 0, 0) == 2048 - 256) by (compute);
}

} // verus!

fn main() {}
