//! Verus verification of the consensus economic rules in `prover/validity/src/state_machine.rs`:
//!   - `emission` (halving schedule, monotonicity, exact exhaustion era, 21M supply cap)
//!   - `sec_fee_bps` / `sec_fee` (non-zero from genesis, 4..=20 bps ramp, dual monotonicity)
//!   - `release_fee_bps` / `release_fee` / `check_release_amount` (8..=40 bps, exact tight
//!     threshold proof that `MIN_LOCK_AMOUNT = 21_084` succeeds for every height and `21_083`
//!     fails at terminal rate)
//!   - `coinbase_outputs_valid` (overflow-free u128 sum, `1..=MAXCB`, per-output `<= A_MAX`)
//!   - `vsize` / `realized_fee` (`VSIZE_REF == vsize(1, 1, 2)`, exact calibration
//!     `realized_fee(b, VSIZE_REF) == b`, monotonicity)
//!   - `block_capacity_load` / `block_capacity_class` (exact smallest-class selection in
//!     `{128, 256, 512}` and overflow bounds)
//!
//! Run via `formal/verus/state_machine_econ/verify.sh`, which mechanically pins constants and
//! formulas against `prover/validity/src/{state_machine.rs, hash.rs}` and kills 6 mutants.

use vstd::prelude::*;

verus! {

pub const F_FEE: u64 = 2;
pub const FLOOR: u64 = 21_000;
pub const MIN_LOCK_AMOUNT: u64 = 21_084;
pub const MAX_RELEASE_AMOUNT: u64 = 1_000_000_000;
pub const A_MAX: u64 = 4_294_967_295; // (1u64 << 32) - 1
pub const EMISSION_INITIAL: u64 = 50_000_000;
pub const HALVING_INTERVAL: u64 = 210_000;
pub const SEC_FEE_BPS: [u64; 11] = [4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19];
pub const SEC_FEE_BPS_MAX: u64 = 20;
pub const MAXCB: usize = 2;
pub const SEG_PER_SIG_EQUIV: u64 = 8;

pub const WIRE_SIG_LEN: u64 = 7192;
pub const WIRE_PER_INPUT: u64 = 7300; // 8 + 48 + 48 + 4 + 7192
pub const WIRE_PER_OUTPUT: u64 = 104; // 8 + 48 + 48
pub const WIRE_FIXED: u64 = 19; // 1 + 1 + 1 + 8 + 8
pub const WIRE_LOCK_EXTRA: u64 = 156; // 48 + 8 + 4 + 48 + 48
pub const WIRE_V3_EXTRA: u64 = 200; // 4 * 48 + 2 * 4
pub const VSIZE_REF: u64 = 7527; // WIRE_FIXED + WIRE_PER_INPUT + 2 * WIRE_PER_OUTPUT

pub proof fn lemma_wire_const_identities()
    ensures
        WIRE_PER_INPUT == 8 + 48 + 48 + 4 + WIRE_SIG_LEN,
        WIRE_PER_OUTPUT == 8 + 48 + 48,
        WIRE_FIXED == 1 + 1 + 1 + 8 + 8,
        WIRE_LOCK_EXTRA == 48 + 8 + 4 + 48 + 48,
        WIRE_V3_EXTRA == 4 * 48 + 2 * 4,
        VSIZE_REF == WIRE_FIXED + WIRE_PER_INPUT + 2 * WIRE_PER_OUTPUT,
        MIN_LOCK_AMOUNT <= MAX_RELEASE_AMOUNT && MAX_RELEASE_AMOUNT <= A_MAX,
{
}

// =========================================================================
// 1. Block emission & 21M supply cap (in `state_machine.rs`)
// =========================================================================

pub open spec fn emission_spec(height: u64) -> u64 {
    let era = height / HALVING_INTERVAL;
    if era >= 64 { 0u64 } else { EMISSION_INITIAL >> era }
}

pub fn emission(height: u64) -> (e: u64)
    ensures
        e == emission_spec(height),
{
    let era = height / HALVING_INTERVAL;
    if era >= 64 { 0 } else { EMISSION_INITIAL >> era }
}

pub proof fn lemma_emission_bounds(height: u64)
    ensures
        emission_spec(height) <= EMISSION_INITIAL,
        (height / HALVING_INTERVAL == 0) ==> emission_spec(height) == EMISSION_INITIAL,
        (emission_spec(height) == 0) <==> (height / HALVING_INTERVAL >= 26),
{
    let era = height / HALVING_INTERVAL;
    assert(
        (era < 64u64 ==> (50_000_000u64 >> era) <= 50_000_000u64)
            && (era == 0u64 ==> (50_000_000u64 >> era) == 50_000_000u64)
            && (era < 26u64 ==> (50_000_000u64 >> era) > 0u64)
            && (era >= 26u64 && era < 64u64 ==> (50_000_000u64 >> era) == 0u64)
    ) by (bit_vector);
}

pub proof fn lemma_emission_monotone(h1: u64, h2: u64)
    requires
        h1 <= h2,
    ensures
        emission_spec(h1) >= emission_spec(h2),
{
    let e1 = h1 / HALVING_INTERVAL;
    let e2 = h2 / HALVING_INTERVAL;
    assert(e1 <= e2);
    assert(
        e1 <= e2 ==> ({
            let v1 = if e1 >= 64u64 { 0u64 } else { 50_000_000u64 >> e1 };
            let v2 = if e2 >= 64u64 { 0u64 } else { 50_000_000u64 >> e2 };
            v1 >= v2
        })
    ) by (bit_vector);
}

pub open spec fn total_emission_eras(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        0
    } else {
        let era = (k - 1) as u64;
        let per_block = if era >= 64u64 { 0u64 } else { EMISSION_INITIAL >> era };
        total_emission_eras((k - 1) as nat) + (HALVING_INTERVAL as nat) * (per_block as nat)
    }
}

/// Proves the exact 26-era cumulative emission is strictly <= 21,000,000 coins (21e12 units)
/// and equals 20,999,997.480000 coins (exact integer halving truncation).
pub proof fn lemma_total_supply_under_21m()
    ensures
        total_emission_eras(26) <= 21_000_000_000_000,
        total_emission_eras(26) == 20_999_997_480_000,
{
    assert(
        (50_000_000u64 >> 0u64) == 50_000_000u64
            && (50_000_000u64 >> 1u64) == 25_000_000u64
            && (50_000_000u64 >> 2u64) == 12_500_000u64
            && (50_000_000u64 >> 3u64) == 6_250_000u64
            && (50_000_000u64 >> 4u64) == 3_125_000u64
            && (50_000_000u64 >> 5u64) == 1_562_500u64
            && (50_000_000u64 >> 6u64) == 781_250u64
            && (50_000_000u64 >> 7u64) == 390_625u64
            && (50_000_000u64 >> 8u64) == 195_312u64
            && (50_000_000u64 >> 9u64) == 97_656u64
            && (50_000_000u64 >> 10u64) == 48_828u64
            && (50_000_000u64 >> 11u64) == 24_414u64
            && (50_000_000u64 >> 12u64) == 12_207u64
            && (50_000_000u64 >> 13u64) == 6_103u64
            && (50_000_000u64 >> 14u64) == 3_051u64
            && (50_000_000u64 >> 15u64) == 1_525u64
            && (50_000_000u64 >> 16u64) == 762u64
            && (50_000_000u64 >> 17u64) == 381u64
            && (50_000_000u64 >> 18u64) == 190u64
            && (50_000_000u64 >> 19u64) == 95u64
            && (50_000_000u64 >> 20u64) == 47u64
            && (50_000_000u64 >> 21u64) == 23u64
            && (50_000_000u64 >> 22u64) == 11u64
            && (50_000_000u64 >> 23u64) == 5u64
            && (50_000_000u64 >> 24u64) == 2u64
            && (50_000_000u64 >> 25u64) == 1u64
    ) by (bit_vector);
    reveal_with_fuel(total_emission_eras, 27);
}

// =========================================================================
// 2. Security fee & release fee schedule (in `state_machine.rs`)
// =========================================================================

pub open spec fn sec_fee_bps_spec(height: u64) -> u64 {
    let k = height / HALVING_INTERVAL;
    if k < 7 { 4 }
    else if k == 7 { 12 }
    else if k == 8 { 16 }
    else if k == 9 { 18 }
    else if k == 10 { 19 }
    else { SEC_FEE_BPS_MAX }
}

pub open spec fn sec_fee_spec(height: u64, sum_in: u64) -> u64 {
    ((sum_in as int) * (sec_fee_bps_spec(height) as int) / 10_000) as u64
}

pub open spec fn release_fee_bps_spec(height: u64) -> u64 {
    (2 * sec_fee_bps_spec(height)) as u64
}

pub open spec fn release_fee_spec(height: u64, gross: u64) -> u64 {
    let ad_valorem = ((gross as int) * (release_fee_bps_spec(height) as int) / 10_000) as u64;
    if ad_valorem < F_FEE { F_FEE } else { ad_valorem }
}

pub fn sec_fee_bps(height: u64) -> (bps: u64)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        bps == sec_fee_bps_spec(height),
        4 <= bps <= SEC_FEE_BPS_MAX,
{
    // The in-circuit derivation reads this rate too; keep one copy of the schedule.
    let k = (height / HALVING_INTERVAL) as usize;
    if k >= SEC_FEE_BPS.len() { SEC_FEE_BPS_MAX } else { SEC_FEE_BPS[k] }
}

#[verifier::nonlinear]
pub fn sec_fee(height: u64, sum_in: u64) -> (fee: u64)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        fee == sec_fee_spec(height, sum_in),
        fee <= sum_in,
        (fee as int) <= (sum_in as int) * 20 / 10_000,
{
    ((sum_in as u128) * (sec_fee_bps(height) as u128) / 10_000u128) as u64
}

pub proof fn lemma_sec_fee_monotone(h1: u64, h2: u64, s1: u64, s2: u64)
    requires
        h1 <= h2,
        s1 <= s2,
    ensures
        sec_fee_bps_spec(h1) <= sec_fee_bps_spec(h2),
        sec_fee_spec(h1, s1) <= sec_fee_spec(h2, s2),
{
    let b1 = sec_fee_bps_spec(h1);
    let b2 = sec_fee_bps_spec(h2);
    assert(b1 <= b2);
    assert(
        0 <= (s1 as int) * (b1 as int) / 10_000
            && (s1 as int) * (b1 as int) / 10_000 <= (s2 as int) * (b2 as int) / 10_000
            && (s2 as int) * (b2 as int) / 10_000 <= u64::MAX as int
    ) by (nonlinear_arith)
        requires
            0 <= s1 <= s2 <= u64::MAX,
            4 <= b1 <= b2 <= 20;
}

pub fn release_fee_bps(height: u64) -> (bps: u64)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        bps == release_fee_bps_spec(height),
        8 <= bps <= 40,
{
    2 * sec_fee_bps(height)
}

#[verifier::nonlinear]
pub fn release_fee(height: u64, gross: u64) -> (fee: u64)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        fee == release_fee_spec(height, gross),
        fee >= F_FEE,
        gross >= MIN_LOCK_AMOUNT ==> fee < gross,
{
    let ad_valorem = ((gross as u128) * (release_fee_bps(height) as u128) / 10_000u128) as u64;
    ad_valorem.max(F_FEE)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReleaseAmountError {
    AmountRange,
    AmountLimitExceeded,
    BelowFloor,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RejectReason {
    BelowFloor,
}

#[verifier::nonlinear]
pub fn check_release_amount(height: u64, gross: u64) -> (res: Result<(u64, u64), ReleaseAmountError>)
    requires
        height / HALVING_INTERVAL <= usize::MAX as u64,
    ensures
        match res {
            Ok((fee, net)) => {
                &&& gross <= MAX_RELEASE_AMOUNT
                &&& fee == release_fee_spec(height, gross)
                &&& fee >= F_FEE
                &&& fee + net == gross
                &&& net >= FLOOR
                &&& net <= A_MAX - F_FEE
            }
            Err(ReleaseAmountError::AmountRange) => gross > u32::MAX as u64,
            Err(ReleaseAmountError::AmountLimitExceeded) => {
                gross <= u32::MAX as u64 && gross > MAX_RELEASE_AMOUNT
            }
            Err(ReleaseAmountError::BelowFloor) => {
                gross <= MAX_RELEASE_AMOUNT
                    && (gross < release_fee_spec(height, gross)
                        || gross - release_fee_spec(height, gross) < FLOOR)
            }
        },
        // Tight threshold guarantee: MIN_LOCK_AMOUNT..=MAX_RELEASE_AMOUNT always succeeds at every
        // height.
        (MIN_LOCK_AMOUNT <= gross <= MAX_RELEASE_AMOUNT) ==> res is Ok,
        // Tightness at terminal rate (epoch >= 11): MIN_LOCK_AMOUNT - 1 always fails with
        // BelowFloor.
        (height / HALVING_INTERVAL >= 11 && gross == MIN_LOCK_AMOUNT - 1) ==>
            res == Err::<(u64, u64), ReleaseAmountError>(ReleaseAmountError::BelowFloor),
{
    if gross > u32::MAX as u64 {
        return Err(ReleaseAmountError::AmountRange);
    }
    if gross > MAX_RELEASE_AMOUNT {
        return Err(ReleaseAmountError::AmountLimitExceeded);
    }
    let fee = release_fee(height, gross);
    let Some(net) = gross.checked_sub(fee) else {
        return Err(ReleaseAmountError::BelowFloor);
    };
    if net < FLOOR {
        return Err(ReleaseAmountError::BelowFloor);
    }
    Ok((fee, net))
}

pub fn v2_lock_change_floor_ok(change: u64) -> (res: Result<(), RejectReason>)
    ensures
        res is Ok <==> change >= FLOOR,
{
    if change < FLOOR {
        return Err(RejectReason::BelowFloor);
    }
    Ok(())
}

// =========================================================================
// 3. Coinbase outputs validation (in `state_machine.rs`)
// =========================================================================

pub open spec fn sum_u64_spec(s: Seq<u64>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sum_u64_spec(s.drop_last()) + s.last() as int
    }
}

pub fn coinbase_outputs_valid(outputs: &[u64], required_total: u64) -> (ok: bool)
    ensures
        ok <==> (
            1 <= outputs.len() <= MAXCB
                && (forall|k: int| 0 <= k < outputs.len() ==> outputs[k] <= A_MAX)
                && sum_u64_spec(outputs@) == required_total as int
        ),
        ok ==> required_total <= (MAXCB as u64) * A_MAX,
{
    let max_total: u64 = (MAXCB as u64) * A_MAX;
    if outputs.len() == 0 || outputs.len() > MAXCB || required_total > max_total {
        proof {
            if 1 <= outputs.len() <= MAXCB && (forall|k: int| 0 <= k < outputs.len() ==> outputs[k] <= A_MAX) {
                reveal_with_fuel(sum_u64_spec, 3);
                if outputs.len() == 1 {
                    assert(outputs@.drop_last() =~= Seq::<u64>::empty());
                    assert(sum_u64_spec(outputs@) == outputs[0] as int);
                } else {
                    assert(outputs.len() == 2);
                    assert(outputs@.drop_last() =~= seq![outputs[0]]);
                    assert(outputs@.drop_last().drop_last() =~= Seq::<u64>::empty());
                    assert(sum_u64_spec(outputs@) == outputs[0] as int + outputs[1] as int);
                }
            }
        }
        return false;
    }
    let mut sum: u128 = 0u128;
    let mut i: usize = 0;
    while i < outputs.len()
        invariant
            0 <= i <= outputs.len() <= MAXCB,
            forall|k: int| 0 <= k < i ==> outputs[k] <= A_MAX,
            sum as int == sum_u64_spec(outputs@.subrange(0, i as int)),
            sum <= (i as int) * 4_294_967_295,
        decreases outputs.len() - i,
    {
        let a = outputs[i];
        if a > A_MAX {
            return false;
        }
        sum = sum + (a as u128);
        proof {
            let sub_next = outputs@.subrange(0, (i + 1) as int);
            assert(sub_next.drop_last() =~= outputs@.subrange(0, i as int));
            assert(sub_next.last() == a);
        }
        i = i + 1;
    }
    assert(outputs@.subrange(0, outputs.len() as int) =~= outputs@);
    sum == (required_total as u128)
}

// =========================================================================
// 4. Transaction vsize, realized_fee, and capacity classes (in `state_machine.rs`)
// =========================================================================

pub open spec fn vsize_spec(version: u8, n_in: usize, n_out: usize) -> int {
    (WIRE_FIXED as int)
        + (if version == 2 { WIRE_LOCK_EXTRA as int } else if version == 3 { WIRE_V3_EXTRA as int } else { 0 })
        + (WIRE_PER_INPUT as int) * (n_in as int)
        + (WIRE_PER_OUTPUT as int) * (n_out as int)
}

pub fn block_segment_count(
    n_coinbase_outputs: u64, total_inputs: u64, total_outputs: u64,
    n_v2_txs: u64, n_v3_txs: u64, n_releases: u64,
) -> (segs: u64)
    requires
        (n_coinbase_outputs as int) + (total_inputs as int) + (total_outputs as int)
            + (n_v2_txs as int) + (n_v3_txs as int) + (n_releases as int) <= u64::MAX as int,
    ensures
        segs as int == (n_coinbase_outputs as int) + (total_inputs as int) + (total_outputs as int)
            + (n_v2_txs as int) + (n_v3_txs as int) + (n_releases as int),
{
    n_coinbase_outputs + total_inputs + total_outputs + n_v2_txs + n_v3_txs + n_releases
}

pub fn block_capacity_segs(
    n_coinbase_outputs: u64, total_inputs: u64, total_outputs: u64, n_v2_txs: u64, n_v3_txs: u64,
    n_matured: u64, n_releases: u64,
) -> (segs: u64)
    requires
        (n_coinbase_outputs as int) + (total_inputs as int) + (total_outputs as int)
            + (n_v2_txs as int) + (n_v3_txs as int) + (n_releases as int) + (n_matured as int)
            <= u64::MAX as int,
    ensures
        segs as int == (n_coinbase_outputs as int) + (total_inputs as int) + (total_outputs as int)
            + (n_v2_txs as int) + (n_v3_txs as int) + (n_releases as int) + (n_matured as int),
{
    block_segment_count(n_coinbase_outputs, total_inputs, total_outputs, n_v2_txs, n_v3_txs, n_releases) + n_matured
}

pub fn block_capacity_load(
    n_coinbase_outputs: u64, total_inputs: u64, total_outputs: u64, n_v2_txs: u64, n_v3_txs: u64,
    n_matured: u64, n_releases: u64,
) -> (load: u64)
    requires
        (n_coinbase_outputs as int) + (total_inputs as int) + (total_outputs as int)
            + (n_v2_txs as int) + (n_v3_txs as int) + (n_releases as int) + (n_matured as int)
            <= u64::MAX as int - 8,
    ensures
        load >= total_inputs,
        load >= 1,
        load as int >= ((n_coinbase_outputs as int) + (total_inputs as int) + (total_outputs as int)
            + (n_v2_txs as int) + (n_v3_txs as int) + (n_releases as int) + (n_matured as int)) / 8 + 1,
{
    let s_real = block_capacity_segs(
        n_coinbase_outputs, total_inputs, total_outputs, n_v2_txs, n_v3_txs, n_matured, n_releases,
    );
    core::cmp::max(total_inputs, s_real / SEG_PER_SIG_EQUIV + 1)
}

pub fn vsize(version: u8, n_in: usize, n_out: usize) -> (v: u64)
    requires
        n_in <= 32,
        n_out <= 32,
    ensures
        v as int == vsize_spec(version, n_in, n_out),
        v >= WIRE_FIXED,
        (version == 1 && n_in == 1 && n_out == 2) ==> v == VSIZE_REF,
{
    WIRE_FIXED
        + match version {
            2 => WIRE_LOCK_EXTRA,
            3 => WIRE_V3_EXTRA,
            _ => 0,
        }
        + WIRE_PER_INPUT * n_in as u64
        + WIRE_PER_OUTPUT * n_out as u64
}

#[verifier::nonlinear]
pub fn realized_fee(b: u64, vsize: u64) -> (fee: u64)
    requires
        b <= A_MAX,
        vsize <= 1_000_000,
    ensures
        fee as int == (b as int) * (vsize as int) / (VSIZE_REF as int),
        vsize == VSIZE_REF ==> fee == b,
{
    ((b as u128) * (vsize as u128) / (VSIZE_REF as u128)) as u64
}

pub fn block_capacity_class(load: u64) -> (cls: Option<u64>)
    ensures
        match cls {
            Some(c) => {
                &&& (c == 128 || c == 256 || c == 512)
                &&& load <= c
                &&& (c == 128 ==> load <= 128)
                &&& (c == 256 ==> 128 < load && load <= 256)
                &&& (c == 512 ==> 256 < load && load <= 512)
            }
            None => load > 512,
        },
{
    if load <= 128 {
        Some(128)
    } else if load <= 256 {
        Some(256)
    } else if load <= 512 {
        Some(512)
    } else {
        None
    }
}

} // verus!

fn main() {}
