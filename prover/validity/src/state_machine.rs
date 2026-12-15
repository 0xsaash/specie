//! Rust reference for the consensus fee model, capacity classes, and reject registries.
//! Holds the economic constants, the base fee and security fee rules, the transaction size
//! (vsize) schedule, and the append-only REJECT_REASONS / BLOCK_REJECTS registries.
//! Test-only and not deployed: the C++ engine is the single consensus implementation, and this
//! independent mirror exists as the differential reference it is cross-checked against.
//! It is never on the proving path; the prover proves a transition rather than validating one.
//! Per transaction, fee = sum(in) - sum(out) splits into a burned congestion fee
//! (base_fee * vsize / VSIZE_REF) and a security fee paid to the coinbase, so coinbase value is
//! emission(height) + sum(sec_fee) + sum of release fees. Amounts use 6 decimals: 1 coin = 1e6 units.



/// Minimum transaction fee in units (1 coin = 1e6 units).
pub const F_FEE: u64 = 2;
/// Minimum non-coinbase output amount; single-output transactions are exempt.
pub const FLOOR: u64 = 21_000;
/// Smallest lock whose net still meets FLOOR at the terminal 40 bps release-fee rate.
pub const MIN_LOCK_AMOUNT: u64 = 21_084;
/// Gross cap on one bridge release (1,000 coins).
pub const MAX_RELEASE_AMOUNT: u64 = 1_000_000_000;
const _: () = assert!(MIN_LOCK_AMOUNT <= MAX_RELEASE_AMOUNT && MAX_RELEASE_AMOUNT <= crate::hash::A_MAX);
const _: () = {
    let r = 2 * SEC_FEE_BPS_MAX as u128;
    let fee_at_min = ((MIN_LOCK_AMOUNT as u128) * r / 10_000u128) as u64;
    let fee_at_min = if fee_at_min < F_FEE { F_FEE } else { fee_at_min };
    assert!(MIN_LOCK_AMOUNT - fee_at_min >= FLOOR);
    let below = MIN_LOCK_AMOUNT - 1;
    let fee_below = ((below as u128) * r / 10_000u128) as u64;
    let fee_below = if fee_below < F_FEE { F_FEE } else { fee_below };
    assert!(below - fee_below < FLOOR);
};
const _: () = assert!(MAX_RELEASE_AMOUNT < 1u64 << 32);

/// Initial block emission in units (50 coins); halves every HALVING_INTERVAL blocks.
pub const EMISSION_INITIAL: u64 = 50_000_000;
/// Number of blocks between emission halvings.
pub const HALVING_INTERVAL: u64 = 210_000;
/// Aggregation lag: a release at height <= AGG_LAG has no covering aggregate and is rejected.
pub const AGG_LAG: u64 = 6;

/// Block emission at `height`: the initial emission right-shifted by the halving era.
pub fn emission(height: u64) -> u64 {
    let era = height / HALVING_INTERVAL;
    if era >= 64 { 0 } else { EMISSION_INITIAL >> era }
}


/// Trace segments that cost the same rows as one signature.
pub const SEG_PER_SIG_EQUIV: u64 = 8;

/// Block capacity classes in signature-equivalent load; changing them is a consensus change.
pub const SIG_CLASSES: [u64; 3] = [128, 256, 512];

/// Largest capacity class; the per-block proving-load bound.
pub const TOP_SIG_CLASS: u64 = SIG_CLASSES[SIG_CLASSES.len() - 1];

// spec: def:capclass
/// Segment count: coinbase outputs, inputs, outputs, v2 txs, v3 txs, and releases.
pub fn block_segment_count(
    n_coinbase_outputs: u64, total_inputs: u64, total_outputs: u64,
    n_v2_txs: u64, n_v3_txs: u64, n_releases: u64,
) -> u64 {
    n_coinbase_outputs + total_inputs + total_outputs + n_v2_txs + n_v3_txs + n_releases
}

// spec: def:capclass
/// Block load in signature equivalents: the larger of the input count and ceil(segments / 8).
pub fn block_load(
    n_coinbase_outputs: u64, total_inputs: u64, total_outputs: u64,
    n_v2_txs: u64, n_v3_txs: u64, n_releases: u64,
) -> u64 {
    let segs = block_segment_count(n_coinbase_outputs, total_inputs, total_outputs, n_v2_txs, n_v3_txs, n_releases);
    core::cmp::max(total_inputs, segs.div_ceil(SEG_PER_SIG_EQUIV))
}

// spec: def:capclass
/// Real segment count for capacity: producer segments plus matured inserts and releases.
pub fn block_capacity_segs(
    n_coinbase_outputs: u64, total_inputs: u64, total_outputs: u64, n_v2_txs: u64, n_v3_txs: u64,
    n_matured: u64, n_releases: u64,
) -> u64 {
    block_segment_count(n_coinbase_outputs, total_inputs, total_outputs, n_v2_txs, n_v3_txs, n_releases) + n_matured
}

// spec: def:capclass
/// Capacity load in signature-equivalents that selects the proving class.
pub fn block_capacity_load(
    n_coinbase_outputs: u64, total_inputs: u64, total_outputs: u64, n_v2_txs: u64, n_v3_txs: u64,
    n_matured: u64, n_releases: u64,
) -> u64 {
    let s_real = block_capacity_segs(
        n_coinbase_outputs, total_inputs, total_outputs, n_v2_txs, n_v3_txs, n_matured, n_releases,
    );
    core::cmp::max(total_inputs, s_real / SEG_PER_SIG_EQUIV + 1)
}

// spec: def:capclass
/// Smallest capacity class that fits `load`, or None if it exceeds the top class.
pub fn block_capacity_class(load: u64) -> Option<u64> {
    SIG_CLASSES.iter().copied().find(|&c| c >= load)
}

// spec: rule:basefee, rule:secfee, rule:validtx

/// Block payload size cap in bytes (32 MiB minus 64 KiB).
pub const MAX_PAYLOAD: u64 = 33_488_896;
/// Byte-occupancy target for base-fee steering.
pub const TARGET_PAYLOAD: u64 = MAX_PAYLOAD / 2;
/// Per-block base-fee step cap denominator: at most 1/8 per block.
pub const BASE_FEE_MAX_CHANGE_DENOM: u64 = 8;
/// Genesis and floor per-vbyte base fee.
pub const BASE_FEE_GENESIS: u64 = F_FEE;
// Equals the circuit's 32-bit base-fee width, so every node-accepted header is provable.
/// Consensus ceiling of the base fee, equal to the circuit's 32-bit fee representation.
pub const BASE_FEE_MAX: u64 = (1 << 32) - 1;

/// Base-fee steering target in signature-equivalent load.
pub const TARGET_LOAD: u64 = TOP_SIG_CLASS / 2;

// spec: rule:basefee
/// Next base fee from parent fee, payload bytes and load, clamped to [F_FEE, BASE_FEE_MAX].
pub fn base_fee_next(b: u64, payload_len: u64, load: u64) -> u64 {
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

/// Security-fee rate in basis points per halving epoch.
pub const SEC_FEE_BPS: [u64; 11] = [4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19];
/// Security-fee rate for epochs past the table.
pub const SEC_FEE_BPS_MAX: u64 = 20;

// spec: rule:secfee
/// Security fee: floor(rate_bps * gross input value / 10^4), paid to the coinbase.
pub fn sec_fee(height: u64, sum_in: u64) -> u64 {
    ((sum_in as u128) * (sec_fee_bps(height) as u128) / 10_000u128) as u64
}

/// Security-fee rate in basis points in force at `height`.
pub fn sec_fee_bps(height: u64) -> u64 {
    // The in-circuit derivation reads this rate too; keep one copy of the schedule.
    let k = (height / HALVING_INTERVAL) as usize;
    if k >= SEC_FEE_BPS.len() { SEC_FEE_BPS_MAX } else { SEC_FEE_BPS[k] }
}

/// Release-fee rate in basis points at height: twice the security-fee rate.
pub fn release_fee_bps(height: u64) -> u64 {
    2 * sec_fee_bps(height)
}

// spec: def:release
/// Protocol fee paid to coinbase for one release: max(F_FEE, floor of rate times gross).
pub fn release_fee(height: u64, gross: u64) -> u64 {
    let ad_valorem = ((gross as u128) * (release_fee_bps(height) as u128) / 10_000u128) as u64;
    ad_valorem.max(F_FEE)
}

/// Why a release gross fails the amount check: range, cap, or net below FLOOR.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleaseAmountError {
    AmountRange,
    AmountLimitExceeded,
    BelowFloor,
}

/// Checks range, cap, and net-vs-FLOOR; Ok is (fee, net).
pub fn check_release_amount(height: u64, gross: u64) -> Result<(u64, u64), ReleaseAmountError> {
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

/// Net minted amount if the gross passes the amount check.
pub fn release_net(height: u64, gross: u64) -> Option<u64> {
    check_release_amount(height, gross).ok().map(|(_, net)| net)
}

// spec: rule:coinbase
pub fn coinbase_outputs_valid(outputs: &[u64], required_total: u64) -> bool {
    let max_total = (MAXCB as u64) * crate::hash::A_MAX;
    if outputs.is_empty() || outputs.len() > MAXCB || required_total > max_total {
        return false;
    }
    if outputs.iter().any(|&a| a > crate::hash::A_MAX) {
        return false;
    }
    let sum: u128 = outputs.iter().map(|&a| a as u128).sum();
    sum == required_total as u128
}

pub fn v2_lock_change_floor_ok(change: u64) -> Result<(), RejectReason> {
    if change < FLOOR {
        return Err(RejectReason::BelowFloor);
    }
    Ok(())
}

// spec: rule:validtx
/// Wire length of one XMSS signature; it feeds the fee model through vsize.
pub const WIRE_SIG_LEN: u64 = 7192;
/// Wire bytes per transaction input.
pub const WIRE_PER_INPUT: u64 = 8 + 48 + 48 + 4 + WIRE_SIG_LEN;
/// Wire bytes per transaction output.
pub const WIRE_PER_OUTPUT: u64 = 8 + 48 + 48;
/// Fixed wire bytes: version, counts, fee_max and expiry_height.
pub const WIRE_FIXED: u64 = 1 + 1 + 1 + 8 + 8;
/// Extra wire bytes carried by a version-2 bridge lock transaction.
pub const WIRE_LOCK_EXTRA: u64 = 48 + 8 + 4 + 48 + 48;
/// Extra wire bytes of a version-3 bridge registration (a fixed 200-byte parameter blob).
pub const WIRE_V3_EXTRA: u64 = 4 * 48 + 2 * 4;

/// Canonical serialized byte length of a transaction of the given shape.
pub fn vsize(version: u8, n_in: usize, n_out: usize) -> u64 {
    WIRE_FIXED
        + match version {
            2 => WIRE_LOCK_EXTRA,
            3 => WIRE_V3_EXTRA,
            _ => 0,
        }
        + WIRE_PER_INPUT * n_in as u64
        + WIRE_PER_OUTPUT * n_out as u64
}

/// Per-vbyte fee unit: vsize of the 1-input, 2-output reference transaction.
pub const VSIZE_REF: u64 = WIRE_FIXED + WIRE_PER_INPUT + 2 * WIRE_PER_OUTPUT;

/// Fixed framing bytes of the canonical producer body.
pub const BODY_FRAMING_BYTES: u64 = 8 + 1 + 4;
/// Wire bytes per coinbase output in the producer body.
pub const COINBASE_OUTPUT_VBYTES: u64 = 8 + 48;
/// Payload bytes per bridge release statement, excluding the count prefix and witness.
pub const RELEASE_VBYTES: u64 = 48 + 8 + 48 + 48;

// spec: rule:basefee
/// Byte-occupancy metric of a block, determined by counts and transaction shapes.
pub fn payload_vbytes(n_coinbase_outputs: u64, txs: impl IntoIterator<Item = (u8, usize, usize)>, n_release: u64) -> u64 {
    BODY_FRAMING_BYTES + COINBASE_OUTPUT_VBYTES * n_coinbase_outputs
        + txs.into_iter().map(|(v, i, o)| vsize(v, i, o)).sum::<u64>()
        + RELEASE_VBYTES * n_release
}

// spec: rule:validtx
/// The burned congestion fee: floor(b * vsize / VSIZE_REF).
pub fn realized_fee(b: u64, vsize: u64) -> u64 {
    ((b as u128) * (vsize as u128) / (VSIZE_REF as u128)) as u64
}

#[cfg(test)]
mod fee_model_tests {
    use super::*;

    #[test]
    fn base_fee_floor_and_genesis() {
        assert_eq!(BASE_FEE_GENESIS, F_FEE);
        assert_eq!(base_fee_next(1000, TARGET_PAYLOAD, 0), 1000);
        assert_eq!(base_fee_next(F_FEE, 0, 0), F_FEE);
        assert!(base_fee_next(F_FEE, MAX_PAYLOAD, 0) >= F_FEE);
    }

    #[test]
    fn base_fee_step_capped_at_one_eighth() {
        let b = 8_000_000u64;
        let up = base_fee_next(b, MAX_PAYLOAD, 0);
        assert_eq!(up, b + b / 8);
        let down = base_fee_next(b, 0, 0);
        assert_eq!(down, b - b / 8);
        assert_eq!(base_fee_next(1, TARGET_PAYLOAD + 1, 0), 2);
    }

    #[test]
    fn l4_base_fee_decrease_has_a_minimum_step_of_one() {
        for b in 3..=7u64 {
            assert_eq!(base_fee_next(b, 0, 0), b - 1, "b={b} empty must fall by the minimum step");
        }
        let mut b = 7u64;
        for _ in 0..16 { b = base_fee_next(b, 0, 0); }
        assert_eq!(b, F_FEE, "repeated empty blocks settle at the floor, not in the 3..7 deadband");
        assert_eq!(base_fee_next(F_FEE, 0, 0), F_FEE, "the [F_FEE, BASE_FEE_MAX] clamp holds");
        assert_eq!(base_fee_next(100, TARGET_PAYLOAD - 1, 0), 99, "a one-unit deficit moves by one");
        assert_eq!(base_fee_next(100, TARGET_PAYLOAD, 0), 100, "exact target holds the fee");
        assert_eq!(base_fee_next(5, TARGET_PAYLOAD + 1, 0), 6);
        assert_eq!(base_fee_next(5, TARGET_PAYLOAD - 1, 0), 4);
        assert_eq!(base_fee_next(800, 0, 0), 800 - 100, "a large b still falls by b/8");
    }

    #[test]
    fn base_fee_next_saturates_out_of_domain() {
        let b = 1u64 << 20;
        let load = (1u64 << 55) + 258;
        assert_eq!(base_fee_next(b, 0, load), BASE_FEE_MAX, "increase saturates the 128-bit sum, not delta-as-u64");
    }

    #[test]
    fn base_fee_steers_on_load_when_it_binds() {
        let b = 8_000_000u64;
        let up = base_fee_next(b, 1000, TOP_SIG_CLASS);
        assert_eq!(up, b + b / 8, "load-full block raises the fee despite tiny bytes");
        assert_eq!(base_fee_next(b, 1000, TARGET_LOAD), b);
        assert_eq!(base_fee_next(b, 0, 0), b - b / 8);
        assert_eq!(base_fee_next(b, MAX_PAYLOAD, TARGET_LOAD / 2), b + b / 8);
    }

    #[test]
    fn base_fee_saturates_not_wraps() {
        assert_eq!(base_fee_next(u64::MAX, MAX_PAYLOAD, 0), BASE_FEE_MAX);
        assert_eq!(base_fee_next(BASE_FEE_MAX, MAX_PAYLOAD, 0), BASE_FEE_MAX);
        assert_eq!(base_fee_next(BASE_FEE_MAX - 10, 0, TOP_SIG_CLASS), BASE_FEE_MAX);
        assert_eq!(base_fee_next(BASE_FEE_MAX, 0, 0), BASE_FEE_MAX - BASE_FEE_MAX / 8);
        assert_eq!(base_fee_next(BASE_FEE_MAX, TARGET_PAYLOAD, 0), BASE_FEE_MAX);
        assert_eq!(BASE_FEE_MAX, (1u64 << 32) - 1);
    }

    #[test]
    fn sig_seg_ratio_matches_circuit() {
        let seg_rows = (crate::indexed_tree_w24::DEPTH as u64) + 2;
        let sig_rows = crate::air::multi_wots_batch24::GROUP as u64;
        assert_eq!(sig_rows % seg_rows, 0, "GROUP must be a multiple of (DEPTH+2)");
        assert_eq!(sig_rows / seg_rows, SEG_PER_SIG_EQUIV, "SEG_PER_SIG_EQUIV must equal GROUP/(DEPTH+2)");
    }

    #[test]
    fn accept_class_covers_real_seg_count_at_boundary_a8() {
        let max_segs = |c: u64| 8 * c - 1;
        for &c in SIG_CLASSES.iter().filter(|&&c| c < TOP_SIG_CLASS) {
            let s_real = 8 * c;
            let cap_load = block_capacity_load(1, 1, s_real - 2, 0, 0, 0, 0);
            let class = block_capacity_class(cap_load).expect("has a class");
            assert!(class > c, "facet1: S_real=8c={s_real} must re-class above {c}, got {class}");
            assert!(s_real <= max_segs(class), "facet1 class {class}: S_real {s_real} > MAX_SEGS {}", max_segs(class));
            assert_eq!(block_capacity_class(block_load(1, 1, s_real - 2, 0, 0, 0)), Some(c),
                "sanity: the old fee-load path maps S_real=8c to class c (the bug)");

            let counted = 8 * c - 1;
            let cap_load2 = block_capacity_load(1, 1, counted - 2, 0, 0, 1, 0);
            let class2 = block_capacity_class(cap_load2).expect("has a class");
            assert!(class2 > c, "facet2: counted=8c−1 + 1 matured must re-class above {c}, got {class2}");
            assert!(counted + 1 <= max_segs(class2), "facet2 class {class2}: real {} > MAX_SEGS {}", counted + 1, max_segs(class2));
            let cap_load3 = block_capacity_load(1, 1, counted - 2, 0, 0, 0, 1);
            assert!(block_capacity_class(cap_load3).expect("class") > c, "facet2: +1 release must re-class up too");
        }
        assert_eq!(block_capacity_class(block_capacity_load(1, 1, 1000, 0, 0, 1, 1)), Some(128));
        assert_eq!(block_capacity_class(block_load(1, 1, 1000, 0, 0, 1)), Some(128));
    }

    #[test]
    fn load_class_bounds_signature_heavy_blocks() {
        let load = block_load(1, 1984, 62, 0, 0, 0);
        assert_eq!(load, 1984);
        assert_eq!(block_capacity_class(load), None, "a 1984-signature block has no valid class (rejected pre-proof)");
        let l2 = block_load(1, 1, 1000, 0, 0, 0);
        assert_eq!(l2, 126);
        assert_eq!(block_capacity_class(l2), Some(128));
        assert_eq!(block_load(1, 0, 0, 0, 0, 0), 1);
        assert_eq!(block_load(1, 0, 0, 0, 0, 32), 5);
    }

    #[test]
    fn release_fee_is_2x_sec_fee_with_f_fee_floor_and_tight_min_lock() {
        assert_eq!(release_fee_bps(0), 8);
        assert_eq!(release_fee(0, 1_000_000_000), 800_000);
        assert_eq!(release_fee(0, 21_084), 16);
        assert_eq!(release_fee(0, 2_000), F_FEE);
        let h_term = 11 * HALVING_INTERVAL;
        assert_eq!(release_fee_bps(h_term), 40);
        assert_eq!(release_fee(h_term, 1_000_000_000), 4_000_000);
        assert_eq!(release_net(h_term, MIN_LOCK_AMOUNT), Some(FLOOR));
        assert_eq!(release_net(h_term, MIN_LOCK_AMOUNT - 1), None);
        assert_eq!(release_net(0, MAX_RELEASE_AMOUNT), Some(MAX_RELEASE_AMOUNT - 800_000));
        assert_eq!(release_net(0, MAX_RELEASE_AMOUNT + 1), None);
        assert_eq!(v2_lock_change_floor_ok(FLOOR), Ok(()));
        assert_eq!(v2_lock_change_floor_ok(FLOOR - 1), Err(RejectReason::BelowFloor));

        assert_eq!(release_fee(h_term, 21_249), 84);
        assert_eq!(release_fee(h_term, 21_250), 85);
        assert_eq!(release_net(h_term, 21_249), Some(21_165));
        assert_eq!(release_net(h_term, 21_250), Some(21_165));
    }

    #[test]
    fn coinbase_reward_a_max_plus_one_splits_and_satisfies_air_carry() {
        let a_max = crate::hash::A_MAX;
        let a_max_plus_1 = a_max + 1;
        assert!(!coinbase_outputs_valid(&[a_max_plus_1], a_max_plus_1));
        assert!(coinbase_outputs_valid(&[a_max, 1], a_max_plus_1));
        assert!(coinbase_outputs_valid(&[a_max, a_max], 2 * a_max));
        assert!(!coinbase_outputs_valid(&[a_max, a_max], 2 * a_max + 1));

        for (cb, em, sec_lo, sec_hi, rel_lo, rel_hi) in [
            ([a_max, 1u64], 0u64, 0i64, 65_536i64, 0i64, 0i64),
            ([a_max, 1u64], EMISSION_INITIAL, 0, 64_773, 3_968, 0),
            ([a_max, a_max], 0, 2 * 65_535, 2 * 65_535, 0, 0),
        ] {
            let em_lo = (em & 0xFFFF) as i64;
            let em_hi = (em >> 16) as i64;
            let acb_lo = (cb[0] & 0xFFFF) as i64 + (cb[1] & 0xFFFF) as i64;
            let acb_hi = (cb[0] >> 16) as i64 + (cb[1] >> 16) as i64;
            let diff_lo = acb_lo - em_lo - sec_lo - rel_lo;
            assert_eq!(diff_lo % 65_536, 0, "lo limb residual must be an exact multiple of 2^16");
            let kc = diff_lo / 65_536;
            assert!((-2048..2048).contains(&kc), "carry {kc} must fit 12-bit signed CBK2 window");
            assert_eq!(acb_hi - em_hi - sec_hi - rel_hi + kc, 0, "hi limb carry identity must hold");
            let total = (em as u128) + (sec_lo as u128) + ((sec_hi as u128) << 16) + (rel_lo as u128) + ((rel_hi as u128) << 16);
            assert_eq!(cb[0] as u128 + cb[1] as u128, total);
        }
    }

    #[test]
    fn sec_fee_is_live_from_genesis_at_4bps_then_ramps() {
        for k in 0..=6u64 {
            assert_eq!(sec_fee(k * HALVING_INTERVAL, 1_000_000), 400,
                       "4 bps at the FIRST height of epoch {k}");
            assert_eq!(sec_fee(k * HALVING_INTERVAL + HALVING_INTERVAL - 1, 1_000_000), 400,
                       "and across all of epoch {k}, to its last height");
        }
        for (k, bps) in [(7u64, 12u64), (8, 16), (9, 18), (10, 19)] {
            let prev = if k == 7 { 4 } else { SEC_FEE_BPS[k as usize - 1] };
            assert_eq!(sec_fee(k * HALVING_INTERVAL - 1, 1_000_000), prev * 100,
                       "the block BEFORE epoch {k} still pays the previous rate");
            assert_eq!(sec_fee(k * HALVING_INTERVAL, 1_000_000), bps * 100,
                       "epoch {k} opens at {bps} bps");
        }
        assert_eq!(sec_fee(11 * HALVING_INTERVAL - 1, 1_000_000), 1900, "epoch 10 is still 19 bps");
        assert_eq!(sec_fee(11 * HALVING_INTERVAL, 1_000_000), 2000);
        assert_eq!(sec_fee(50 * HALVING_INTERVAL, 1_000_000), 2000);
        assert_eq!(sec_fee(u64::MAX / 2, 1_000_000), 2000, "no wrap in the epoch index at huge heights");

        assert_eq!(sec_fee(0, 2_499), 0, "below 2500 gross, 4 bps floors to nothing");
        assert_eq!(sec_fee(0, 2_500), 1, "2500 gross is the FIRST amount that pays a unit");
        assert_eq!(sec_fee(0, 4_999), 1, "and it stays 1 until the next multiple");
        assert_eq!(sec_fee(0, 5_000), 2);
        assert_eq!(sec_fee(0, 0), 0, "no inputs, no security fee");
        assert_eq!(sec_fee(0, 2_500_000), 1_000);
        assert_eq!(sec_fee(11 * HALVING_INTERVAL, 499), 0);
        assert_eq!(sec_fee(11 * HALVING_INTERVAL, 500), 1);

        let widest = MAX_INPUTS as u64 * crate::hash::A_MAX;
        assert_eq!(widest, 137_438_953_440);
        assert_eq!(sec_fee(11 * HALVING_INTERVAL, widest), 274_877_906,
                   "terminal rate on the widest possible gross input sum");
        assert_eq!(sec_fee(0, widest), 54_975_581, "and at the genesis rate");
        for bps in [4u64, 20u64] {
            let h = if bps == 4 { 0 } else { 11 * HALVING_INTERVAL };
            let wide = ((u64::MAX as u128) * (bps as u128) / 10_000u128) as u64;
            assert_eq!(sec_fee(h, u64::MAX), wide, "the 128-bit product at {bps} bps");
            let narrowed = u64::MAX.wrapping_mul(bps) / 10_000;
            assert_ne!(sec_fee(h, u64::MAX), narrowed,
                       "u64::MAX must DISCRIMINATE the widened multiply from a narrowed one at {bps} bps");
        }
        assert_eq!(u64::MAX.wrapping_mul(4) / 10_000, u64::MAX.wrapping_mul(20) / 10_000);
        assert_ne!(sec_fee(0, u64::MAX), sec_fee(11 * HALVING_INTERVAL, u64::MAX),
                   "the real fee DOES track the rate at the same gross");

        let mut last = 0u64;
        for m in 0..64u64 {
            let v = sec_fee(0, m * 10_000);
            assert!(v >= last, "sec_fee must be monotone in Σin");
            last = v;
        }

        for w in SEC_FEE_BPS.windows(2) {
            assert!(w[1] >= w[0], "the ramp must not decrease");
        }
        assert!(SEC_FEE_BPS_MAX >= *SEC_FEE_BPS.last().unwrap());
        assert!(SEC_FEE_BPS.iter().all(|&b| b > 0),
                "the security fee is charged from GENESIS — no epoch may be zero-rated");
    }
}

/// Per-transaction reject reasons, numbered by position in REJECT_REASONS.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum RejectReason {
    None,
    MalformedNoInputs,
    MalformedNoOutputs,
    MalformedDuplicateInput,
    BelowFloor,
    UnknownInput,
    ChainedSpendNotAllowed,
    DoubleSpendInBatch,
    DuplicateNewCommitment,
    BadConservation,
    AmountOverflow,
    TooManyInputs,
    TooManyOutputs,
    FeeBelowMinimum,
    FeeCeilingExceeded,
    BadSignature,
    CommitmentIsEmpty,
                      // spec: def:bridgelock
    BridgeLockInvalidOutputs,
    BridgeLockAmountOutOfRange,   // spec: def:bridgelock
    BridgeLockChainIdMismatch,
    BridgeLockReserveMismatch,
    BridgeLockFieldsInV1,
    BridgeLockMalformedCommitment,
    UnsupportedTxVersion,
    // spec: def:txexpiry
    ExpiredTx,
    BridgeRegisterInvalidOutputs,
    // spec: def:bridgelock
    BridgeLockUnregisteredChain,
    // spec: def:placement
    IndexOutOfRange,
    // spec: def:placement, rule:indep
    InputSlotMismatch,
    InputSlotConsumed,
    OutputSlotOccupied,
}

pub const MAX_INPUTS: usize = 32;
pub const MAX_OUTPUTS: usize = 32;

pub const MAXCB: usize = 2;

/// Block-level reject reasons; `TxInvalid` wraps a per-transaction reason.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum BlockReject {
    None,
    CoinbaseWrongEmission,
    CoinbaseBelowFloor,
    CoinbaseDuplicateCommitment,
    InputReusedInBlock,
    TxInvalid(RejectReason),
    CoinbaseBadSalt,
    // spec: rule:basefee
    BaseFeeWrong,
    ReleaseBeforeAggLag,
    ReleaseAtRampHeight,
    MaturedCountMismatch,
    ExecRootMismatch,
    BodyMalformed,
    // spec: rule:bridgeposition
    BridgeTxNotLast,
}

/// Authoritative per-transaction reject registry; append-only, position is the ordinal.
pub const REJECT_REASONS: &[RejectReason] = &[
    RejectReason::None,
    RejectReason::MalformedNoInputs,
    RejectReason::MalformedNoOutputs,
    RejectReason::MalformedDuplicateInput,
    RejectReason::BelowFloor,
    RejectReason::UnknownInput,
    RejectReason::ChainedSpendNotAllowed,
    RejectReason::DoubleSpendInBatch,
    RejectReason::DuplicateNewCommitment,
    RejectReason::BadConservation,
    RejectReason::AmountOverflow,
    RejectReason::TooManyInputs,
    RejectReason::TooManyOutputs,
    RejectReason::FeeBelowMinimum,
    RejectReason::FeeCeilingExceeded,
    RejectReason::BadSignature,
    RejectReason::CommitmentIsEmpty,
    RejectReason::BridgeLockInvalidOutputs,
    RejectReason::BridgeLockAmountOutOfRange,
    RejectReason::BridgeLockChainIdMismatch,
    RejectReason::BridgeLockReserveMismatch,
    RejectReason::BridgeLockFieldsInV1,
    RejectReason::BridgeLockMalformedCommitment,
    RejectReason::UnsupportedTxVersion,
    RejectReason::ExpiredTx,
    RejectReason::BridgeRegisterInvalidOutputs,
    RejectReason::BridgeLockUnregisteredChain,
    RejectReason::IndexOutOfRange,
    RejectReason::InputSlotMismatch,
    RejectReason::InputSlotConsumed,
    RejectReason::OutputSlotOccupied,
];

// spec: def:txexpiry
/// Accepts a transaction only if expiry_height >= 1 and block_height <= expiry_height.
pub fn expiry_ok(expiry_height: u64, block_height: u64) -> Result<(), RejectReason> {
    if expiry_height == 0 || block_height > expiry_height {
        return Err(RejectReason::ExpiredTx);
    }
    Ok(())
}

/// Authoritative block-level reject registry; append-only, position is the ordinal.
pub const BLOCK_REJECTS: &[BlockReject] = &[
    BlockReject::None,
    BlockReject::CoinbaseWrongEmission,
    BlockReject::CoinbaseBelowFloor,
    BlockReject::CoinbaseDuplicateCommitment,
    BlockReject::InputReusedInBlock,
    BlockReject::TxInvalid(RejectReason::None),
    BlockReject::CoinbaseBadSalt,
    BlockReject::BaseFeeWrong,
    BlockReject::ReleaseBeforeAggLag,
    BlockReject::ReleaseAtRampHeight,
    BlockReject::MaturedCountMismatch,
    BlockReject::ExecRootMismatch,
    BlockReject::BodyMalformed,
    BlockReject::BridgeTxNotLast,
];

// spec: rule:bridgeposition
/// Rejects a block where an ordinary transaction follows a version-2 or version-3 transaction.
pub fn bridge_tx_position_reject(tx_versions: &[u32]) -> Option<BlockReject> {
    let mut seen_bridge = false;
    for &v in tx_versions {
        if v == 2 || v == 3 {
            seen_bridge = true;
        } else if seen_bridge {
            return Some(BlockReject::BridgeTxNotLast);
        }
    }
    None
}

/// Stable export name of a reject reason: its Debug spelling.
pub fn reject_reason_name(r: &RejectReason) -> String {
    format!("{r:?}")
}

/// Stable export name of a block reject; `TxInvalid(_)` collapses to "TxInvalid".
pub fn block_reject_name(b: &BlockReject) -> String {
    match b {
        BlockReject::TxInvalid(_) => "TxInvalid".to_string(),
        other => format!("{other:?}"),
    }
}

/// Consensus economic parameters: minimum fee and minimum non-coinbase output.
#[derive(Clone, Copy)]
pub struct Params { pub f_fee: u64, pub floor: u64 }

impl Default for Params {
    fn default() -> Self { Params { f_fee: F_FEE, floor: FLOOR } }
}

#[cfg(test)]
mod payload_vbytes_tests {
    use super::*;
    use crate::poseidon2::F;
    use crate::poseidon2_w24::Word12;
    use crate::tx_wire::{serialize_producer_body, serialize_producer_body_with_releases, WireInput, WireOutput, WireRelease, WireTx};
    fn w(k: u32) -> Word12 { core::array::from_fn(|i| F::new(k * 12 + i as u32)) }
    fn tx(n_in: usize, n_out: usize) -> WireTx {
        let inputs = (0..n_in).map(|i| WireInput { amount: 1_000, owner: w(10 + i as u32), salt: w(20 + i as u32), idx: 0, sig: vec![0u8; WIRE_SIG_LEN as usize] }).collect();
        let outputs = (0..n_out).map(|i| WireOutput { amount: 100, owner: w(30 + i as u32), salt: w(40 + i as u32), idx: 0 }).collect();
        WireTx::v1(7, 1_000, inputs, outputs)
    }
    #[test]
    fn payload_vbytes_is_the_v1_body_length() {
        for n_cb in 1..=2u64 {
            let cb: Vec<(u64, Word12)> = (0..n_cb).map(|i| (50u64, w(1 + i as u32))).collect();
            for shapes in [vec![], vec![(1usize, 1usize)], vec![(1, 2), (3, 1), (2, 2)]] {
                let txs: Vec<WireTx> = shapes.iter().map(|&(i, o)| tx(i, o)).collect();
                let body = serialize_producer_body(&cb, &txs);
                let placement: u64 = 4 + 4 * shapes.iter().map(|&(i, o)| (i + o) as u64).sum::<u64>();
                assert_eq!(body.len() as u64, payload_vbytes(n_cb, shapes.iter().map(|&(i, o)| (1u8, i, o)), 0) + placement, "n_cb {n_cb} shapes {shapes:?}");
            }
        }
    }
    #[test]
    fn release_vbytes_is_the_release_statement_size() {
        let cb = vec![(50u64, w(1))];
        let txs = vec![tx(1, 1)];
        let rels: Vec<WireRelease> = (0..2).map(|i| WireRelease { chain_id: w(50 + i), net: 5, dest: w(60 + i), nf: w(70 + i), idx: 0 }).collect();
        let body = serialize_producer_body_with_releases(&cb, &txs, &rels);
        assert_eq!(body.len() as u64, payload_vbytes(1, [(1u8, 1usize, 1usize)], 2) + 4 + 4 + 8 + 8);
    }
}

#[cfg(test)]
mod base_fee_domain_tests {
    use super::*;
    use crate::air::base_fee_next_model as bfn;
    const SUPPLY_CAP_UNITS: u128 = 2 * EMISSION_INITIAL as u128 * HALVING_INTERVAL as u128;

    fn min_burn_full_block(b: u64) -> (u128, u64, &'static str) {
        let n_in_txs = TOP_SIG_CLASS / MAX_INPUTS as u64;
        let a = (n_in_txs as u128 * realized_fee(b, vsize(1, MAX_INPUTS, 1)) as u128, TOP_SIG_CLASS, "input-heavy");
        let segs_per_tx = 1 + MAX_OUTPUTS as u64;
        let n_out_txs = (SEG_PER_SIG_EQUIV * TOP_SIG_CLASS) / segs_per_tx;
        let load_b = block_load(1, n_out_txs, n_out_txs * MAX_OUTPUTS as u64, 0, 0, 0);
        assert!(load_b <= TOP_SIG_CLASS);
        let bb = (n_out_txs as u128 * realized_fee(b, vsize(1, 1, MAX_OUTPUTS)) as u128, load_b, "output-heavy");
        let n_byte_txs = MAX_PAYLOAD / vsize(1, 1, 1);
        let c = (n_byte_txs as u128 * realized_fee(b, vsize(1, 1, 1)) as u128, block_load(1, n_byte_txs, n_byte_txs, 0, 0, 0).min(TOP_SIG_CLASS), "bytes");
        [a, bb, c].into_iter().min_by_key(|x| x.0).unwrap()
    }

    #[test]
    fn base_fee_cap_is_reachable_and_liveness_safe() {
        let mut b = BASE_FEE_GENESIS;
        let mut burn: u128 = 0;
        let mut blocks = 0u32;
        let mut label = "";
        let weld = |bb: u64, pl: u64, ld: u64| -> u64 {
            let w = bfn::witness(bb, pl, ld).unwrap_or_else(|| panic!("in-circuit witness must exist at ({bb},{pl},{ld})"));
            let (lo, hi) = bfn::check(&w, bb & 0xFFFF, bb >> 16, pl, ld).unwrap_or_else(|e| panic!("({bb},{pl},{ld}) violates {e}"));
            lo | (hi << 16)
        };
        while b < BASE_FEE_MAX {
            let (cost, load, l) = min_burn_full_block(b);
            burn += cost; label = l;
            let next = base_fee_next(b, 0, load).max(base_fee_next(b, MAX_PAYLOAD, 0));
            assert!(next > b, "the full ramp must strictly increase (b={b})");
            assert_eq!(weld(b, 0, load), base_fee_next(b, 0, load), "circuit≠native at ({b},0,{load})");
            assert_eq!(weld(b, MAX_PAYLOAD, 0), base_fee_next(b, MAX_PAYLOAD, 0), "circuit≠native at ({b},MAX_PAYLOAD,0)");
            b = next;
            blocks += 1;
            assert!(blocks < 10_000);
        }
        assert_eq!(b, BASE_FEE_MAX);
        eprintln!("cheapest ramp ({label}): {blocks} full blocks to reach BASE_FEE_MAX; min cumulative burn = {burn} units = {:.2} M coins ({:.0}% of the {:.1} M-coin cap)",
            burn as f64 / 1e12, 100.0 * burn as f64 / SUPPLY_CAP_UNITS as f64, SUPPLY_CAP_UNITS as f64 / 1e12);
        assert!(burn > SUPPLY_CAP_UNITS / 4 && burn < SUPPLY_CAP_UNITS / 2, "cost pin drifted: {burn}");
        assert!(blocks >= 150 && blocks <= 250, "ramp length {blocks} drifted");
        assert_eq!(base_fee_next(BASE_FEE_MAX, 0, TOP_SIG_CLASS), BASE_FEE_MAX);
        assert_eq!(weld(BASE_FEE_MAX, 0, TOP_SIG_CLASS), BASE_FEE_MAX);
        assert_eq!(weld(BASE_FEE_MAX, MAX_PAYLOAD, 0), BASE_FEE_MAX);
        let down = base_fee_next(BASE_FEE_MAX, 0, 0);
        assert!(down < BASE_FEE_MAX);
        assert_eq!(weld(BASE_FEE_MAX, 0, 0), down);
        assert_eq!(weld(BASE_FEE_MAX, TARGET_PAYLOAD, 0), BASE_FEE_MAX);
    }
}
