//! Tests the standalone `work24` AIR, which witnesses and binds `work = floor(2^256/(target+1))`.
//! It is separate from the header proof-of-work AIR to keep that AIR's wrapped row small; the fold
//! welds the two AIRs' target-bit public inputs. Honest work must prove and verify end to end against
//! `mmr::work_from_target`; work off by +-1, a mismatched work public input, and single-cell trace
//! corruptions must each fail the constraints.
//! Run with `--release`: constraint-check panics in debug builds are the intended negative signal.

mod common;
use p3_field::AbstractField;
use p3_uni_stark::{check_constraints, prove, verify};
use specie_prover::air::work24::{build_trace, public_inputs, Work24Air, CARB, RBIT, WBIT, WSC_DEC};
use specie_prover::config::make_config;
use specie_prover::header::target_from_nbits;
use specie_prover::mmr::work_from_target;
use specie_prover::poseidon2::F;

const ROWS: usize = 4;

/// Adds a small signed delta to a 256-bit big-endian value, to forge a work claim.
fn be_add_signed(x: &[u8; 32], delta: i32) -> [u8; 32] {
    let mut out = *x;
    let mut carry = delta;
    for k in (0..32).rev() {
        if carry == 0 {
            break;
        }
        let v = out[k] as i32 + carry;
        out[k] = (v & 0xff) as u8;
        carry = if v < 0 { -1 } else { v >> 8 };
    }
    out
}

#[test]
fn work24_e2e_proves_and_verifies() {
    let cfg = make_config();
    let air = Work24Air;
    for n_bits in [0x207f_ffffu32, 0x1b04_04cb, 0x1e01_0000] {
        let target = target_from_nbits(n_bits).unwrap();
        let work = work_from_target(&target);
        let trace = build_trace(&target, &work, ROWS);
        let pis = public_inputs(&target, &work);
        check_constraints(&air, &trace, &pis);
        let proof = prove(&cfg, &air, trace, &pis);
        assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "honest work for nBits {n_bits:#x} must verify");
    }
}

#[test]
fn work24_forged_work_rejected() {
    let air = Work24Air;
    let target = target_from_nbits(0x207f_ffff).unwrap();
    let honest = work_from_target(&target);
    for delta in [1i32, -1] {
        let forged = be_add_signed(&honest, delta);
        let trace = build_trace(&target, &forged, ROWS);
        let pis = public_inputs(&target, &forged);
        common::assert_constraint_rejected(
            &format!("work {delta:+} must fail the division identity / r ≤ target bound"),
            common::constraint_outcome(&air, &trace, &pis),
        );
    }
    let trace = build_trace(&target, &honest, ROWS);
    let mut pis = public_inputs(&target, &honest);
    let wg = specie_prover::air::work24::PI_WORK;
    pis[wg] += F::one();
    common::assert_constraint_rejected(
        "a work PI group not matching the witnessed bits must fail",
        common::constraint_outcome(&air, &trace, &pis),
    );
}

#[test]
fn work24_single_cell_corruptions_rejected() {
    let air = Work24Air;
    let target = target_from_nbits(0x207f_ffff).unwrap();
    let work = work_from_target(&target);
    let trace = build_trace(&target, &work, ROWS);
    let pis = public_inputs(&target, &work);
    check_constraints(&air, &trace, &pis);
    for col in [WBIT, RBIT + 255, CARB + 3, WSC_DEC + 17] {
        let mut bad = trace.clone();
        bad.values[col] += F::one();
        common::assert_constraint_rejected(
            &format!("corrupting work24 column {col} must fail the constraints"),
            common::constraint_outcome(&air, &bad, &pis),
        );
    }
}
