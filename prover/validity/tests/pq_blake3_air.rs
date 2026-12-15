//! Validates the vendored `p3-blake3-air` over KoalaBear: an honest Blake3-compression trace
//! satisfies the AIR constraints and proves and verifies, and a one-cell corruption violates them.
//! This covers the arithmetic helpers (add2, add3, xor_32_shift, the a+b-2ab XOR) and every call
//! site against the vendored `AbstractField` API. Run with --release; the debug constraint-check
//! panic is the intended negative signal. Blake3Air has no public inputs (I/O live in trace columns).

mod common;
use p3_air::BaseAir;
use p3_blake3_air::Blake3Air;
use p3_field::AbstractField;
use p3_uni_stark::{check_constraints, prove, verify};
use p3_matrix::Matrix;
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;

const N_HASHES: usize = 16;

#[test]
fn blake3_air_proves_and_verifies() {
    let cfg = make_config();
    let air = Blake3Air {};
    let trace = air.generate_trace_rows::<F>(N_HASHES, 0);
    assert_eq!(<Blake3Air as BaseAir<F>>::width(&air), trace.width());
    let pis = vec![];
    let proof = prove(&cfg, &air, trace, &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "honest Blake3 compression trace must verify");
}

#[test]
fn blake3_air_constraints_are_load_bearing() {
    let air = Blake3Air {};
    let pis = vec![];
    let trace = air.generate_trace_rows::<F>(N_HASHES, 0);
    check_constraints(&air, &trace, &pis);
    let mut bad = air.generate_trace_rows::<F>(N_HASHES, 0);
    let j = bad.width() / 2;
    bad.values[j] += F::one();
    common::assert_constraint_rejected(
        "a one-cell-corrupted Blake3 trace must fail the AIR constraints",
        common::constraint_outcome(&air, &bad, &pis),
    );
}
