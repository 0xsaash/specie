//! Negative tests for the in-circuit STARK verifier, run on the depth-8 membership wrap.
//!
//! Each negative forges one thing and requires a named outcome: a copy-constraint rejection of the
//! witness at generation time (`witness-conflict`). A different panic, a prove error, or a proof that
//! only fails to verify does not count, so a test cannot pass on a harness crash.
//! Every test first runs an honest control (the unperturbed wrap must prove and verify), so a
//! rejection cannot come from a wrap that rejects everything.
//! The isolating tests forge a value consistent everywhere except one binding: the grinding check,
//! the out-of-domain equation, the trace, quotient and preprocessed-row Merkle climbs, and the
//! fold-to-final-polynomial connection. The preprocessed-row negative uses `WideSelAir`: the
//! membership AIR's one-cell row leaves no nonzero `pcs_alpha` kernel.
//! The outcome shows that some copy constraint rejected, not which; `ci/mutants_fold_wrap.py`
//! neutralizes one connection at a time and records which test then accepts its forged input.

mod common;
use common::*;

use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use specie_fold::{Challenge2, make_membership_proof, membership_wrap_attempt, pcs_alpha_kernel, wide_sel_wrap_attempt, WrapCorruption, EF, N};
use std::sync::OnceLock;

const CONFLICT: &str = "witness-conflict (copy-constraint weld)";

fn outcome(pis: &[KoalaBear], c: WrapCorruption) -> FoldOutcome {
    classify(membership_wrap_attempt(pis, c), |verified| verified)
}

fn honest_pis() -> Vec<KoalaBear> {
    make_membership_proof(8).pis
}

fn honest_control() {
    static HONEST: OnceLock<FoldOutcome> = OnceLock::new();
    let got = HONEST.get_or_init(|| outcome(&honest_pis(), WrapCorruption::None));
    assert!(got.tag() == "proves", "control: the honest membership wrap does not prove and verify — {got:?}");
}

fn rejects(label: &str, pis: &[KoalaBear], c: WrapCorruption) {
    honest_control();
    let got = outcome(pis, c);
    println!("{label}: {} — {got:?}", got.tag());
    assert_outcome(label, &got, CONFLICT);
}

#[test]
fn honest_membership_wrap_proves_and_verifies() {
    honest_control();
}

#[test]
fn forged_root_pi_is_rejected() {
    let mut forged = honest_pis();
    forged[N] += KoalaBear::one();
    rejects("forged root PI", &forged, WrapCorruption::None);
}

#[test]
fn forged_trace_commitment_is_rejected() {
    rejects("forged trace commitment", &honest_pis(), WrapCorruption::Commit);
}

#[test]
fn forged_fri_sibling_is_rejected() {
    rejects("forged FRI commit-phase sibling", &honest_pis(), WrapCorruption::FriSibling);
}

#[test]
fn forged_pow_witness_is_rejected() {
    rejects("forged grinding witness", &honest_pis(), WrapCorruption::Pow);
}

#[test]
fn forged_query_index_is_rejected() {
    rejects("forged query index", &honest_pis(), WrapCorruption::QueryIndex);
}

#[test]
fn forged_opened_value_is_rejected() {
    rejects("forged opened value at zeta", &honest_pis(), WrapCorruption::OpenedValue);
}

#[test]
fn forged_input_opening_is_rejected() {
    rejects("forged query-point input opening", &honest_pis(), WrapCorruption::InputOpening);
}

#[test]
fn unground_pow_witness_is_rejected() {
    rejects("proof ground at zero bits (only the grinding check differs)", &honest_pis(), WrapCorruption::UngroundPow);
}

#[test]
fn openings_that_miss_the_enforced_constraints_are_rejected() {
    rejects("constraint set the openings do not satisfy (only the OOD equation differs)", &honest_pis(), WrapCorruption::AirMismatch);
}

#[test]
fn trace_row_alpha_kernel_is_rejected() {
    rejects("trace row moved along the pcs_alpha kernel (only its Merkle climb differs)", &honest_pis(), WrapCorruption::TraceRowKernel);
}

#[test]
fn quotient_row_alpha_kernel_is_rejected() {
    rejects("quotient row moved along the pcs_alpha kernel (only its Merkle climb differs)", &honest_pis(), WrapCorruption::QuotientRowKernel);
}

#[test]
fn pcs_alpha_kernel_cancels() {
    use p3_field::{AbstractExtensionField, Field};
    use specie_fold::{D_INNER, PCS_ALPHA_KERNEL_LEN};
    const COEFF: [(u32, u32); 8] =
        [(1, 0), (7, 1), (13, 5), (29, 2), (41, 11), (53, 17), (67, 23), (83, 31)];
    for seed in 1..6u32 {
        let coeffs: [KoalaBear; D_INNER] = core::array::from_fn(|i| {
            let (m, a) = COEFF[i];
            KoalaBear::from_canonical_u32(m * seed + a)
        });
        let alpha = Challenge2::from_base_slice(&coeffs);
        let d = pcs_alpha_kernel(alpha);
        assert!(d.iter().any(|x| !x.is_zero()));
        let sum: Challenge2 = (0..PCS_ALPHA_KERNEL_LEN)
            .map(|k| alpha.exp_u64(k as u64) * Challenge2::from_base(d[k]))
            .sum();
        assert!(sum.is_zero(), "seed {seed}: sum alpha^k d_k != 0");
    }
}

#[test]
fn forged_final_polynomial_is_rejected() {
    rejects("final polynomial its own folds do not reach (only the fold-to-final connection differs)", &honest_pis(), WrapCorruption::ForgedFinalPoly);
}

fn honest_wide_sel_control() {
    static HONEST: OnceLock<FoldOutcome> = OnceLock::new();
    let got = HONEST.get_or_init(|| classify(wide_sel_wrap_attempt(false), |verified| verified));
    assert!(got.tag() == "proves", "control: the honest wide-preprocessed wrap does not prove and verify — {got:?}");
}

#[test]
fn honest_wide_sel_wrap_proves_and_verifies() {
    honest_wide_sel_control();
}

#[test]
fn preprocessed_row_alpha_kernel_is_rejected() {
    honest_wide_sel_control();
    let got = classify(wide_sel_wrap_attempt(true), |verified| verified);
    println!("preprocessed row moved along the pcs_alpha kernel: {} — {got:?}", got.tag());
    assert_outcome("preprocessed row moved along the pcs_alpha kernel (only its Merkle climb differs)", &got, CONFLICT);
}
