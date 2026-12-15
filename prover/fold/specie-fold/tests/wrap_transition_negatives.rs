//! Negative tests for the in-circuit STARK verifier's transition wrapper
//! (`verify_transition_block_proof`).
//! The wrapper selects the transition AIR and delegates to the shared membership verifier, whose
//! FRI/AIR bindings are covered by the membership negatives. This file covers only the
//! transition-specific surface: each of the four exposed public inputs
//! `[leaf_o || leaf_n || old_root || new_root]` is bound (a forged one is rejected by the
//! copy-constraint weld), and the transition AIR selection is load-bearing (verifying a transition
//! proof against the membership AIR is rejected).
//! Every test first runs an honest control, so a rejection cannot come from a wrap that rejects
//! everything.

mod common;
use common::*;

use specie_fold::{transition_wrap_attempt, TransitionForge, N};
use std::sync::OnceLock;

const CONFLICT: &str = "witness-conflict (copy-constraint weld)";

fn outcome(forge: TransitionForge) -> FoldOutcome {
    classify(transition_wrap_attempt(forge), |verified| verified)
}

/// Asserts the honest transition wrap proves and verifies; computed once per process.
fn honest_control() {
    static HONEST: OnceLock<FoldOutcome> = OnceLock::new();
    let got = HONEST.get_or_init(|| outcome(TransitionForge::None));
    assert!(got.tag() == "proves", "control: the honest transition wrap does not prove and verify — {got:?}");
}

fn rejects(label: &str, forge: TransitionForge) {
    honest_control();
    let got = outcome(forge);
    println!("{label}: {} — {got:?}", got.tag());
    assert_outcome(label, &got, CONFLICT);
}

#[test]
fn honest_transition_wrap_proves_and_verifies() {
    honest_control();
}


#[test]
fn forged_leaf_old_pi_is_rejected() {
    rejects("forged leaf_old PI", TransitionForge::Pi(0));
}

#[test]
fn forged_leaf_new_pi_is_rejected() {
    rejects("forged leaf_new PI", TransitionForge::Pi(N));
}

#[test]
fn forged_old_root_pi_is_rejected() {
    rejects("forged old_root PI", TransitionForge::Pi(2 * N));
}

#[test]
fn forged_new_root_pi_is_rejected() {
    rejects("forged new_root PI", TransitionForge::Pi(3 * N));
}


#[test]
fn membership_air_rejects_a_transition_proof() {
    honest_control();
    let got = outcome(TransitionForge::WrongAir);
    println!("wrong-AIR (membership AIR on a transition proof): {} — {got:?}", got.tag());
    assert!(
        got.tag() != "proves",
        "a transition proof verified against the MEMBERSHIP AIR must be rejected (transition AIR selection is load-bearing) — got {got:?}"
    );
}
