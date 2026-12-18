//! Pins a soundness floor on the production FRI parameters, independent of the pinned verifying key.
//!
//! The fold VK pin test ties the consensus VK to whatever `fri_params()` returns, so weakened
//! production constants would re-bake to a matching weak VK and stay green. This test is cheap (no
//! circuit bake) and checks, in bits of the simplified inner query term (rate/2 per query, plus
//! grinding bits):
//!   1. the production triple meets the floor (124 bits, a non-regression target, not a proven bound);
//!   2. production mode returns that triple;
//!   3. the dev fast-gate triple is strictly weaker, so it bakes a different circuit than production;
//!   4. the conformance manifest declares the same triple the code bakes under.

use specie_fold::{fri_params, set_fri_mode, LOG_BLOWUP, NUM_QUERIES, POW_BITS, PROD_LOG_BLOWUP, PROD_NUM_QUERIES, PROD_POW_BITS};

/// Floor on the simplified inner FRI query term, in bits; independent of the code constants.
const FLOOR_QUERY_TERM_BITS: usize = 124;
const FLOOR_POW_BITS: usize = 16;

/// Simplified query term in bits: queries * rate_bits / 2 plus grinding bits.
fn query_term_bits(log_blowup: usize, num_queries: usize, pow_bits: usize) -> usize {
    num_queries * log_blowup / 2 + pow_bits
}

#[test]
fn production_fri_meets_the_audited_soundness_floor() {
    let term = query_term_bits(PROD_LOG_BLOWUP, PROD_NUM_QUERIES, PROD_POW_BITS);
    assert!(
        term >= FLOOR_QUERY_TERM_BITS,
        "production FRI (rate {PROD_LOG_BLOWUP} / {PROD_NUM_QUERIES}q / pow {PROD_POW_BITS}) has a simplified \
         query term of {term} bits, below the floor of {FLOOR_QUERY_TERM_BITS} — inner FRI query soundness \
         weakened. Do NOT lower the floor to match a re-baked VK.",
    );
    assert!(
        PROD_POW_BITS >= FLOOR_POW_BITS,
        "PROD_POW_BITS = {PROD_POW_BITS} < floor {FLOOR_POW_BITS} — grinding resistance weakened.",
    );
}

/// The floor depends on rate as well as query count, so a rate drop at equal count is refused.
#[test]
fn the_floor_refuses_a_rate_drop_that_keeps_the_query_count() {
    assert!(query_term_bits(2, 108, 16) >= FLOOR_QUERY_TERM_BITS, "rate-2 / 108-query triple must clear the floor");
    assert!(query_term_bits(4, 57, 16) >= FLOOR_QUERY_TERM_BITS, "rate-4 / 57-query triple must clear the floor");
    assert!(query_term_bits(1, 108, 16) < FLOOR_QUERY_TERM_BITS, "a rate-1 configuration must NOT clear it");
    assert!(query_term_bits(4, 40, 16) < FLOOR_QUERY_TERM_BITS, "40 queries at rate 4 must NOT clear it");
}

#[test]
fn production_mode_returns_the_production_triple() {
    assert_eq!(set_fri_mode(0), Ok(()), "first set_fri_mode(0) must succeed");
    assert_eq!(set_fri_mode(0), Ok(()), "idempotent set_fri_mode(0) must succeed");
    assert_eq!(
        set_fri_mode(1),
        Err(0),
        "set_fri_mode must return Err(0) on a conflicting downgrade attempt",
    );
    assert_eq!(
        specie_fold::active_fri_mode(),
        0,
        "set_fri_mode must be write-once; a subsequent call must not downgrade prod mode to dev",
    );
    let (lb, q, pow) = fri_params();
    assert_eq!(
        (lb, q, pow),
        (PROD_LOG_BLOWUP, PROD_NUM_QUERIES, PROD_POW_BITS),
        "production fri_params() did not return the production triple — the mode selection is mis-wired",
    );
    assert!(
        query_term_bits(lb, q, pow) >= FLOOR_QUERY_TERM_BITS && pow >= FLOOR_POW_BITS,
        "production fri_params() is below the soundness floor",
    );
}

#[test]
fn dev_gate_params_are_strictly_weaker_than_production() {
    assert!(
        NUM_QUERIES < PROD_NUM_QUERIES || POW_BITS < PROD_POW_BITS,
        "dev FRI ({NUM_QUERIES}q/{POW_BITS}pow) is not weaker than production ({PROD_NUM_QUERIES}q/{PROD_POW_BITS}pow) — \
         the fast gate is baking the production circuit; either raise dev or the split is meaningless.",
    );
}

#[test]
fn conformance_manifest_declares_the_code_production_triple() {
    let json = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/mainnet/fold_vk.json"))
        .expect("read conformance/mainnet/fold_vk.json");
    for (field, val) in [("num_queries", PROD_NUM_QUERIES), ("pow_bits", PROD_POW_BITS), ("log_blowup", PROD_LOG_BLOWUP)] {
        assert!(
            json.contains(&format!("\"{field}\": {val}")),
            "conformance/mainnet/fold_vk.json does not declare {field} = {val} (the code's production value) — \
             the pinned VK's manifest has drifted from the code FRI constants.",
        );
    }
}
