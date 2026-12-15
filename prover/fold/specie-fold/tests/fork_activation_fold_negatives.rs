//! Per-block signing domain at the fold boundary, across a fork activation and on revalidation.
//!
//! The AIR side of an activation is covered in `prover/validity/tests/fork_activation_negatives.rs`. This file
//! covers the fold's own resolution: `prove_step` and `build_block_from_body` install the trace
//! signing domain at `self.height + 1`, and that per-height call decides which fork a block is proved
//! under. The first tests need no bake. The last bakes a test-only circuit with an activation and
//! folds three blocks across it; it does not reuse the production VK.
//! The activation height is a test-only override: production has no activation.

use specie_prover::air::block_tx24::{fork_id_for_trace, forge_fork_pairs_for_test, FD_PAIRS};
use specie_prover::signing_domain::{fork_id_at_in, Network, TEST_SCHEDULE_WITH_ACTIVATION};

const PRE_FORK: u32 = 0;
const POST_FORK: u32 = 7;
const ACTIVATION: u64 = 2;

/// Builds the test fork table: regtest activates at `ACTIVATION`, mainnet keeps one entry.
fn table() -> Vec<(u32, u64, u32, Option<u64>)> {
    let rt = Network::Regtest.network_id();
    let v = vec![
        (Network::Mainnet.network_id(), 0, PRE_FORK, None),
        (rt, 0, PRE_FORK, Some(ACTIVATION)),
        (rt, ACTIVATION, POST_FORK, None),
    ];
    assert_eq!(v.len(), FD_PAIRS, "the override must keep the fragment's column count");
    v
}

/// Heights before and at or after the activation resolve to the pre- and post-fork ids.
#[test]
fn the_two_sides_of_an_activation_resolve_to_different_forks() {
    let _g = forge_fork_pairs_for_test(table());
    let rt = Network::Regtest.network_id();

    assert_eq!(fork_id_for_trace(rt, ACTIVATION - 1), PRE_FORK, "the block BEFORE the activation");
    assert_eq!(fork_id_for_trace(rt, ACTIVATION), POST_FORK, "the activation height ITSELF is post-fork");
    assert_eq!(fork_id_for_trace(rt, ACTIVATION + 1), POST_FORK, "and every height after it");

    assert_eq!(
        fork_id_for_trace(Network::Mainnet.network_id(), ACTIVATION + 1),
        PRE_FORK,
        "an activation on ONE network must not move another network's fork"
    );
}

#[test]
fn the_forged_table_reaches_air_worker_threads() {
    let _g = forge_fork_pairs_for_test(table());
    let rt = Network::Regtest.network_id();
    std::thread::scope(|scope| {
        let worker = scope.spawn(|| fork_id_for_trace(rt, ACTIVATION));
        assert_eq!(worker.join().unwrap(), POST_FORK,
            "parallel AIR evaluation must see the same test table as trace construction");
    });
}

/// Revalidating an old block uses the fork of its own height, never the tip's fork.
#[test]
fn revalidating_history_uses_the_blocks_own_fork_not_the_tips() {
    let _g = forge_fork_pairs_for_test(table());
    let rt = Network::Regtest.network_id();

    for h in 0..ACTIVATION {
        assert_eq!(
            fork_id_for_trace(rt, h), PRE_FORK,
            "height {h} is before the activation, so revalidating it must use the PRE-fork id even \
             though the chain is now past height {ACTIVATION}"
        );
    }
    assert_eq!(fork_id_for_trace(rt, 10_000), POST_FORK);
    assert_ne!(PRE_FORK, POST_FORK, "the two sides must differ, or this test asserts nothing");
}

/// The test table agrees with the production schedule lookup rule at every checked height.
#[test]
fn the_override_exercises_the_production_lookup_rule() {
    let _g = forge_fork_pairs_for_test(table());
    let rt = Network::Regtest.network_id();
    let sch: Vec<(u64, u32)> = vec![(0, PRE_FORK), (ACTIVATION, POST_FORK)];
    for h in [0u64, 1, ACTIVATION, ACTIVATION + 1, 10_000] {
        assert_eq!(
            fork_id_for_trace(rt, h), fork_id_at_in(&sch, h),
            "the AIR's pair table and the schedule rule must agree at height {h}"
        );
    }
    assert_eq!(TEST_SCHEDULE_WITH_ACTIVATION.len(), 2);
    assert_eq!(TEST_SCHEDULE_WITH_ACTIVATION[0].0, 0);
    assert!(TEST_SCHEDULE_WITH_ACTIVATION[1].0 > 0);
}


use specie_fold::*;
use specie_prover::header::HEADER_LEN;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::tx_wire;

const RING_DEPTH: usize = 3;

fn cb_body(seed: u32) -> Vec<u8> {
    let emission = 50_000_000u64;
    let cb_owner: Word12 =
        core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1)));
    tx_wire::serialize_producer_body(&[(emission, cb_owner)], &[])
}

/// One fold aggregate over three blocks verifies across a fork activation.
#[test]
fn a_fold_aggregate_spans_an_activation() {
    let _c = Consts24::frozen();

    assert!(std::env::var_os("SPECIE_FOLD_CACHE_DIR").is_none(),
        "the activation circuit must be baked here, not loaded from a production-table dev cache");
    let _g = forge_fork_pairs_for_test(table());
    let mut prover = FoldProver::new_with_ring_depth(1, RING_DEPTH);

    let rt = Network::Regtest.network_id();
    assert_eq!(fork_id_for_trace(rt, 1), PRE_FORK, "block 1 is proved under the pre-activation fork");
    assert_eq!(fork_id_for_trace(rt, 2), POST_FORK, "block 2 is proved under the post-activation fork");
    assert_eq!(fork_id_for_trace(rt, 3), POST_FORK);
    assert_ne!(PRE_FORK, POST_FORK, "or there is no activation to cross");
    let genesis_root = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy = [0u8; HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8]
        .copy_from_slice(&specie_prover::state_machine::BASE_FEE_GENESIS.to_le_bytes());

    let (w1, r1w) = prover.build_block_from_body(&dummy, &cb_body(0xA1), 128)
        .unwrap_or_else(|| panic!("block 1 builds: {:?}", take_last_refusal()));
    let (r1, q1) = (prover.tree_root(), prover.ring_root());
    let h1 = mine_canonicity_header_ring(
        genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1),
        word_bytes12_kb(&w1.public_inputs[42..54]), 0);
    let p1 = prover
        .prove_step(None, &w1, &r1w, &h1.pow_words().unwrap(), 0,
                    Some((&genesis_root[..], &genesis_id)))
        .expect("block 1 (BASE, pre-activation) proves");

    let (w2, r2w) = prover.build_block_from_body(&dummy, &cb_body(0xB2), 128)
        .unwrap_or_else(|| panic!("block 2 builds: {:?}", take_last_refusal()));
    let (r2, q2) = (prover.tree_root(), prover.ring_root());
    let h2 = mine_canonicity_header_ring(
        h1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2),
        word_bytes12_kb(&w2.public_inputs[42..54]), 1);
    let p2 = prover
        .prove_step(Some(&p1), &w2, &r2w, &h2.pow_words().unwrap(), 0, None)
        .expect("block 2 folds onto a PRE-activation parent while itself being POST-activation");

    let (w3, r3w) = prover.build_block_from_body(&dummy, &cb_body(0xC3), 128)
        .unwrap_or_else(|| panic!("block 3 builds: {:?}", take_last_refusal()));
    let (r3, q3) = (prover.tree_root(), prover.ring_root());
    let h3 = mine_canonicity_header_ring(
        h2.id(), word_bytes12_kb(&r3), word_bytes12_kb(&q3),
        word_bytes12_kb(&w3.public_inputs[42..54]), 2);
    let p3 = prover
        .prove_step(Some(&p2), &w3, &r3w, &h3.pow_words().unwrap(), 0, None)
        .expect("block 3 (post-activation) proves");

    assert!(prover.verify(p3), "the aggregate SPANNING the activation verifies");
}
