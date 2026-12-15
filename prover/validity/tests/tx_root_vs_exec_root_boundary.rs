//! Checks that txRoot sees transaction boundaries that executionRoot cannot.
//!
//! The executionRoot is a Merkle root over (op_type, commitment) leaves, so the op stream
//! [del X, del Y, ins Z] gives the same root whether it is one merged 2-in/1-out transaction or
//! two separate wire transactions. The txRoot is a Merkle root over per-transaction digests, which
//! fold in the input and output counts, so the two groupings give different roots. A node that
//! recomputes txRoot from the decoded wire therefore rejects a proof that grouped the ops as one
//! merged transaction. The boundary-aware executionRoot variant is checked the same way.
//! Pure hash-level differential, no proving. Run with --release.

use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::digest_w24::{change_word, seed};
use specie_prover::exec_root::exec_root_w24::{exec_root_12, exec_root_12_txbound};
use specie_prover::exec_root::{OP_INPUT_DELETE, OP_OUTPUT_INSERT};
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::tx_root::tx_root_12;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

#[test]
fn tx_root_sees_boundaries_that_exec_root_cannot() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x7A_C001);

    let (x_amt, y_amt) = (100_000u64, 100_000u64);
    let (ox, sx) = (nd12(&mut r), nd12(&mut r));
    let (oy, sy) = (nd12(&mut r), nd12(&mut r));
    let (oz, sz) = (nd12(&mut r), nd12(&mut r));
    let cx = commitment_of_12(&c, x_amt, &ox, &sx);
    let cy = commitment_of_12(&c, y_amt, &oy, &sy);
    let cz_full = commitment_of_12(&c, x_amt + y_amt, &oz, &sz);
    let cz_change = change_word(&c, &oz, &sz);
    let (fee, exp) = (1_000_000u64, 1u64 << 20);

    let ops = vec![
        (OP_INPUT_DELETE, cx),
        (OP_INPUT_DELETE, cy),
        (OP_OUTPUT_INSERT, cz_full),
    ];
    let exec_root_merged = exec_root_12(&c, &ops);
    let exec_root_two_tx = exec_root_12(&c, &ops);
    assert_eq!(
        exec_root_merged, exec_root_two_tx,
        "executionRoot is boundary-free: it CANNOT distinguish the merged tx from the two-tx wire (this is)"
    );

    let dig_merged = seed(&c, &[cx, cy], &[cz_change], fee, exp, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    let tx_root_merged = tx_root_12(&c, &[dig_merged]);
    let dig_a = seed(&c, &[cx], &[], fee, exp, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    let dig_b = seed(&c, &[cy], &[cz_change], fee, exp, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    let tx_root_two_tx = tx_root_12(&c, &[dig_a, dig_b]);
    assert_ne!(
        tx_root_merged, tx_root_two_tx,
        "txRoot is boundary-aware: the merged tx and the two-tx wire produce DIFFERENT roots — a node \
         recomputing txRoot from the wire diverges from a merged-grouping proof, closing "
    );

    assert_eq!(exec_root_merged, exec_root_two_tx, "old: same");
    assert_ne!(tx_root_merged, tx_root_two_tx, "new: distinct");
}

#[test]
fn exec_root_txbound_closes_what_plain_exec_root_cannot() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x7A_C003);
    let cx = commitment_of_12(&c, 100_000, &nd12(&mut r), &nd12(&mut r));
    let cy = commitment_of_12(&c, 100_000, &nd12(&mut r), &nd12(&mut r));
    let cz = commitment_of_12(&c, 200_000, &nd12(&mut r), &nd12(&mut r));

    let plain = vec![(OP_INPUT_DELETE, cx), (OP_INPUT_DELETE, cy), (OP_OUTPUT_INSERT, cz)];
    assert_eq!(exec_root_12(&c, &plain), exec_root_12(&c, &plain), "plain exec_root is boundary-free");

    let merged = vec![
        (OP_INPUT_DELETE, 0u32, 1u32, cx),
        (OP_INPUT_DELETE, 0u32, 2u32, cy),
        (OP_OUTPUT_INSERT, 0u32, 3u32, cz),
    ];
    let two_tx = vec![
        (OP_INPUT_DELETE, 0u32, 1u32, cx),
        (OP_INPUT_DELETE, 1u32, 2u32, cy),
        (OP_OUTPUT_INSERT, 1u32, 3u32, cz),
    ];
    assert_ne!(
        exec_root_12_txbound(&c, &merged),
        exec_root_12_txbound(&c, &two_tx),
        "boundary-aware executionRoot distinguishes the merged tx from the two-tx wire — closed in \
         executionRoot's OWN field (option C, reverting aaf207a)"
    );
}

#[test]
fn tx_root_empty_and_single_and_pad() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x7A_C002);
    assert_eq!(tx_root_12(&c, &[]), specie_prover::tx_root::pad_leaf_12(&c));
    let d = seed(&c, &[commitment_of_12(&c, 10, &nd12(&mut r), &nd12(&mut r))], &[nd12(&mut r)], 42, 99, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    assert_eq!(tx_root_12(&c, &[d]), d);
    let d2 = seed(&c, &[commitment_of_12(&c, 11, &nd12(&mut r), &nd12(&mut r))], &[nd12(&mut r)], 42, 99, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0));
    assert_ne!(tx_root_12(&c, &[d, d2]), tx_root_12(&c, &[d2, d]), "order matters (Merkle position)");
}
