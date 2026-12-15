//! Checks that the node's wire-derived executionRoot rejects the merged-grouping attack.
//! An attacker's block proof can attest a merged grouping (ops [del X, del Y, out Z] as one 2-in/1-out
//! tx) that the block circuit alone does not rule out. The proof's op-digest then carries tx_index 1
//! on every tx op. A node that decodes the published wire (two txs) recomputes executionRoot with
//! tx_index 1 and 2, gets a different value, and rejects the block. A leaf without tx_index folds to
//! the same value either way, which is why the index must be part of the leaf.
//! Pure computation, no proving. Run with --release.

use specie_prover::air::block_tx24::{public_inputs_msgs, standalone_cb_salt, Op, Seg, PI_FEE};
use specie_prover::exec_root::exec_root_w24::{exec_leaf_12, exec_leaf_12_txbound};
use specie_prover::exec_root::{OP_INPUT_DELETE, OP_OUTPUT_INSERT};
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12, N2};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

fn md_fold(c: &Consts24, leaves: &[Word12]) -> Word12 {
    leaves.iter().fold(ZERO12, |d, leaf| hash_two_n12(c, &d, leaf))
}

#[test]
fn boundary_aware_exec_root_rejects_the_merged_attack() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xC10_5E1);
    let emission = 50u64;
    let (x_amt, y_amt, z_amt) = (100_000u64, 100_000u64, 199_580u64);
    let (ox, sx) = (nd12(&mut r), nd12(&mut r));
    let (oy, sy) = (nd12(&mut r), nd12(&mut r));
    let (oz, sz) = (nd12(&mut r), nd12(&mut r));
    let cx = commitment_of_12(&c, x_amt, &ox, &sx);
    let cy = commitment_of_12(&c, y_amt, &oy, &sy);
    let cz = commitment_of_12(&c, z_amt, &oz, &sz);

    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: x_amt, owner: ox, salt: sx },
        Seg { op: Op::InputDelete, amount: y_amt, owner: oy, salt: sy },
        Seg { op: Op::OutputInsert, amount: z_amt, owner: oz, salt: sz },
    ];
    let prev = specie_prover::air::block_tx24::set_trace_slots(Some(vec![0, 1, 2, 3]));
    let pis = public_inputs_msgs(&c, &ZERO12, &ZERO12, emission, &segs, &[]);
    specie_prover::air::block_tx24::set_trace_slots(prev);
    let proof_op_digest: Word12 = core::array::from_fn(|i| pis[3 * N2 + 6 + i]);
    let merged = md_fold(&c, &[
        exec_leaf_12_txbound(&c, OP_INPUT_DELETE, 1, 1, &cx),
        exec_leaf_12_txbound(&c, OP_INPUT_DELETE, 1, 2, &cy),
        exec_leaf_12_txbound(&c, OP_OUTPUT_INSERT, 1, 3, &cz),
    ]);
    assert_eq!(proof_op_digest, merged, "block_tx24's op-digest IS the merged grouping (tx_index all 1)");
    assert!(3 * N2 + 6 + N2 <= PI_FEE);

    let node_wire = md_fold(&c, &[
        exec_leaf_12_txbound(&c, OP_INPUT_DELETE, 1, 1, &cx),
        exec_leaf_12_txbound(&c, OP_INPUT_DELETE, 2, 2, &cy),
        exec_leaf_12_txbound(&c, OP_OUTPUT_INSERT, 2, 3, &cz),
    ]);

    assert_ne!(
        proof_op_digest, node_wire,
        "CLOSED (option C): the merged-attack proof's executionRoot differs from the node's wire-derived \
         executionRoot ⇒ the node rejects the invalid [A,B] wire"
    );

    let proof_free = md_fold(&c, &[
        exec_leaf_12(&c, OP_INPUT_DELETE, &cx),
        exec_leaf_12(&c, OP_INPUT_DELETE, &cy),
        exec_leaf_12(&c, OP_OUTPUT_INSERT, &cz),
    ]);
    let node_free = proof_free;
    assert_eq!(proof_free, node_free, "boundary-free executionRoot is blind to the split — the hole");
}
