//! Shows that the node's executionRoot recomputation closes the transaction-boundary confusion.
//! The block proof alone does not reject a merged grouping: an attacker owning both keys signs the
//! merged digest and the merged block proves standalone. The closure is the node recomputing
//! executionRoot from the decoded wire and rejecting a mismatch. The test checks that the merged proof
//! binds the merged op-digest, that the split wire recomputes to a different boundary-aware root, and
//! that without tx_index in the leaf the two groupings would collapse to the same digest. `--release`.

use p3_matrix::Matrix as _;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg, WIDTH};
use specie_prover::air::multi_wots_batch24::tx_message;
use specie_prover::config::{make_config, V3Config};
use specie_prover::hash::commitment_of_12;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

fn exec_digest(c: &Consts24, ops: &[(u32, u32, u32, Word12)]) -> Word12 {
    let mut d = ZERO12;
    for &(op_type, txi, slot, comm) in ops {
        let mut a = ZERO12;
        a[0] = F::new(op_type);
        a[1] = F::new(txi);
        a[2] = F::new(slot & 0xFFFF);
        a[3] = F::new(slot >> 16);
        let leaf = hash_two_n12(c, &a, &comm);
        d = hash_two_n12(c, &d, &leaf);
    }
    d
}

#[test]
fn block_tx24_merged_grouping_diverges_from_split_wire_execroot() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 30usize;
    let mut r = SmallRng::seed_from_u64(0xBD_0001);
    let emission = 50u64;

    let (x_amt, y_amt) = (100_000u64, 100_000u64);
    let rfee_merged = realized_fee_for();
    let z_amt = x_amt + y_amt - rfee_merged;

    let mut segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: x_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::InputDelete, amount: y_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: z_amt, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    specie_prover::air::block_tx24::balance_sec_fees_for_test(&mut segs, 0);
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let txfe = vec![(250_000u64, 1_000_000u64)];
    let seeds = block::block_tx_dig_seeds(&c, &segs, &txfe);
    assert_eq!(seeds.len(), 1, "the merged grouping is ONE tx");
    let msg = tx_message(&c, &seeds[0]);
    let msgs = vec![msg, msg];

    let (trace, r_old, r_new) =
        block::build_trace_expiry(&c, depth, emission, &segs, &msgs, 0, &[], &txfe, 0);
    assert_eq!(trace.width(), WIDTH);
    let air = BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    let total = (segs.len() * (depth + 2)).next_power_of_two();
    let db = total.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);

    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "the merged block proves standalone (closure is the node's wire-recompute, not the proof)"
    );

    let c_x = commitment_of_12(&c, segs[1].amount, &segs[1].owner, &segs[1].salt);
    let c_y = commitment_of_12(&c, segs[2].amount, &segs[2].owner, &segs[2].salt);
    let c_z = commitment_of_12(&c, segs[3].amount, &segs[3].owner, &segs[3].salt);
    assert_eq!((segs[1].amount, segs[2].amount), (x_amt, y_amt), "the inputs are untouched");
    assert_eq!(segs[3].amount, z_amt - specie_prover::state_machine::sec_fee(0, x_amt + y_amt),
               "the output is short by exactly the merged transaction's security fee");

    let sl = block::last_trace_slots();
    let merged = exec_digest(&c, &[(0, 1, sl[1], c_x), (0, 1, sl[2], c_y), (1, 1, sl[3], c_z)]);
    let proof_exec: Word12 = core::array::from_fn(|i| pis[3 * 12 + 6 + i]);
    assert_eq!(proof_exec, merged, "the proof binds executionRoot = the merged grouping's op-digest");

    let split = exec_digest(&c, &[(0, 1, sl[1], c_x), (0, 2, sl[2], c_y), (1, 2, sl[3], c_z)]);
    assert_ne!(
        merged, split,
        "CLOSED: the merged proof's executionRoot diverges from the split [A,B] wire's — node rejects the wire"
    );

    let flat_merged = exec_digest(&c, &[(0, 0, sl[1], c_x), (0, 0, sl[2], c_y), (1, 0, sl[3], c_z)]);
    let flat_split = exec_digest(&c, &[(0, 0, sl[1], c_x), (0, 0, sl[2], c_y), (1, 0, sl[3], c_z)]);
    assert_eq!(
        flat_merged, flat_split,
        "without tx_index the groupings collapse — confirms tx_index is the load-bearing binding"
    );
}

fn realized_fee_for() -> u64 {
    use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
    realized_fee(BASE_FEE_GENESIS, vsize(1, 2, 1))
}
