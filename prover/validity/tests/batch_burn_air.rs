//! STARK prove/verify and soundness of `BatchBurnAttestAir` (49 public inputs).
//! Honest batches of 1, 4, and 32 burns prove, and the digest matches the native fold.
//! A 4-burn batch that includes the 21,249 / 21,250 rounding pair rejects a tampered
//! `batch_digest`, a forged count, a forged `chain_id`, a reordered digest, a gross
//! bump of 21,249 to 21,250 against the honest trace, a nonzero cell on an inactive row,
//! a non-monotone active gap, and an all-inactive `b_cnt = 0` trace.

mod common;

use p3_field::AbstractField;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::{prove, verify};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::bridge_verify::{
    batch_statement_digest, build_batch_trace_and_pis, BatchBurnAttestAir, BatchBurnWitness,
    BATCH_BURN_ROWS, BATCH_NUM_PIS, BATCH_PI_CHAIN, BATCH_PI_COUNT, BATCH_PI_DIGEST, BATCH_WIDTH,
    BB_ACTIVE_COL,
};
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() % 0x7F00_0001))
}

fn mk_burns(r: &mut SmallRng, n: usize) -> Vec<BatchBurnWitness> {
    (0..n)
        .map(|i| BatchBurnWitness {
            gross_amount: 21_084 + (i as u64) * 13_579,
            dest_owner: nd12(r),
            burn_id: nd12(r),
        })
        .collect()
}

#[test]
fn batch_burn_stark_proves_and_verifies_for_1_4_and_32_burns() {
    let c = Consts24::frozen();
    let cfg = make_config();
    let air = BatchBurnAttestAir { c: c.clone() };
    let mut r = SmallRng::seed_from_u64(0xB47C_0001);
    let chain_id = nd12(&mut r);
    let anchor = nd12(&mut r);
    let burn_contract = nd12(&mut r);

    for b_cnt in [1usize, 4, 32] {
        let burns = mk_burns(&mut r, b_cnt);
        let (trace, pis_struct) =
            build_batch_trace_and_pis(&c, chain_id, anchor, burn_contract, &burns);
        let pis = pis_struct.to_pis();
        assert_eq!(pis.len(), BATCH_NUM_PIS);
        assert_eq!(pis.len(), 49);
        assert_eq!(pis_struct.batch_count, b_cnt as u32);

        let items: Vec<_> = burns.iter().map(|b| b.to_item(&c, &chain_id)).collect();
        assert_eq!(pis_struct.batch_digest, batch_statement_digest(&c, &items));

        common::assert_proves(
            &format!("BatchBurnAttestAir b_cnt={b_cnt} constraints"),
            common::constraint_outcome(&air, &trace, &pis),
        );
        let proof = prove(&cfg, &air, trace, &pis);
        verify(&cfg, &air, &proof, &pis)
            .unwrap_or_else(|e| panic!("BatchBurnAttestAir STARK verify failed for b_cnt={b_cnt}: {e:?}"));
    }
}

#[test]
fn batch_burn_soundness_rejects_pi_and_witness_mutations() {
    let c = Consts24::frozen();
    let air = BatchBurnAttestAir { c: c.clone() };
    let mut r = SmallRng::seed_from_u64(0xB47C_0002);
    let chain_id = nd12(&mut r);
    let anchor = nd12(&mut r);
    let burn_contract = nd12(&mut r);

    let mut burns = mk_burns(&mut r, 4);
    burns[0].gross_amount = 21_249;
    burns[1].gross_amount = 21_250;
    let (trace, pis_struct) =
        build_batch_trace_and_pis(&c, chain_id, anchor, burn_contract, &burns);
    let pis = pis_struct.to_pis();
    common::assert_proves("4-burn control", common::constraint_outcome(&air, &trace, &pis));

    let mut bad_digest = pis.clone();
    bad_digest[BATCH_PI_DIGEST] += F::one();
    common::assert_constraint_rejected(
        "forged batch_digest PI must reject",
        common::constraint_outcome(&air, &trace, &bad_digest),
    );

    for forged_cnt in [0u32, 3, 5] {
        let mut bad_cnt = pis.clone();
        bad_cnt[BATCH_PI_COUNT] = F::new(forged_cnt);
        common::assert_constraint_rejected(
            &format!("forged b_cnt={forged_cnt} must reject"),
            common::constraint_outcome(&air, &trace, &bad_cnt),
        );
    }

    let mut bad_chain = pis.clone();
    bad_chain[BATCH_PI_CHAIN] += F::one();
    common::assert_constraint_rejected(
        "forged chain_id PI must reject",
        common::constraint_outcome(&air, &trace, &bad_chain),
    );

    let mut swapped = burns.clone();
    swapped.swap(0, 1);
    let (_, swapped_pis) = build_batch_trace_and_pis(&c, chain_id, anchor, burn_contract, &swapped);
    assert_ne!(swapped_pis.batch_digest, pis_struct.batch_digest);
    common::assert_constraint_rejected(
        "reordered batch_digest must reject",
        common::constraint_outcome(&air, &trace, &swapped_pis.to_pis()),
    );

    let mut bumped = burns.clone();
    bumped[0].gross_amount = 21_250;
    let (_, bumped_pis) = build_batch_trace_and_pis(&c, chain_id, anchor, burn_contract, &bumped);
    assert_ne!(bumped_pis.batch_digest, pis_struct.batch_digest);
    common::assert_constraint_rejected(
        "21,249 vs 21,250 gross mismatch must reject",
        common::constraint_outcome(&air, &trace, &bumped_pis.to_pis()),
    );

    for col in [2usize, 3, 36, 48] {
        let mut vals = trace.values.clone();
        vals[10 * BATCH_WIDTH + col] = F::one();
        let patched = RowMajorMatrix::new(vals, BATCH_WIDTH);
        common::assert_constraint_rejected(
            &format!("nonzero col {col} on inactive row must reject"),
            common::constraint_outcome(&air, &patched, &pis),
        );
    }

    let mut vals = trace.values.clone();
    vals[5 * BATCH_WIDTH + BB_ACTIVE_COL] = F::one();
    let patched = RowMajorMatrix::new(vals, BATCH_WIDTH);
    common::assert_constraint_rejected(
        "non-monotone active gap must reject",
        common::constraint_outcome(&air, &patched, &pis),
    );

    let mut vals0 = trace.values.clone();
    for row in 0..BATCH_BURN_ROWS {
        vals0[row * BATCH_WIDTH + BB_ACTIVE_COL] = F::zero();
    }
    let mut pis0 = pis.clone();
    pis0[BATCH_PI_COUNT] = F::zero();
    let patched0 = RowMajorMatrix::new(vals0, BATCH_WIDTH);
    common::assert_constraint_rejected(
        "all-inactive b_cnt=0 trace must reject",
        common::constraint_outcome(&air, &patched0, &pis0),
    );
}
