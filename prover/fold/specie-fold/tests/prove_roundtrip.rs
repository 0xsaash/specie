//! Round-trip test for the fold prover's single-step API.
//! Builds a two-block class-128 chain with coinbase-ring wraps and headers, proves it through
//! `FoldProver::prove_step`, and checks that the resulting aggregate is accepted by the C-ABI
//! `specie_verify_aggregate` against the consensus values a KAT fixture would carry. This shows
//! the extracted prover reproduces the fixture builder's result. Runs at dev FRI (fast).

use specie_fold::*;

#[test]
fn prove_step_roundtrip_dev_fri() {
    use specie_prover::header::target_from_nbits;
    use specie_prover::mmr::{add_work, work_from_target};

    let _dom = specie_fold::testkit::fixture_trace_domain();
    let prover = FoldProver::new(1);

    let n_txs = [class_ntx(128), class_ntx(128)];
    let (blocks, genesis, _tip) = make_real_wots_chain24_mixed(&n_txs);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let mut ring = specie_prover::ring_w24::CoinbaseRing::new(c24.clone());
    let mut prev_id = specie_fold::network_pins::fixture_genesis_id();
    let mut headers = Vec::with_capacity(blocks.len());
    let mut ring_witnesses = Vec::with_capacity(blocks.len());
    for (k, bnd) in blocks.iter().enumerate() {
        let ccb: specie_prover::poseidon2_w24::Word12 = core::array::from_fn(|i| bnd.pis[26 + i]);
        let hh = (k + 1) as u64;
        let slot = ring.slot_of(hh);
        let q = ring.root();
        let old = ring.leaf(slot);
        let path = ring.path(slot);
        ring.push(slot, core::slice::from_ref(&ccb));
        let q_new = ring.root();
        let statement = specie_prover::air::ring24::public_inputs(&old, &ring.leaf(slot), &q, &q_new, slot as u64);
        ring_witnesses.push((statement, path));
        let h = mine_canonicity_header_ring(prev_id, word_bytes12_kb(&bnd.pis[12..24]), word_bytes12_kb(&q_new), word_bytes12_kb(&bnd.pis[42..54]), k as u32);
        prev_id = h.id();
        headers.push(h);
    }
    let block_wraps: Vec<_> = blocks.iter().map(|b| wrap_wots_class(128, b).1).collect();

    let pw0 = headers[0].pow_words().unwrap();
    let p1 = prover.prove_step_with_ring_path(None, &block_wraps[0], &ring_witnesses[0].0, &ring_witnesses[0].1, &pw0, 0, Some((&genesis, &genesis_id))).expect("prove_step base");

    let pw1 = headers[1].pow_words().unwrap();
    let empty_path = specie_prover::ring_w24::CoinbaseRing::new(c24).path(ring.slot_of(2));
    assert_ne!(empty_path, ring_witnesses[1].1);
    let stale = prover.prove_step_with_ring_path(Some(&p1), &block_wraps[1],
        &ring_witnesses[1].0, &empty_path, &pw1, 0, None);
    assert_eq!(stale.err(), Some(ProveError::ProveFailed));
    let p2 = prover.prove_step_with_ring_path(Some(&p1), &block_wraps[1], &ring_witnesses[1].0, &ring_witnesses[1].1, &pw1, 0, None).expect("prove_step fold");

    assert!(prover.verify(p2.clone()), "aggregate must verify under the fold VK");

    let agg = encode_aggregate(&p2);
    let decoded = prover.decode_aggregate(&agg).expect("SAGG must decode");
    assert_eq!(decoded, p2, "decode_aggregate must invert encode_aggregate");
    assert_eq!(encode_aggregate(&decoded), agg, "re-encode must be byte-identical");

    let target = target_from_nbits(HP_NBITS).unwrap();
    let per_block_work = work_from_target(&target);
    let mut cum = [0u8; 32];
    for _ in 0..blocks.len() {
        cum = add_work(&cum, &per_block_work);
    }
    let vk_bytes = prover.vk_bytes();
    let tip = headers.last().unwrap();
    let tip_bytes = tip.serialize();
    let groot = word_bytes12_kb(&genesis);

    let rc = unsafe {
        specie_verify_aggregate(
            vk_bytes.as_ptr(),
            vk_bytes.len(),
            tip_bytes.as_ptr(),
            blocks.len() as u64,
            cum.as_ptr(),
            groot.as_ptr(),
            genesis_id.as_ptr(),
            agg.as_ptr(),
            agg.len(),
        )
    };
    assert_eq!(rc, 0, "specie_verify_aggregate must accept the extracted aggregate (rc {rc})");
}
