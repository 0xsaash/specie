//! Fold-level test of the history accumulator on a real 3-block chain (feature `history`).
//! The chain is folded through the cyclic circuit with dev FRI on the direct lane. After every step the
//! aggregate's `hist_peaks_latest` public inputs must equal the native frontier from
//! `specie_prover::history_w24` (genesis leaf first, then one leaf per block header id), and
//! `hist_anchor` must equal the native root of the first frontier. The frontier is derived in-circuit
//! with no witness input, so equality shows the circuit reproduces the reference, including the
//! base-step select and the merge schedule (leaf 1 merges
//! with leaf 0 into slot 1; leaf 2 lands in slot 0).
//! The test discriminates a free leaf: feeding the hash gadget the genesis id instead of the block's
//! verified id still proves, but breaks the frontier equality after block 1.
#![cfg(feature = "history")]
use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
use plonky2::recursion::dummy_circuit::cyclic_base_proof;
use specie_fold::canonicity::{CycCanonDirectTargets, HIST_OFF_DIRECT};
use specie_fold::vk::derive_fold_fixed_point;
use specie_fold::config::{C, D, NHO};
use specie_fold::fold_core::hist_frontier_of_agg;
use specie_fold::pipeline::{genesis_id_of, id_groups_kb, make_work24_bundle, mine_canonicity_header, word_bytes12_kb, wrap_real_block_tx24, wrap_real_work24, HP_NBITS};
use specie_fold::testkit::make_real_block_chain24_with;
use specie_prover::history_w24::{leaf, Frontier};
use specie_prover::poseidon2_w24::Consts24;
use specie_prover::state_machine::BASE_FEE_GENESIS;

#[test]
#[ignore = "on-demand direct-circuit history check; production carry and receipt checks run in bridge_regtest_maturation_fold"]
fn direct_fold_chain_frontier_matches_native_every_step() {
    const RW: usize = 12;
    const GW: usize = 16;
    const NBLOCKS: usize = 3;
    let c24 = Consts24::frozen();
    let _dom = specie_fold::testkit::fixture_trace_domain();
    let (net_row, net_id) =
        specie_fold::testkit::fixture_net_row(&specie_fold::network_pins::fixture_genesis_id());
    let (blocks, genesis, _tip) = make_real_block_chain24_with(NBLOCKS, None);
    let genesis_hdr = mine_canonicity_header([0u8; 32], word_bytes12_kb(&genesis), [0u8; 48], 1_000);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let gid = id_groups_kb(&genesis_id);
    let mut prev_id = specie_fold::network_pins::fixture_genesis_id();
    let mut headers = Vec::with_capacity(NBLOCKS);
    for (k, bnd) in blocks.iter().enumerate() {
        let h = mine_canonicity_header(prev_id, word_bytes12_kb(&bnd.pis[12..24]), word_bytes12_kb(&bnd.pis[42..54]), k as u32);
        prev_id = h.id();
        headers.push(h);
    }
    let work_wrap = wrap_real_work24(&make_work24_bundle(HP_NBITS));
    let block_wraps: Vec<_> = blocks.iter().map(wrap_real_block_tx24).collect();
    let (cyc, tgts) = derive_fold_fixed_point(&block_wraps[0].0.common, &work_wrap.0.common);
    let CycCanonDirectTargets { net_sel, network, condition, inner, block, block_vd, work, work_vd, pow_words, verifier_data_target, common: rec_common } = tgts;
    let bf_off = 2 * RW + 3 * GW + 1;
    assert_eq!(
        HIST_OFF_DIRECT,
        bf_off + 4 + specie_fold::canonicity::NET_LIMBS,
        "history PIs follow the parent base-fee four AND the network block's {} limbs",
        specie_fold::canonicity::NET_LIMBS
    );
    let set_bw = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
        let (bd, bp) = &block_wraps[idx];
        pw.set_proof_with_pis_target(&block, bp);
        pw.set_cap_target(&block_vd.constants_sigmas_cap, &bd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(block_vd.circuit_digest, bd.verifier_only.circuit_digest);
        let (wd, wp) = &work_wrap;
        pw.set_proof_with_pis_target(&work, wp);
        pw.set_cap_target(&work_vd.constants_sigmas_cap, &wd.verifier_only.constants_sigmas_cap);
        pw.set_hash_target(work_vd.circuit_digest, wd.verifier_only.circuit_digest);
        for (i, s) in net_sel.iter().enumerate() { pw.set_bool_target(*s, i == net_row); }
        for (i, wd12) in headers[idx].pow_words().unwrap().iter().enumerate() {
            for (k, &limb) in wd12.iter().enumerate() { pw.set_target(pow_words[i * 12 + k], limb); }
        }
    };
    let mut native = Frontier::genesis(&c24, &genesis_id);
    let anchor = native.root(&c24);

    let mut pw = PartialWitness::new();
    pw.set_bool_target(condition, false);
    pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
        &rec_common, &cyc.verifier_only,
        (0..RW).map(|i| (i, genesis[i])).chain((0..GW).map(|g| (2 * RW + g, gid[g])))
            .chain(std::iter::once((bf_off, KoalaBear::from_canonical_u64(BASE_FEE_GENESIS))))
            .chain((0..specie_fold::canonicity::NET_LIMBS).map(|l| {
                let v = if l == 0 { net_id & 0xffff } else { net_id >> 16 };
                (specie_fold::canonicity::NET_OFF_DIRECT + l, KoalaBear::from_canonical_u32(v))
            }))
            .collect(),
    ));
    pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
    set_bw(&mut pw, 0);
    let mut agg = cyc.prove(pw).expect("base step proves with the accumulator wired");
    check_cyclic_proof_verifier_data(&agg, &cyc.verifier_only, &cyc.common).unwrap();
    cyc.verify(agg.clone()).unwrap();
    for k in 0..NBLOCKS {
        if k > 0 {
            let mut pw = PartialWitness::new();
            pw.set_bool_target(condition, true);
            pw.set_proof_with_pis_target(&inner, &agg);
            pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
            set_bw(&mut pw, k);
            agg = cyc.prove(pw).unwrap_or_else(|e| panic!("fold step {k} must prove: {e:?}"));
            cyc.verify(agg.clone()).unwrap();
        }
        native.append(&c24, &leaf(&c24, &headers[k].id())).unwrap();
        let got = hist_frontier_of_agg(&agg, HIST_OFF_DIRECT).unwrap();
        assert_eq!(got.count, k as u64 + 2, "count = height + 1 after block {}", k + 1);
        assert_eq!(got.peaks, native.peaks, "aggregate frontier ≠ native after block {} (slot-by-slot)", k + 1);
        let pi_anchor: [KoalaBear; 12] = core::array::from_fn(|i| agg.public_inputs[HIST_OFF_DIRECT + i]);
        assert_eq!(pi_anchor, anchor, "hist_anchor PI ≠ native root(F_1) after block {}", k + 1);
        assert_eq!(got.root(&c24), native.root(&c24));
        eprintln!("block {}: frontier count {} matches native; anchor ok", k + 1, got.count);
    }
    assert!(native.occupied(2) && !native.occupied(0) && !native.occupied(1));

    use specie_fold::abi::verify_history_receipt_against_pis;
    use specie_prover::history_w24::{prove, MemStore};
    let mut store = MemStore::new();
    store.push(&c24, leaf(&c24, &genesis_id));
    for h in &headers { store.push(&c24, leaf(&c24, &h.id())); }
    let ser = |h: &specie_prover::header::Header| -> [u8; specie_prover::header::HEADER_LEN] { h.serialize() };
    let all_headers: Vec<[u8; specie_prover::header::HEADER_LEN]> = std::iter::once(ser(&genesis_hdr)).chain(headers.iter().map(ser)).collect();
    assert_eq!(
        verify_history_receipt_against_pis(
            &agg.public_inputs, HIST_OFF_DIRECT, specie_prover::signing_domain::Network::Regtest,
            0, &all_headers[0], &prove(&store, 0).unwrap().path,
        ).unwrap_err(),
        9,
        "the stand-in's id is not the pinned genesis leaf, so a height-0 receipt must be refused, not accepted"
    );
    for h in 1..=NBLOCKS as u64 {
        let p = prove(&store, h).unwrap();
        let id = verify_history_receipt_against_pis(&agg.public_inputs, HIST_OFF_DIRECT, specie_prover::signing_domain::Network::Regtest, h, &all_headers[h as usize], &p.path)
            .unwrap_or_else(|rc| panic!("receipt for height {h} must verify (rc {rc})"));
        assert_eq!(id, headers[h as usize - 1].id(), "the receipt must resolve to the header at that height");
    }
    let p1 = prove(&store, 1).unwrap();
    assert_eq!(verify_history_receipt_against_pis(&agg.public_inputs, HIST_OFF_DIRECT, specie_prover::signing_domain::Network::Regtest, 4, &all_headers[3], &[]).unwrap_err(), 7);
    assert_eq!(verify_history_receipt_against_pis(&agg.public_inputs, HIST_OFF_DIRECT, specie_prover::signing_domain::Network::Regtest, 1, &all_headers[1], &p1.path[..p1.path.len() - 1]).unwrap_err(), 8);
    assert_eq!(verify_history_receipt_against_pis(&agg.public_inputs, HIST_OFF_DIRECT, specie_prover::signing_domain::Network::Regtest, 1, &all_headers[3], &p1.path).unwrap_err(), 9, "recent header at an older claimed height (burial bypass)");
    assert_eq!(verify_history_receipt_against_pis(&agg.public_inputs, HIST_OFF_DIRECT, specie_prover::signing_domain::Network::Regtest, 1, &all_headers[2], &p1.path).unwrap_err(), 9);
    eprintln!("receipts: 4 verified, 4 negatives rejected (7/8/9/9)");
}
