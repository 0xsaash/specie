use specie_fold::*;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use p3_field::AbstractField;
use p3_koala_bear::KoalaBear;

// Parent-triple fee fixture for the classed fold.
// Builds the classed fold setup once, then folds a two-block chain whose second block was built
// against either its real parent (fee, occupancy) triple or genesis's forged one.
// The honest chain must prove and verify; the forged parent must be rejected by the circuit's weld
// between the block's parent triple and the triple carried from the previous step.
/// Returns whether the fold step verifies for [honest parent, forged parent].
pub fn parent_fee_verdicts() -> [bool; 2] {
    use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
    use plonky2::recursion::dummy_circuit::cyclic_base_proof;
    const RW: usize = 12;
    const GW: usize = 16;
    const NBLOCKS: usize = 2;
    let ring_depth = specie_prover::ring_w24::RING_DEPTH;
    let _dom = fixture_trace_domain();

    let classes = SIG_CLASSES;
    let mut class_commons = Vec::with_capacity(classes.len());
    let mut block_wrap_vds = Vec::with_capacity(classes.len());
    let mut class_sample_proofs = Vec::with_capacity(classes.len());
    let mut canonical_preproc: Vec<[p3_koala_bear::KoalaBear; 8]> = Vec::with_capacity(classes.len());
    for &segs in &classes {
        let (blocks, _g, _t) = make_real_wots_chain24_ntx(1, class_ntx(segs));
        canonical_preproc.push(blocks[0].proof.commitments.preprocessed.into());
        let (d, p) = wrap_wots_class(segs, &blocks[0]);
        class_commons.push(d.common.clone());
        block_wrap_vds.push(d.verifier_only.clone());
        class_sample_proofs.push(p);
    }
    let work_bundle = make_work24_bundle(HP_NBITS);
    let (work_data, work_proof) = wrap_real_work24(&work_bundle);
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let (ring_data, ring_canonical_preproc) = {
        let sample_leaf: specie_prover::poseidon2_w24::Word12 = core::array::from_fn(|i| specie_prover::poseidon2::F::new(i as u32 + 1));
        let (rb, _q) = specie_fold::prove::ring_wrap_bundle(&c24, &specie_prover::ring_w24::CoinbaseRing::new_with_depth(c24.clone(), ring_depth), core::slice::from_ref(&sample_leaf), 0);
        let rcp: [p3_koala_bear::KoalaBear; 8] = rb.proof.commitments.preprocessed.into();
        (wrap_real_ring24(&rb).0, rcp)
    };
    let class_set = ClassSet { block_wrap_vds, work_wrap_vd: work_data.verifier_only.clone(), ring_wrap_vd: ring_data.verifier_only.clone(), canonical_preproc, ring_canonical_preproc };

    let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c24);
    let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c24);
    let lock_s = make_one_composed_lock24().0;
    let rel_s = make_one_composed_release24_bridged().0;
    let reg_s = make_one_composed_register24().0;
    let agg = make_identity_bridge_aggregate(&lock_s, &rel_s, &reg_s, &reg_genesis, &null_genesis);
    let bridge = specie_fold::canonicity::BridgeClassedInputs { agg_common: &agg.0.common, agg_vd: &agg.0.verifier_only, reg_genesis, null_genesis };
    let native_br = specie_prover::hash::bridge_root_12(&c24, &reg_genesis, &null_genesis, &specie_prover::poseidon2_w24::ZERO12);
    let br_bytes = word_bytes12_kb(&native_br);

    let (cyc, tgts) = derive_fold_fixed_point_classed(&class_commons, &work_data.common, &ring_data.common, &class_set, ring_depth, Some(&bridge));
    let CycCanonClassedTargets { condition, inner, bridge_agg, ring, q_initial: _q, class_sel, net_sel, network, class_blocks, work, pow_words, verifier_data_target, common: rec_common } = tgts;
    let agg_t = bridge_agg.expect("Some(bridge) ⇒ bridge_agg target");
    let bf_inner_off = (2 * RW + 3 * GW + 1) + 6 * RW;

    [false, true].map(|forged_parent| {
        let n_txs = [class_ntx(128), class_ntx(128)];
        let (blocks, genesis, _tip) = make_real_wots_chain24_mixed_with(&n_txs, if forged_parent { Some(1) } else { None });
        let block_wraps: Vec<_> = blocks.iter().map(|b| wrap_wots_class(128, b)).collect();
        let mut prev_id = specie_fold::network_pins::live_genesis_id(true);
        let mut headers = Vec::with_capacity(NBLOCKS);
        let mut kat_ring = specie_prover::ring_w24::CoinbaseRing::new_with_depth(c24.clone(), ring_depth);
        let mut ring_wraps = Vec::with_capacity(NBLOCKS);
        let mut ring_paths = Vec::with_capacity(NBLOCKS);
        for (k, bnd) in blocks.iter().enumerate() {
            let ccb: specie_prover::poseidon2_w24::Word12 = core::array::from_fn(|i| bnd.pis[2 * RW + 2 + i]);
            let hh = (k + 1) as u64;
            let (rb, q_new) = specie_fold::prove::ring_wrap_bundle(&c24, &kat_ring, core::slice::from_ref(&ccb), hh);
            ring_wraps.push(wrap_real_ring24(&rb).1);
            let kat_slot = kat_ring.slot_of(hh);
            ring_paths.push(kat_ring.path(kat_slot));
            kat_ring.push(kat_slot, core::slice::from_ref(&ccb));
            let h = specie_fold::pipeline::mine_canonicity_header_ring_bridge(prev_id, word_bytes12_kb(&bnd.pis[12..24]), word_bytes12_kb(&q_new), word_bytes12_kb(&bnd.pis[42..54]), br_bytes, k as u32);
            prev_id = h.id();
            headers.push(h);
        }
    
        let set_common = |pw: &mut PartialWitness<KoalaBear>, idx: usize| {
            for (i, s) in class_sel.iter().enumerate() { pw.set_bool_target(*s, i == 0); }
            {
                let (row, _) = fixture_net_row(&specie_fold::network_pins::live_genesis_id(true));
                for (i, s) in net_sel.iter().enumerate() { pw.set_bool_target(*s, i == row); }
            }
            pw.set_proof_with_pis_target(&class_blocks[0], &block_wraps[idx].1);
            let words = headers[idx].pow_words().unwrap();
            specie_fold::fold_core::set_work_witness(pw, &work, specie_fold::fold_core::nbits_from_pow_words(&words));
            specie_fold::fold_core::set_ring_witness(pw, &ring, &ring_wraps[idx].public_inputs, &ring_paths[idx]);
            pw.set_proof_with_pis_target(&agg_t, &agg.1);
            for (i, wd12) in headers[idx].pow_words().unwrap().iter().enumerate() {
                for (k, &limb) in wd12.iter().enumerate() { pw.set_target(pow_words[i * 12 + k], limb); }
            }
        };
        let bfg = specie_prover::state_machine::BASE_FEE_GENESIS;
        let fixture_gid = specie_fold::network_pins::live_genesis_id(true);
        let gid_groups = id_groups_kb(&fixture_gid);
        let (net_row, net_id) = fixture_net_row(&fixture_gid);
        let q_genesis = specie_prover::ring_w24::q_genesis_at(&c24, ring_depth);
        let qi_off = 2 * RW + 3 * GW + 1;
    
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, false);
        pw.set_proof_with_pis_target::<C, D, NHO>(&inner, &cyclic_base_proof(
            &rec_common, &cyc.verifier_only,
            (0..RW).map(|i| (i, genesis[i]))
                .chain((0..GW).map(|g| (2 * RW + g, gid_groups[g])))
                .chain((0..RW).map(|i| (qi_off + i, q_genesis[i])))
                .chain((0..RW).map(|i| (qi_off + 2 * RW + i, reg_genesis[i])))
                .chain((0..RW).map(|i| (qi_off + 4 * RW + i, null_genesis[i])))
                .chain(std::iter::once((bf_inner_off, KoalaBear::from_canonical_u64(bfg))))
                .chain((0..specie_fold::canonicity::NET_LIMBS).map(|l| {
                    let v = if l == 0 { net_id & 0xffff } else { net_id >> 16 };
                    (specie_fold::canonicity::NET_OFF_CLASSED + l, KoalaBear::from_canonical_u32(v))
                }))
                .collect(),
        ));
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_common(&mut pw, 0);
        let base = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cyc.prove(pw))) {
            Ok(Ok(p)) => p,
            other => panic!("parent-fee fixture base step must prove for forged_parent={forged_parent}: {other:?}"),
        };
        check_cyclic_proof_verifier_data(&base, &cyc.verifier_only, &cyc.common).unwrap();
        assert!(cyc.verify(base.clone()).is_ok(), "parent-fee fixture base step must verify");
    
        let mut pw = PartialWitness::new();
        pw.set_bool_target(condition, true);
        pw.set_proof_with_pis_target(&inner, &base);
        pw.set_verifier_data_target(&verifier_data_target, &cyc.verifier_only);
        set_common(&mut pw, 1);
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cyc.prove(pw))) {
            Ok(Ok(p)) => cyc.verify(p).is_ok(),
            _ => false,
        }
    })
}
