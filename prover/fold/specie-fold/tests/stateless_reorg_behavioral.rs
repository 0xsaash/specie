//! Behavioral statelessness check for `fold_stateless`, which makes folding reorg-safe.
//! `fold_stateless` is a pure function of (prev_agg, header, body, bundle). The test folds block 2
//! onto the same aggregate twice, advancing the adapter's live state tree by one block in between,
//! and requires identical public inputs. It complements `ci/check_stateless_seam.sh`, which only
//! checks that the core module has no state fields. Release mode, dev FRI.

use specie_fold::testkit::Sm;
use specie_fold::*;
use specie_prover::hash::bridge_root_12;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::tx_wire;

const CLASS: usize = 128;
const RING_DEPTH: usize = 3;

fn hdr_tmpl() -> [u8; specie_prover::header::HEADER_LEN] {
    let mut t = [0u8; specie_prover::header::HEADER_LEN];
    t[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&specie_prover::state_machine::BASE_FEE_GENESIS.to_le_bytes());
    t
}

#[test]
fn fold_stateless_is_pure_and_reorg_safe_dev_fri() {
    // The signing domain is network-specific and the prover builds for regtest; a fixture that
    // omits it signs under the mainnet default and its body is refused at the signature gate.
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0x5E00_0722);
    let emission = specie_prover::state_machine::EMISSION_INITIAL;
    let mut prover = FoldProver::new_with_ring_depth(1, RING_DEPTH);
    let genesis_root: Word12 = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let build_block = |prover: &mut FoldProver, r: &mut Sm, h: u64, prev_id: [u8; 32]| {
        let body = tx_wire::serialize_producer_body(&vec![(emission, r.word())], &[]);
        let body = prover.place_body(&body, CLASS).expect("reference placement");
        let bundle = prover.derive_bundle_from_body(&body, h, CLASS).expect("derive bundle");
        let (wrap, _ring) = prover.build_block_from_body(&hdr_tmpl(), &body, CLASS).expect("build block");
        let (r_new, q_new) = (prover.tree_root(), prover.ring_root());
        let op_digest: [_; 12] =
            core::array::from_fn(|i| wrap.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]);
        let br = bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &op_digest);
        let hdr = mine_canonicity_header_ring_bridge(
            prev_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new),
            word_bytes12_kb(&wrap.public_inputs[42..54]), word_bytes12_kb(&br), (h - 1) as u32,
        );
        (hdr, body, bundle)
    };

    let (hdr1, body1, bundle1) = build_block(&mut prover, &mut r, 1, genesis_id);
    let agg1 = prover
        .fold_stateless(None, &hdr1.serialize(), &body1, &bundle1, CLASS)
        .expect("block 1 base fold");
    assert!(prover.verify(agg1.clone()), "agg1 (base) must verify");
    let id1 = genesis_id_of(&hdr1);

    let (hdr2, body2, bundle2) = build_block(&mut prover, &mut r, 2, id1);

    let agg2_first = prover
        .fold_stateless(Some(&agg1), &hdr2.serialize(), &body2, &bundle2, CLASS)
        .expect("block 2 onto agg1 (first)");
    assert!(prover.verify(agg2_first.clone()), "agg2 (first) must verify");

    let id2 = genesis_id_of(&hdr2);
    let _ = build_block(&mut prover, &mut r, 3, id2);

    let agg2_second = prover
        .fold_stateless(Some(&agg1), &hdr2.serialize(), &body2, &bundle2, CLASS)
        .expect("block 2 onto agg1 (second, after the adapter advanced)");
    assert!(prover.verify(agg2_second.clone()), "agg2 (second) must verify");

    assert_eq!(
        agg2_first.public_inputs, agg2_second.public_inputs,
        "fold_stateless is NOT pure — the adapter's advanced live tree changed a fold-onto-agg1 result (statelessness violated)"
    );
}
