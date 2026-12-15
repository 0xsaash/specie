//! Regtest ring-depth-3 maturation, native history carries and authenticated receipts.
//! All nine blocks fold through the adapter. Base, ordinary-fold and maturation steps also run
//! statelessly and the verified public inputs are compared. Forged matured preimages and
//! mismatched ring proofs must be rejected by the maturation weld.

#[cfg(feature = "history")]
#[path = "common/history_chain.rs"]
mod history_chain;
mod common;
use common::*;
use specie_fold::testkit::Sm;
use specie_fold::*;
use specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST;
use specie_prover::hash::bridge_root_12;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::tx_wire;

const CLASS: usize = 128;
const RING_DEPTH: usize = 3;
const RING_SLOTS: usize = 1 << RING_DEPTH;

#[test]
fn regtest_chain_folds_statelessly_and_matures_at_block_9_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0x9A70_012E);
    let emission = specie_prover::state_machine::EMISSION_INITIAL;

    let mut prover = FoldProver::new_with_ring_depth(1, RING_DEPTH);

    let genesis_root: Word12 = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut hdr_tmpl = [0u8; specie_prover::header::HEADER_LEN];
    hdr_tmpl[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&specie_prover::state_machine::BASE_FEE_GENESIS.to_le_bytes());

    let n_blocks = (RING_SLOTS + 1) as u64;
    let mut prev_p = None;
    let mut prev_id = genesis_id;
    let mut stateless_heights = Vec::new();
    #[cfg(feature = "history")]
    let mut history = history_chain::HistoryChain::new(&genesis_id);
    let mut matured_at_9 = false;
    let mut ring_early = None;
    let mut neg_ctx = None;

    for h in 1..=n_blocks {
        let cb_owner = r.word();
        let body = tx_wire::serialize_producer_body(&vec![(emission, cb_owner)], &[]);

        let body = prover.place_body(&body, CLASS).expect("reference placement");
        let bundle = prover.derive_bundle_from_body(&body, h, CLASS).expect("derive coinbase bundle");
        if h == n_blocks {
            assert_eq!(bundle.matured.len(), 1, "block 9 must mature exactly block 1's coinbase (ring slot 9%8==1)");
            matured_at_9 = true;
        } else {
            assert!(bundle.matured.is_empty(), "block {h} (first ring cycle) must mature nothing");
        }

        if h == n_blocks {
            let snap = prover.snapshot_for_test();
            let slot = h as usize % (1usize << RING_DEPTH);
            prover.forge_matured_buf_for_test(slot, &[(999_999, r.word(), r.word())]);
            let (wrap_f, ring_f) = prover.build_block_from_body(&hdr_tmpl, &body, CLASS).expect("forged-maturation block 9 builds (the block itself is a valid transition)");
            let (r_f, q_f) = (prover.tree_root(), prover.ring_root());
            let od_f: [_; 12] = core::array::from_fn(|i| wrap_f.public_inputs[PI_BRIDGE_OP_DIGEST + i]);
            let br_f = bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &od_f);
            let hdr_f = mine_canonicity_header_ring_bridge(prev_id, word_bytes12_kb(&r_f), word_bytes12_kb(&q_f), word_bytes12_kb(&wrap_f.public_inputs[42..54]), word_bytes12_kb(&br_f), 90);
            let prev = prev_p.clone().expect("agg(8)");
            let got = {
                let ph = std::panic::take_hook();
                std::panic::set_hook(Box::new(|_| {}));
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prover.prove_step(Some(&prev), &wrap_f, &ring_f, &hdr_f.pow_words().unwrap(), 0, None)));
                std::panic::set_hook(ph);
                classify(r, |p| prover.verify(p))
            };
            assert_outcome("forged maturation preimage (ring untouched; only the matured_leaf == ring.leaf_old weld can reject)", &got, "witness-conflict (copy-constraint weld)");
            eprintln!("NEG ok (index field, isolating): a matured coin the ring did not pop is rejected by the maturation weld alone");
            prover.restore_for_test(snap);
        }
        let (wrap, ring) = prover.build_block_from_body(&hdr_tmpl, &body, CLASS).expect("coinbase block reconstructs");
        let (r_new, q_new) = (prover.tree_root(), prover.ring_root());
        let op_digest: [_; 12] = core::array::from_fn(|i| wrap.public_inputs[PI_BRIDGE_OP_DIGEST + i]);
        let br = bridge_root_12(&c, &prover.reg_root(), &prover.null_root(), &op_digest);
        let hdr = mine_canonicity_header_ring_bridge(
            prev_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new),
            word_bytes12_kb(&wrap.public_inputs[42..54]), word_bytes12_kb(&br), (h - 1) as u32,
        );
        let genesis = if h == 1 { Some((&genesis_root[..], &genesis_id)) } else { None };
        let p = prover.prove_step(prev_p.as_ref(), &wrap, &ring, &hdr.pow_words().unwrap(), 0, genesis)
            .unwrap_or_else(|_| panic!("adapter prove_step failed at height {h}"));
        assert!(prover.verify(p.clone()), "adapter aggregate must verify at height {h}");

        #[cfg(feature = "history")]
        history.append(&hdr, &p, h);

        if h <= 2 || h == n_blocks {
            let p_fold = prover
                .fold_stateless(prev_p.as_ref(), &hdr.serialize(), &body, &bundle, CLASS)
                .unwrap_or_else(|e| panic!("fold_stateless failed at height {h}: {e:?}"));
            assert!(prover.verify(p_fold.clone()), "stateless aggregate verifies at height {h}");
            assert_eq!(p_fold.public_inputs, p.public_inputs, "stateless/adapter public inputs at height {h}");
            #[cfg(feature = "history")]
            history.assert_aggregate(&p_fold, h);
            stateless_heights.push(h);
        }

        if h == 1 {
            ring_early = Some(ring.clone());
        }
        if h == n_blocks {
            neg_ctx = Some((prev_p.clone().unwrap(), wrap.clone(), hdr.pow_words().unwrap()));
        }

        prev_id = hdr.id();
        prev_p = Some(p);
    }

    assert!(matured_at_9, "the fixture must actually exercise a maturation (block 9)");
    assert_eq!(stateless_heights, [1, 2, n_blocks]);
    #[cfg(feature = "history")]
    history.assert_receipts(prev_p.as_ref().unwrap());

    let (p8, wrap9, pow9) = neg_ctx.expect("captured block-9 negative context");
    let ring1 = ring_early.expect("captured block-1 ring wrap");
    let neg = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        prover.prove_step(Some(&p8), &wrap9, &ring1, &pow9, 0, None)
    }));
    common::assert_unprovable!(matches!(&neg, Ok(Ok(_))),
        "a block folded against a ring whose leaf_old != its matured_leaf must be REJECTED (maturation weld), got a valid aggregate"
    );
    eprintln!("PROBE NEG: maturation weld — block-9 wrap folded against a mismatched ring (leaf_old != matured_leaf) REJECTED");
    eprintln!("PROBE: 9-block regtest chain verified; stateless parity at heights 1, 2, 9; block 1 coinbase matured at block 9");
}
