//! Checks that a coin created by a bridge release can be spent through the normal input path.
//! A release inserts the coin `commit(net, dest, s)` over the derived salt
//! `s = h2(nf || [DOM_BRIDGE_SALT, 0^11])` (spec def:release). Because it is an ordinary commitment,
//! the recipient can spend it with the canonical wire input, the native state spend, the block AIR
//! delete and the node's effect derivation, all of which rebuild `commit(a, o, s)`.
//! Tests: state consistency of release then spend; the salt derivation identity with negatives
//! (wallet-chosen salt and a tagged leaf fail at membership; replay is rejected); and a signed,
//! proved and verified block spending the released coin. Run with `--release`; proving is heavy.

mod common;

use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{seg_leaves, standalone_cb_salt, BlockAir, Op, Seg};
use p3_matrix::Matrix as _;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use specie_prover::config::{make_config, V3Config};
use specie_prover::hash::{bridge_derived_salt_12, bridge_released_coin_12, commitment_of_12};
use specie_prover::indexed_tree_w24::{BlockStateTree, Reject, State};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, sec_fee, vsize, BASE_FEE_GENESIS};

fn nd12(r: &mut SmallRng) -> Word12 { core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF)) }

fn release_block(c: &Consts24, depth: usize, net: u64, dest: Word12, nf: Word12) -> (BlockStateTree, Word12) {
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xB41D_0001);
    let rsalt = bridge_derived_salt_12(c, &nf);
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(c, 0) };
    let gross = net + specie_prover::state_machine::release_fee(0, net + 1_000);
    let rel = Seg { op: Op::BridgeRelease(nf, gross), amount: net, owner: dest, salt: rsalt };
    let start = BlockStateTree::new(c.clone(), depth);
    let (_trace, r_old, r_new) = block::build_trace_on(c, depth, emission, &[cb, rel], &start);
    assert_eq!(r_old, start.root(), "block A starts from the empty state");
    let (c_leaf, insert_leaf) = seg_leaves(c, &rel);
    assert_eq!(insert_leaf, bridge_released_coin_12(c, net, &dest, &nf), "the inserted leaf is the spec's released coin");
    assert_eq!(insert_leaf, c_leaf, "the released coin IS commit(net, dest, s) over the derived salt");
    let mut tree = start.clone();
    tree.insert(insert_leaf);
    assert_eq!(tree.root(), r_new, "the mirrored tree is block A's R'");
    (tree, r_new)
}

#[test]
fn release_then_spend_state_consistency() {
    let c = Consts24::frozen();
    let depth = 14usize;
    let mut r = SmallRng::seed_from_u64(0xB41D_0002);
    let (dest, nf) = (nd12(&mut r), nd12(&mut r));
    let net = 100_000u64;
    let (tree, _r_a) = release_block(&c, depth, net, dest, nf);
    let rsalt = bridge_derived_salt_12(&c, &nf);
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 1) };
    let spend = Seg { op: Op::InputDelete, amount: net, owner: dest, salt: rsalt };
    let out = Seg { op: Op::OutputInsert, amount: net - rfee, owner: nd12(&mut r), salt: nd12(&mut r) };
    let released = bridge_released_coin_12(&c, net, &dest, &nf);
    assert!(tree.contains(&released), "block A left the released coin in S");
    let (_trace, r_old, r_new) = block::build_trace_on(&c, depth, emission, &[cb, spend, out], &tree);
    assert_eq!(r_old, tree.root());
    let mut after = tree.clone();
    after.remove(&released);
    after.insert(commitment_of_12(&c, out.amount, &out.owner, &out.salt));
    assert_eq!(r_new, after.root(), "block B consumed the released leaf and created the output");
}

#[test]
fn released_coin_is_the_commitment_over_the_derived_salt() {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xB41D_0003);
    let (dest, nf) = (nd12(&mut r), nd12(&mut r));
    let net = 100_000u64;
    let rsalt = bridge_derived_salt_12(&c, &nf);
    let released = bridge_released_coin_12(&c, net, &dest, &nf);
    assert_eq!(released, commitment_of_12(&c, net, &dest, &rsalt), "released coin = commit(net, dest, derived salt)");

    let mut st = State::new(c.clone());
    st.create(released).expect("release inserts the coin");
    let mut dom = [F::zero(); 12]; dom[0] = F::new(specie_prover::hash::DOM_BRIDGE_COIN);
    let tagged = specie_prover::poseidon2_w24::hash_two_n12(&c, &released, &dom);
    for (label, wrong) in [("wallet-chosen salt", commitment_of_12(&c, net, &dest, &nd12(&mut r))), ("pre-fix tagged form", tagged)] {
        let e = st.spend(wrong).err();
        assert!(matches!(e, Some(Reject::InputNotInState)), "{label}: a substituted opening is rejected at membership: {e:?}");
    }
    st.spend(commitment_of_12(&c, net, &dest, &rsalt)).expect("the wallet-derivable opening spends the released coin");
    assert!(matches!(st.spend(released).err(), Some(Reject::InputNotInState)), "a second spend of the released leaf is rejected");
}

#[test]
fn release_then_spend_signed_and_proved() {
    use specie_prover::air::block_wots24::{build_trace_wots_layout, xmss_root_from_leaf, BlockWotsAir, XmssWitness};
    use specie_prover::air::multi_wots_batch24 as mb;
    use specie_prover::digest_w24::message_digits;
    use specie_prover::tx_wire::{self, WireInput, WireOutput, WireTx};
    use specie_prover::xmss_sig;
    use specie_prover::xmss_w24::H;
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let mut r = SmallRng::seed_from_u64(0xB41D_0004);
    let sk_seed = nd12(&mut r);
    let kp_tree: specie_prover::xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>() | 1));
    let leaf_index: u32 = 0b1011_0110_1001_101 & ((1u32 << H) - 1);
    let auth: Vec<Word12> = (0..H).map(|_| nd12(&mut r)).collect();
    let m0 = nd12(&mut r);
    let probe = xmss_sig::sign(&c, &sk_seed, &kp_tree, leaf_index, &m0, &auth);
    let leaf = xmss_sig::leaf_of(&c, &m0, &probe);
    let root = xmss_root_from_leaf(&c, &leaf, leaf_index, &kp_tree, &auth);
    let (nf, net) = (nd12(&mut r), 100_000u64);
    let (tree_a, r_a) = release_block(&c, depth, net, root, nf);
    let rsalt = bridge_derived_salt_12(&c, &nf);
    let released = bridge_released_coin_12(&c, net, &root, &nf);
    assert!(tree_a.contains(&released));
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let sec = sec_fee(0, net);
    let (fee_max, expiry) = (rfee + 1_000, 1_000_000u64);
    let (out_owner, out_salt) = (nd12(&mut r), nd12(&mut r));
    let mut tx = WireTx::v1(fee_max, expiry,
        vec![WireInput { amount: net, owner: root, salt: rsalt, idx: 0, sig: Vec::new() }],
        vec![WireOutput { amount: net - rfee - sec, owner: out_owner, salt: out_salt, idx: 1 }]);
    let txid = tx_wire::dig(&c, &tx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("dig");
    let sig = xmss_sig::sign(&c, &sk_seed, &kp_tree, leaf_index, &txid, &auth);
    assert!(xmss_sig::verify(&c, &root, &txid, &sig), "the wire signature verifies under the released coin's owner root");
    tx.inputs[0].sig = xmss_sig::serialize(&sig);
    let bytes = tx.serialize();
    let back = tx_wire::deserialize(&bytes).expect("the canonical wire round-trips");
    assert_eq!(back, tx, "wire round-trip");
    let sig_back = xmss_sig::deserialize(&back.inputs[0].sig).expect("signature bytes decode");
    assert!(xmss_sig::verify(&c, &back.inputs[0].owner, &tx_wire::dig(&c, &back, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap(), &sig_back), "the decoded tx's signature verifies");
    assert_eq!(commitment_of_12(&c, back.inputs[0].amount, &back.inputs[0].owner, &back.inputs[0].salt), released,
        "the wire input opens exactly the released leaf");
    let cb = Seg { op: Op::CoinbaseInsert, amount: emission + sec, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) };
    let spend = Seg { op: Op::InputDelete, amount: net, owner: root, salt: rsalt };
    let out = Seg { op: Op::OutputInsert, amount: net - rfee - sec, owner: out_owner, salt: out_salt };
    let segs = vec![cb, spend, out];
    let txfe = vec![(fee_max, expiry)];
    let seed = block::block_tx_dig_seeds(&c, &segs, &txfe)[0];
    assert_eq!(seed, txid, "the wire's dig IS the block's tx seed (the signed message)");
    let digits = message_digits(&c, &seed);
    let signed_msg = mb::sig_message(&c, &digits);
    let auths = vec![auth.clone()]; let idxs = vec![leaf_index]; let kps_t = vec![kp_tree];
    let w = XmssWitness { auths: &auths, leaf_indices: &idxs, kps: &kps_t };
    let (trace, r_old, r_new) = build_trace_wots_layout(&c, depth, emission, &segs, &[sig.wots.sigma], &[digits], &[sig.wots.kp], 1, Some(&w), &[], &txfe);
    assert_eq!(r_old, r_a, "block B starts from block A's state: the released leaf is the pre-existing coin it spends");
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let air = BlockWotsAir { inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 }, n_tx: 1 };
    let pis = block::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &[signed_msg]);
    common::assert_proves("block B (the signed spend of the released coin) holds every constraint", common::constraint_outcome(&air, &trace, &pis));
    let mut after = tree_a.clone();
    after.remove(&released);
    after.insert(commitment_of_12(&c, out.amount, &out.owner, &out.salt));
    assert_eq!(r_new, after.root(), "block B consumed the released leaf and created the output");
    if std::env::var("NO_FRI").is_ok() { eprintln!("NO_FRI set: constraints checked, proof skipped"); return; }
    let cfg = make_config();
    let rows = trace.height();
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, rows.trailing_zeros() as usize).unwrap();
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(), "the block proving the signed spend of the released coin VERIFIES");
}
