//! Bridge-op-digest fold AIR (bridge_op_fold24) tests.
//! The fold AIR binds the transition proof to the block's bridge_op_digest (block_tx24 BDACC). One
//! step proves bd_out = h2(bd_in, h2([op_type, tx_index, idx_lo, idx_hi, 0^8], pair)), matching the
//! fold AIR's op word (op-4 carries the destination slot; this suite uses gross 0). Chained over a
//! block's op-3/4/5 ops (bd_in(0) = ZERO12, bd_out(k) = bd_in(k+1)), the final bd_out must equal
//! the native bridge_op_digest_of. Also checks the pair AIRs and the released-coin AIR feed the
//! fold to the same native digest.
//! Run with --release.

use p3_uni_stark::{prove, verify};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::bridge_op_fold24 as bof;
use specie_prover::air::block_tx24::{bridge_op_digest_of_slots, standalone_cb_salt, Op, Seg};

const RELEASE_SLOT: u32 = 17;
fn slots_for(segs: &[Seg]) -> Vec<u32> {
    segs.iter().map(|s| if matches!(s.op, Op::BridgeRelease(..)) { RELEASE_SLOT } else { 0 }).collect()
}
fn bridge_op_digest_of(c: &Consts24, segs: &[Seg], active: &[bool]) -> Word12 {
    bridge_op_digest_of_slots(c, segs, active, &slots_for(segs))
}
use specie_prover::config::make_config;
use specie_prover::hash::{amount_word_12, commitment_of_12};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>() & 0x7FFF_FFFF))
}

fn pair_of(c: &Consts24, s: &Seg) -> (u32, Word12) {
    match s.op {
        Op::BridgeLock => (3, hash_two_n12(c, &amount_word_12(s.amount), &s.owner)),
        Op::BridgeRelease(nf, _) => {
            (4, hash_two_n12(c, &commitment_of_12(c, s.amount, &s.owner, &s.salt), &nf))
        }
        Op::BridgeRegister => (5, hash_two_n12(c, &s.owner, &s.owner)),
        _ => unreachable!("only bridge ops fold into the bridge-op-digest"),
    }
}

#[test]
fn bridge_op_fold_chain_reproduces_native_digest() {
    let c = Consts24::frozen();
    let cfg = make_config();
    let mut r = SmallRng::seed_from_u64(0xB0_FD_01);

    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: 50, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::BridgeRegister, amount: 0, owner: nd12(&mut r), salt: ZERO12 },
        Seg { op: Op::BridgeLock, amount: 25_000, owner: nd12(&mut r), salt: nd12(&mut r) },
        Seg { op: Op::BridgeRelease(nd12(&mut r), 0), amount: 900, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];

    let bridge: Vec<&Seg> = segs.iter().filter(|s| matches!(s.op, Op::BridgeLock | Op::BridgeRelease(..) | Op::BridgeRegister)).collect();

    let mut bd = ZERO12;
    for s in &bridge {
        let (op_type, pair) = pair_of(&c, s);
        let air = bof::BridgeOpFold24Air { c: c.clone() };
        let pis = bof::public_inputs(&c, &bd, op_type, 0, &pair, if op_type == 4 { RELEASE_SLOT } else { 0 });
        let proof = prove(&cfg, &air, bof::build_trace(&c, &bd, op_type, 0, &pair, if op_type == 4 { RELEASE_SLOT } else { 0 }, 2), &pis);
        assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "each bridge-op fold step must verify");
        bd = core::array::from_fn(|i| pis[bof::BD_OUT_OFF + i]);
    }

    assert_eq!(bd, bridge_op_digest_of(&c, &segs, &[]), "the fold chain reproduces the native bridge_op_digest");
    assert_ne!(bd, ZERO12, "a bridge-bearing block has a non-empty bridge-op-digest");
}

#[test]
fn forged_bridge_op_fold_is_unprovable() {
    let c = Consts24::frozen();
    let cfg = make_config();
    let mut r = SmallRng::seed_from_u64(0xB0_FD_02);
    let air = bof::BridgeOpFold24Air { c: c.clone() };
    let pair = nd12(&mut r);
    let pis = bof::public_inputs(&c, &ZERO12, 3, 0, &pair, 0);
    let proof = prove(&cfg, &air, bof::build_trace(&c, &ZERO12, 3, 0, &pair, 0, 2), &pis);
    assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "honest fold step verifies");
    let mut bad = pis.clone();
    bad[bof::BD_OUT_OFF] += F::new(1);
    let p2 = prove(&cfg, &air, bof::build_trace(&c, &ZERO12, 3, 0, &pair, 0, 2), &bad);
    assert!(verify(&cfg, &air, &p2, &bad).is_err(), "a forged bd_out must be UNPROVABLE");
}

#[test]
fn lock_pair_then_fold_matches_native() {
    use specie_prover::air::bridge_lock_pair24 as blp;
    let c = Consts24::frozen();
    let cfg = make_config();
    let mut r = SmallRng::seed_from_u64(0xB0_FD_03);
    let a_lock = 25_000u64;
    let mint = nd12(&mut r);

    let pair_air = blp::BridgeLockPair24Air { c: c.clone() };
    let pair_pis = blp::public_inputs(&c, a_lock, &mint);
    let pair_proof = prove(&cfg, &pair_air, blp::build_trace(&c, a_lock, &mint, 2), &pair_pis);
    assert!(verify(&cfg, &pair_air, &pair_proof, &pair_pis).is_ok(), "lock-pair derivation verifies");
    let pair: Word12 = core::array::from_fn(|i| pair_pis[blp::PAIR_OFF + i]);
    assert_eq!(pair, hash_two_n12(&c, &amount_word_12(a_lock), &mint), "pair == native op-3 right");

    let fold_air = bof::BridgeOpFold24Air { c: c.clone() };
    let fold_pis = bof::public_inputs(&c, &ZERO12, 3, 0, &pair, 0);
    let fold_proof = prove(&cfg, &fold_air, bof::build_trace(&c, &ZERO12, 3, 0, &pair, 0, 2), &fold_pis);
    assert!(verify(&cfg, &fold_air, &fold_proof, &fold_pis).is_ok(), "the op-fold over the derived pair verifies");
    let bd: Word12 = core::array::from_fn(|i| fold_pis[bof::BD_OUT_OFF + i]);

    let segs = vec![Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: ZERO12 }];
    assert_eq!(bd, bridge_op_digest_of(&c, &segs, &[]), "raw→pair→fold chain == native bridge_op_digest");

    assert_ne!(blp::lock_pair(&c, a_lock + 1, &mint), pair, "a_lock binds the pair");
}

#[test]
fn register_and_release_pair_then_fold_match_native() {
    use specie_prover::air::bridge_pair24 as bp;
    let c = Consts24::frozen();
    let cfg = make_config();
    let mut r = SmallRng::seed_from_u64(0xB0_FD_04);
    let prove_pair = |a: &Word12, b: &Word12| -> Word12 {
        let air = bp::BridgePair24Air { c: c.clone() };
        let pis = bp::public_inputs(&c, a, b);
        let proof = prove(&cfg, &air, bp::build_trace(&c, a, b, 2), &pis);
        assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "pair AIR verifies");
        core::array::from_fn(|i| pis[bp::PAIR_OFF + i])
    };
    let fold_bd = |op_type: u32, pair: &Word12| -> Word12 {
        let air = bof::BridgeOpFold24Air { c: c.clone() };
        let pis = bof::public_inputs(&c, &ZERO12, op_type, 0, pair, if op_type == 4 { RELEASE_SLOT } else { 0 });
        let proof = prove(&cfg, &air, bof::build_trace(&c, &ZERO12, op_type, 0, pair, if op_type == 4 { RELEASE_SLOT } else { 0 }, 2), &pis);
        assert!(verify(&cfg, &air, &proof, &pis).is_ok(), "fold verifies");
        core::array::from_fn(|i| pis[bof::BD_OUT_OFF + i])
    };

    let cid = nd12(&mut r);
    let reg_pair = prove_pair(&cid, &cid);
    let reg_bd = fold_bd(5, &reg_pair);
    let reg_segs = vec![Seg { op: Op::BridgeRegister, amount: 0, owner: cid, salt: ZERO12 }];
    assert_eq!(reg_bd, bridge_op_digest_of(&c, &reg_segs, &[]), "register: pair→fold == native op-5 digest");

    let nf = nd12(&mut r);
    let (net, dest, salt) = (900u64, nd12(&mut r), nd12(&mut r));
    let rc = commitment_of_12(&c, net, &dest, &salt);
    let rel_pair = prove_pair(&rc, &nf);
    let rel_bd = fold_bd(4, &rel_pair);
    let rel_segs = vec![Seg { op: Op::BridgeRelease(nf, 0), amount: net, owner: dest, salt }];
    assert_eq!(rel_bd, bridge_op_digest_of(&c, &rel_segs, &[]), "release: pair→fold == native op-4 digest");
}

#[test]
fn release_coin_pair_fold_matches_native() {
    use specie_prover::air::{bridge_pair24 as bp, bridge_release_coin24 as brc};
    use specie_prover::hash::bridge_derived_salt_12;
    let c = Consts24::frozen();
    let cfg = make_config();
    let mut r = SmallRng::seed_from_u64(0xB0_FD_05);
    let net = 900u64;
    let dest = nd12(&mut r);
    let nf = nd12(&mut r);

    let coin_air = brc::BridgeReleaseCoin24Air { c: c.clone() };
    let (coin_trace, coin) = brc::build_trace(&c, net, &dest, &nf, 2);
    let coin_pis = brc::public_inputs(net, &dest, &nf, &coin);
    let coin_proof = prove(&cfg, &coin_air, coin_trace, &coin_pis);
    assert!(verify(&cfg, &coin_air, &coin_proof, &coin_pis).is_ok(), "released-coin AIR verifies");
    let rc: Word12 = core::array::from_fn(|i| coin_pis[brc::COIN_OFF + i]);

    let pair_air = bp::BridgePair24Air { c: c.clone() };
    let pair_pis = bp::public_inputs(&c, &rc, &nf);
    let pair_proof = prove(&cfg, &pair_air, bp::build_trace(&c, &rc, &nf, 2), &pair_pis);
    assert!(verify(&cfg, &pair_air, &pair_proof, &pair_pis).is_ok(), "release pair verifies");
    let pair: Word12 = core::array::from_fn(|i| pair_pis[bp::PAIR_OFF + i]);

    let fold_air = bof::BridgeOpFold24Air { c: c.clone() };
    let fold_pis = bof::public_inputs(&c, &ZERO12, 4, 0, &pair, RELEASE_SLOT);
    let fold_proof = prove(&cfg, &fold_air, bof::build_trace(&c, &ZERO12, 4, 0, &pair, RELEASE_SLOT, 2), &fold_pis);
    assert!(verify(&cfg, &fold_air, &fold_proof, &fold_pis).is_ok(), "op-4 fold verifies");
    let bd: Word12 = core::array::from_fn(|i| fold_pis[bof::BD_OUT_OFF + i]);

    let salt = bridge_derived_salt_12(&c, &nf);
    let segs = vec![Seg { op: Op::BridgeRelease(nf, 0), amount: net, owner: dest, salt }];
    assert_eq!(bd, bridge_op_digest_of(&c, &segs, &[]), "release coin→pair→fold == native op-4 digest");
}
