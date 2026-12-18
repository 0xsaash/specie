//! Checks that production lock, register and bridged-release aggregates share the verifier
//! description of the identity aggregate (the same fold verifier key).
//! Release state is compared with native application, including its gross reserve debit.

use specie_fold::testkit::{
    build_lock_op_on, build_register_op_on, build_release_op_on_bridged,
    make_identity_bridge_aggregate, make_one_composed_lock24,
    make_one_composed_register24, make_one_composed_release24_bridged,
    verifier_sample, VerifierSample, wrap_bridge_aggregate_uniform, wrap_uniform_op,
};
use specie_fold::{fold_verifier_bytes, make_burn_bundle, wrap_real_burn, wrap_vk_commit_field};
use specie_prover::poseidon2::F;
use p3_field::AbstractField;
use specie_prover::bridge_verify::{expected_nf, BurnPIs};
use specie_prover::nullifier_w24::Nullifier;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::registry_w24::{word_of, Registry};
use std::sync::OnceLock;

struct Samples {
    lock: VerifierSample,
    release: VerifierSample,
    register: VerifierSample,
    identity_vk: Vec<u8>,
    burn_common: plonky2::plonk::circuit_data::CommonCircuitData<F, {specie_fold::D}, {specie_fold::NHO}>,
    burn_commit: Word12,
}
fn samples() -> &'static Samples {
    specie_fold::set_fri_mode(1).expect("bridge_aggregate_identity_vk requires dev FRI mode");
    static SAMPLES: OnceLock<Samples> = OnceLock::new();
    SAMPLES.get_or_init(|| {
        let c = Consts24::frozen();
        let lock = verifier_sample(make_one_composed_lock24().0);
        let release = verifier_sample(make_one_composed_release24_bridged().0);
        let register = verifier_sample(make_one_composed_register24().0);
        let identity = make_identity_bridge_aggregate(&lock, &release, &register,
            &Registry::seeded().root(&c), &Nullifier::seeded().root(&c));
        let (burn, _) = wrap_real_burn(&make_burn_bundle(&BurnPIs {
            remote_chain_id: ZERO12, anchored_head: ZERO12, burn_contract: ZERO12,
            amount: 1, dest_owner: ZERO12, nf: expected_nf(&c, &ZERO12, &ZERO12), burn_id: ZERO12,
        }));
        let burn_commit = wrap_vk_commit_field(&burn);
        eprintln!("aggregate samples: BUILD production lock/register/bridged-release");
        Samples { lock, release, register, identity_vk: fold_verifier_bytes(&identity.0),
            burn_common: burn.common, burn_commit }
    })
}

const H_APPLY: u64 = specie_prover::state_machine::AGG_LAG + 1;

#[test]
fn real_lock_aggregate_shares_identity_vk() {
    let c = Consts24::frozen();

    let fixture = samples();
    let (lock_s, rel_s, reg_s) = (&fixture.lock, &fixture.release, &fixture.register);

    let mut reg = Registry::seeded();
    let cid = word_of(0x2718);
    reg.register(&cid, &word_of(0x9931)).unwrap();
    reg.credit(&cid, 210_000).unwrap();
    let (lock_token, lock_dest, lock_nonce) = (7u32, word_of(0xD00D), word_of(0x0ADD));
    let reg_in = reg.root(&c);
    let null_in = Nullifier::seeded().root(&c);

    let (lock_wrap, _reg_old, _reg_new, _bd_out) = build_lock_op_on(&mut reg, &cid, lock_token, &lock_dest, &lock_nonce, 25_000, &ZERO12, 0);
    let slot = wrap_uniform_op(lock_s, rel_s, reg_s, 0, &lock_wrap.1, &reg_in, &null_in, &ZERO12);
    let real = wrap_bridge_aggregate_uniform(&[slot]);

    assert_eq!(
        fold_verifier_bytes(&real.0), fixture.identity_vk,
        "real LOCK aggregate must share the baked identity-aggregate VK (shape-agnostic uniform op)"
    );

    assert_ne!(reg.root(&c), reg_in, "the lock advanced the registry reserve");
    let bd_out: [_; 12] = core::array::from_fn(|i| real.1.public_inputs[60 + i]);
    assert_ne!(bd_out, ZERO12, "a real lock op folds a non-zero bridge-op-digest (vs identity's ZERO12)");
}

#[test]
fn real_register_aggregate_shares_identity_vk() {
    let c = Consts24::frozen();
    let fixture = samples();
    let (lock_s, rel_s, reg_s) = (&fixture.lock, &fixture.release, &fixture.register);

    let mut reg = Registry::seeded();
    reg.register(&word_of(0x1000), &word_of(0x9931)).unwrap();
    reg.register(&word_of(0x9000), &word_of(0x9932)).unwrap();
    let anchor_genesis = word_of(0xA17C);
    let param_words = [
        word_of(0x3333), anchor_genesis, word_of(0x4444), word_of(0x6666),
        specie_prover::bridge_verify::conformant_cfg_word(100),
    ];
    let reg_in = reg.root(&c);
    let null_in = Nullifier::seeded().root(&c);

    let (reg_wrap, _old, _new, _bd) = build_register_op_on(&mut reg, &param_words, &ZERO12, 1).expect("register op");
    let slot = wrap_uniform_op(lock_s, rel_s, reg_s, 2, &reg_wrap.1, &reg_in, &null_in, &ZERO12);
    let real = wrap_bridge_aggregate_uniform(&[slot]);

    assert_eq!(
        fold_verifier_bytes(&real.0), fixture.identity_vk,
        "real REGISTER aggregate must share the baked identity-aggregate VK"
    );
    assert_ne!(reg.root(&c), reg_in, "the registration advanced the registry");
    let bd_out: [_; 12] = core::array::from_fn(|i| real.1.public_inputs[60 + i]);
    assert_ne!(bd_out, ZERO12, "a real register op folds a non-zero bridge-op-digest");
}

#[test]
fn real_release_aggregate_shares_identity_vk() {
    let c = Consts24::frozen();
    let fixture = samples();
    let (lock_s, rel_s, reg_s) = (&fixture.lock, &fixture.release, &fixture.register);

    let param_words = [word_of(0x3333), word_of(0xA17C), word_of(0x4444),
        fixture.burn_commit, specie_prover::bridge_verify::conformant_cfg_word(100)];
    let chain = specie_prover::bridge_register::chain_id_12(&c, &param_words);
    let net = 40_000u64;
    let mut reg = Registry::seeded();
    reg.register(&chain, &param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
    reg.credit(&chain, 210_000).unwrap();
    let mut q = Nullifier::seeded();
    let s1: [F; 12] = core::array::from_fn(|i| F::from_canonical_u32(1000 + i as u32));
    let s2: [F; 12] = core::array::from_fn(|i| F::from_canonical_u32(5_000_000 + i as u32));
    q.insert(&c, &chain, &s1).unwrap();
    q.insert(&c, &chain, &s2).unwrap();
    let reg_in = reg.root(&c);
    let null_in = q.root(&c);

    let burn_id = word_of(0xB017);
    let nf = expected_nf(&c, &chain, &burn_id);
    let dest: [F; 12] = core::array::from_fn(|i| F::from_canonical_u32(700 + i as u32));
    let (burn, burn_proof) = wrap_real_burn(&make_burn_bundle(&BurnPIs {
        remote_chain_id: chain, anchored_head: param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS],
        burn_contract: param_words[specie_prover::tx_wire::pw::BURN_CONTRACT],
        amount: net + specie_prover::state_machine::F_FEE, dest_owner: dest, nf, burn_id,
    }));
    assert_eq!(wrap_vk_commit_field(&burn), fixture.burn_commit);
    let (rel_wrap, _n_old, _n_new, _r_old, _r_new, _bd) =
        build_release_op_on_bridged(&mut reg, &mut q, &chain, &nf, net, &dest, &ZERO12, 1, 0,
            &fixture.burn_common, &burn.verifier_only, &burn_proof, &param_words)
            .expect("authorized bridged release");
    let slot = wrap_uniform_op(lock_s, rel_s, reg_s, 1, &rel_wrap.1, &reg_in, &null_in, &ZERO12);
    let real = wrap_bridge_aggregate_uniform(&[slot]);

    assert_eq!(
        fold_verifier_bytes(&real.0), fixture.identity_vk,
        "real RELEASE aggregate must share the baked identity-aggregate VK (uniform op sel=1)"
    );
    assert_eq!(reg.balance(&chain), 210_000 - (net + specie_prover::state_machine::F_FEE), "release debited the reserve by GROSS (net+F_FEE)");
    assert_ne!(q.root(&c), null_in, "release inserted the nullifier (anti-replay)");

    {
        use specie_prover::bridge_release::{apply_releases_12, Release12};
        let mut reg_n = Registry::seeded();
        reg_n.register(&chain, &param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
        reg_n.credit(&chain, 210_000).unwrap();
        let mut q_n = Nullifier::seeded();
        q_n.insert(&c, &chain, &s1).unwrap();
        q_n.insert(&c, &chain, &s2).unwrap();
        let gross = net + specie_prover::state_machine::F_FEE;
        apply_releases_12(&c, &mut reg_n, &mut q_n, &[Release12 { chain_id: chain, amount: gross, nf }], H_APPLY).expect("native release applies");
        assert_eq!(reg_n.balance(&chain), reg.balance(&chain), "fold debit == native debit (both GROSS)");
        assert_eq!(reg_n.root(&c), reg.root(&c), "fold and native REGISTRY roots MATCH after the same release");
        assert_eq!(q_n.root(&c), q.root(&c), "fold and native NULLIFIER roots MATCH after the same release");
    }
    let bd_out: [_; 12] = core::array::from_fn(|i| real.1.public_inputs[60 + i]);
    assert_ne!(bd_out, ZERO12, "a real release op folds a non-zero bridge-op-digest");
}
