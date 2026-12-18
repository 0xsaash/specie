//! Tests the full composed RELEASE with the in-fold burn-proof verifier
//! (`testkit::wrap_composed_release_bridged`), the component the per-block bridge aggregate folds.
//!
//! It checks the soundness composition inside the real release shape (null, debit, coin, pair, opfold,
//! burn verify, chain_id fold): all eight bindings hold together against a registered and funded
//! chain, forged inputs are refused, and the exposed PIs keep the same 72-limb footprint as
//! `wrap_composed_release` so downstream aggregate threading is unchanged. Run with `--release`.

mod common;
use specie_fold::*;

use p3_koala_bear::KoalaBear;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::bridge_verify::{expected_nf, BurnPIs};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::registry_w24::Registry;
use specie_prover::nullifier_w24::Nullifier;
use specie_prover::state_machine::F_FEE;

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_mul(0x9E37).wrapping_add(i as u32).wrapping_add(1)))
}

fn reg_param_words(vk_commit: &Word12, tag: u32) -> [Word12; 5] {
    [w(tag + 2), w(tag + 3), w(tag + 4), *vk_commit, specie_prover::bridge_verify::conformant_cfg_word(100)]
}

#[allow(clippy::type_complexity)]
fn build_bridged(
    c: &Consts24, reg: &mut Registry, q: &mut Nullifier,
    param_words: &[Word12; 5], chain_id: &Word12, net: u64, dest: &Word12, burn_id: &Word12,
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>) {
    build_bridged_with(c, reg, q, param_words, chain_id, net, dest, burn_id, false)
}

fn build_bridged_with(
    c: &Consts24, reg: &mut Registry, q: &mut Nullifier,
    param_words: &[Word12; 5], chain_id: &Word12, net: u64, dest: &Word12, burn_id: &Word12,
    forge_table: bool,
) -> (plonky2::plonk::circuit_data::CircuitData<KoalaBear, C, D, NHO>, plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>) {
    let gross = net + F_FEE;
    let nf = expected_nf(c, chain_id, burn_id);
    let burn_pis = BurnPIs {
        remote_chain_id: *chain_id, anchored_head: param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS], burn_contract: param_words[specie_prover::tx_wire::pw::BURN_CONTRACT],
        amount: gross, dest_owner: *dest, nf, burn_id: *burn_id,
    };
    let burn_wrap = wrap_real_burn(&if forge_table {
        specie_fold::pipeline::make_burn_bundle_with_forged_table(&burn_pis)
    } else {
        make_burn_bundle(&burn_pis)
    });
    let cfold_wrap = specie_fold::testkit::wrap_real_cidfold24(&specie_fold::testkit::make_real_chain_id_fold_proof24(param_words));
    let (null_wrap, _no, _nn) = specie_fold::testkit::build_release_nullifier_side_on(q, chain_id, &nf);
    let (debit_wrap, _ro, _rn) = specie_fold::testkit::build_release_debit_side_on(reg, chain_id, gross);
    let coin_bundle = specie_fold::testkit::make_real_bridge_release_coin_proof24(net, dest, &nf);
    let rc: Word12 = core::array::from_fn(|i| coin_bundle.pis[36 + i]);
    let pair_bundle = specie_fold::testkit::make_real_bridge_pair_proof24(&rc, &nf);
    let pair_v: Word12 = core::array::from_fn(|i| pair_bundle.pis[24 + i]);
    let opfold_bundle = specie_fold::testkit::make_real_bridge_op_fold_proof24(&ZERO12, 4, 1, &pair_v, 0);
    specie_fold::testkit::wrap_composed_release_bridged(
        c, &null_wrap, &debit_wrap, &coin_bundle, &pair_bundle, &opfold_bundle,
        &burn_wrap.0.common, &burn_wrap.0.verifier_only, &burn_wrap.1, &cfold_wrap,
    )
    .expect("build_bridged: composed-release weld must prove")
}

#[test]
fn bridged_release_binds_burn_to_registered_chain() {
    let c = Consts24::frozen();
    let probe = wrap_real_burn(&make_burn_bundle(&BurnPIs {
        remote_chain_id: w(1), anchored_head: w(2), burn_contract: w(3), amount: 1, dest_owner: w(4),
        nf: expected_nf(&c, &w(1), &w(6)), burn_id: w(6),
    }));
    let vk_commit = wrap_vk_commit_field(&probe.0);

    let (net, dest, burn_id) = (25_000u64, w(0x2000), w(0x7001));

    let param_words = reg_param_words(&vk_commit, 0x1000);
    let chain_id = chain_id_12(&c, &param_words);
    let mut reg = Registry::seeded();
    reg.register(&chain_id, &param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
    reg.credit(&chain_id, 500_000).unwrap();
    let mut q = Nullifier::seeded();
    q.insert(&c, &chain_id, &w(0x11)).unwrap();
    q.insert(&c, &chain_id, &w(0x5_000_000)).unwrap();
    let (data, proof) = build_bridged(&c, &mut reg, &mut q, &param_words, &chain_id, net, &dest, &burn_id);
    assert_eq!(proof.public_inputs.len(), 72, "bridged release must expose the same 72-limb footprint");
    data.verify(proof).expect("bridged release verifies");
    eprintln!("BRIDGED RELEASE : burn verified in-fold + bound to the registered chain (all of B1..) ✓");

    let bad = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let bad_params = reg_param_words(&w(0xDEAD), 0x2000);
        let bad_chain = chain_id_12(&c, &bad_params);
        let mut reg2 = Registry::seeded();
        reg2.register(&bad_chain, &bad_params[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
        reg2.credit(&bad_chain, 500_000).unwrap();
        let mut q2 = Nullifier::seeded();
        q2.insert(&c, &bad_chain, &w(0x11)).unwrap();
        q2.insert(&c, &bad_chain, &w(0x5_000_000)).unwrap();
        build_bridged(&c, &mut reg2, &mut q2, &bad_params, &bad_chain, net, &dest, &burn_id);
    }))
    .is_ok();
    common::assert_unprovable!(bad, "a chain whose registered release_vk_commit != the burn VK's commit MUST NOT bind (weld 1 unprovable)");
    eprintln!("BRIDGED RELEASE NEG: registered commit != witnessed VK's commit REJECTED ✓");

    let below = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let params2 = reg_param_words(&vk_commit, 0x3000);
        let chain2 = chain_id_12(&c, &params2);
        let mut reg3 = Registry::seeded();
        reg3.register(&chain2, &params2[3]).unwrap();
        reg3.credit(&chain2, 500_000).unwrap();
        let mut q3 = Nullifier::seeded();
        q3.insert(&c, &chain2, &w(0x11)).unwrap();
        q3.insert(&c, &chain2, &w(0x5_000_000)).unwrap();
        build_bridged(&c, &mut reg3, &mut q3, &params2, &chain2, 100, &dest, &w(0x7002));
    }))
    .is_ok();
    common::assert_unprovable!(below, "a release with net < FLOOR MUST NOT prove (BelowFee parity — the fold can't prove more than native)");
    eprintln!("BRIDGED RELEASE NEG (weld 0): sub-FLOOR net REJECTED (BelowFee parity) ✓");

    let thin = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let params2 = reg_param_words(&vk_commit, 0x4000);
        let chain2 = chain_id_12(&c, &params2);
        let mut reg3 = Registry::seeded();
        reg3.register(&chain2, &params2[3]).unwrap();
        reg3.credit(&chain2, 209_999).unwrap();
        let mut q3 = Nullifier::seeded();
        q3.insert(&c, &chain2, &w(0x11)).unwrap();
        q3.insert(&c, &chain2, &w(0x5_000_000)).unwrap();
        build_bridged(&c, &mut reg3, &mut q3, &params2, &chain2, 21_000, &dest, &w(0x7003));
    }))
    .is_ok();
    assert!(thin, "a release from a pool below the RETIRED bond MUST prove — the reserve covers its gross");
    eprintln!("BRIDGED RELEASE POS : a pool below the retired bond RELEASES ✓");
}

#[test]
fn bridged_release_refuses_a_forged_preprocessed_table() {
    let c = Consts24::frozen();
    let vk_commit = specie_fold::wrap_vk_commit_field(
        &wrap_real_burn(&make_burn_bundle(&BurnPIs {
            remote_chain_id: w(0x01), anchored_head: w(0x02), burn_contract: w(0x03),
            amount: 1, dest_owner: w(0x04),
            nf: expected_nf(&c, &w(0x01), &w(0x06)), burn_id: w(0x06),
        })).0,
    );
    let params = reg_param_words(&vk_commit, 0x6000);
    let chain = chain_id_12(&c, &params);
    let dest = w(0x2000);

    {
        let mut reg = Registry::seeded();
        reg.register(&chain, &params[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
        reg.credit(&chain, 500_000).unwrap();
        let mut q = Nullifier::seeded();
        q.insert(&c, &chain, &w(0x11)).unwrap();
        q.insert(&c, &chain, &w(0x5_000_000)).unwrap();
        let (_d, _p) = build_bridged_with(&c, &mut reg, &mut q, &params, &chain, 21_000, &dest, &w(0x7201), false);
    }

    const CONFLICT: &str = "was set twice with different values";
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut reg = Registry::seeded();
        reg.register(&chain, &params[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
        reg.credit(&chain, 500_000).unwrap();
        let mut q = Nullifier::seeded();
        q.insert(&c, &chain, &w(0x11)).unwrap();
        q.insert(&c, &chain, &w(0x5_000_000)).unwrap();
        build_bridged_with(&c, &mut reg, &mut q, &params, &chain, 21_000, &dest, &w(0x7202), true);
    }));
    common::assert_unprovable!(
        outcome.is_ok(),
        "a release whose inner proof authenticates a preprocessed table other than the DESIGNATED one MUST \
         NOT compose — the designated-table check is the only gate that can refuse it"
    );
    let msg = common::panic_msg(outcome.unwrap_err());
    assert!(
        msg.contains(CONFLICT),
        "the forged table was refused, but by `{msg}` — not by the suffix weld, whose violation fails \
         witness generation with `{CONFLICT}`. A negative that accepts any panic here would pass on a \
         broken fixture just as happily."
    );
    let unrelated = common::panic_msg(
        std::panic::catch_unwind(|| panic!("chain {:?} is not registered", 0u8)).unwrap_err(),
    );
    assert!(
        !unrelated.contains(CONFLICT),
        "the matcher accepts an unrelated construction panic (`{unrelated}`) — it identifies nothing"
    );
    eprintln!("NEG (aggregate): forged table refused by the weld — `{msg}` ✓");
}

#[test]
fn bridged_release_carry_path_and_floor_boundary() {
    let c = Consts24::frozen();
    let probe = wrap_real_burn(&make_burn_bundle(&BurnPIs {
        remote_chain_id: w(1), anchored_head: w(2), burn_contract: w(3), amount: 1, dest_owner: w(4),
        nf: expected_nf(&c, &w(1), &w(6)), burn_id: w(6),
    }));
    let vk_commit = wrap_vk_commit_field(&probe.0);
    let dest = w(0x2000);

    let param_words = reg_param_words(&vk_commit, 0x5000);
    let chain_id = chain_id_12(&c, &param_words);
    let mut reg = Registry::seeded();
    reg.register(&chain_id, &param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
    reg.credit(&chain_id, 500_000).unwrap();
    let mut q = Nullifier::seeded();
    q.insert(&c, &chain_id, &w(0x11)).unwrap();
    q.insert(&c, &chain_id, &w(0x5_000_000)).unwrap();
    let (data, proof) = build_bridged(&c, &mut reg, &mut q, &param_words, &chain_id, 65_535, &dest, &w(0x7101));
    data.verify(proof).expect("carry=1 release verifies (gross spans both limbs)");
    eprintln!("BRIDGED RELEASE: gross=net+F_FEE crosses the 2^16 limb boundary + proves ✓");

    let floor_edge = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let params2 = reg_param_words(&vk_commit, 0x6000);
        let chain2 = chain_id_12(&c, &params2);
        let mut reg2 = Registry::seeded();
        reg2.register(&chain2, &params2[3]).unwrap();
        reg2.credit(&chain2, 500_000).unwrap();
        let mut q2 = Nullifier::seeded();
        q2.insert(&c, &chain2, &w(0x11)).unwrap();
        q2.insert(&c, &chain2, &w(0x5_000_000)).unwrap();
        let floor = specie_prover::state_machine::FLOOR;
        build_bridged(&c, &mut reg2, &mut q2, &params2, &chain2, floor - 1, &dest, &w(0x7102));
    }))
    .is_ok();
    common::assert_unprovable!(floor_edge, "net = FLOOR−1 MUST NOT prove (weld 0 borrow gate at the exact boundary)");
    eprintln!("BRIDGED RELEASE NEG (weld 0 edge): net = FLOOR−1 REJECTED (tight borrow boundary) ✓");
}
