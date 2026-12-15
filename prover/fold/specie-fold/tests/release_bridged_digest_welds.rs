//! Tests the digest-consistency welds of the composed bridged release proof.
//! `wrap_composed_release_bridged` stitches the null, debit, coin, pair and op-fold sub-proofs into one
//! release. Each weld below must hold, or the composition cannot be proved:
//!   weld-1  coin.nf == null.nf (the coin is minted for the nullifier that is spent)
//!   weld-2  coin.nf == pair.b (the digest pair commits the coin's nullifier)
//!   weld-3  coin.coin == pair.a (the digest pair commits the coin's commitment, RC)
//!   weld-4  pair.pair == opfold.pair (the op-fold folds this pair)
//!   weld-6  debit.chain_id == null.chain_id (debit and nullifier belong to the same chain)
//!   weld-7  debit.amount == net + fee (the reserve is debited the full gross amount)
//!   op4     the folded op type is 4 (release)
//! Each test builds an otherwise consistent release with one mismatched field and asserts it is
//! unprovable; a baseline test shows the honest release proves. Heavy: run with `--release`.

mod common;
use specie_fold::*;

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

#[derive(Default, Clone, Copy)]
struct Forge {
    null_nf: Option<Word12>,
    null_chain: Option<Word12>,
    pair_b: Option<Word12>,
    pair_a: Option<Word12>,
    opfold_pair: Option<Word12>,
    op_type: Option<u32>,
    debit_under: Option<u64>,
}

fn proves(c: &Consts24, params: &[Word12; 5], chain_id: &Word12, net: u64, dest: &Word12, burn_id: &Word12, f: Forge) -> bool {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut reg = Registry::seeded();
        reg.register(chain_id, &params[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
        reg.credit(chain_id, 500_000).unwrap();
        let mut q = Nullifier::seeded();
        q.insert(c, chain_id, &w(0x11)).unwrap();
        q.insert(c, chain_id, &w(0x5_000_000)).unwrap();
        let gross = net + F_FEE;
        let nf = expected_nf(c, chain_id, burn_id);

        let null_nf = f.null_nf.unwrap_or(nf);
        let null_chain = f.null_chain.unwrap_or(*chain_id);
        let (null_wrap, _o, _n) = specie_fold::testkit::build_release_nullifier_side_on(&mut q, &null_chain, &null_nf);
        let (debit_wrap, _ro, _rn) = match f.debit_under {
            None => specie_fold::testkit::build_release_debit_side_on(&mut reg, chain_id, gross),
            Some(under) => specie_fold::testkit::build_release_debit_side_amount_decoupled_for_test(&reg, chain_id, gross, under),
        };
        let coin = specie_fold::testkit::make_real_bridge_release_coin_proof24(net, dest, &nf);
        let rc: Word12 = core::array::from_fn(|i| coin.pis[36 + i]);

        let pair_a = f.pair_a.unwrap_or(rc);
        let pair_b = f.pair_b.unwrap_or(nf);
        let pair = specie_fold::testkit::make_real_bridge_pair_proof24(&pair_a, &pair_b);
        let pair_v: Word12 = core::array::from_fn(|i| pair.pis[24 + i]);
        let opfold_pair = f.opfold_pair.unwrap_or(pair_v);
        let opfold = specie_fold::testkit::make_real_bridge_op_fold_proof24(&ZERO12, f.op_type.unwrap_or(4), 1, &opfold_pair, 0);

        let honest_burn = BurnPIs {
            remote_chain_id: *chain_id, anchored_head: params[specie_prover::tx_wire::pw::ANCHOR_GENESIS], burn_contract: params[specie_prover::tx_wire::pw::BURN_CONTRACT],
            amount: gross, dest_owner: *dest, nf, burn_id: *burn_id,
        };
        let (burn_d, burn_p) = wrap_real_burn(&make_burn_bundle(&honest_burn));
        let cfold = specie_fold::testkit::wrap_real_cidfold24(&specie_fold::testkit::make_real_chain_id_fold_proof24(params));
        specie_fold::testkit::wrap_composed_release_bridged(
            c, &null_wrap, &debit_wrap, &coin, &pair, &opfold,
            &burn_d.common, &burn_d.verifier_only, &burn_p, &cfold,
        )
    }))
    .map(|o| o.is_some())
    .unwrap_or(false)
}

fn setup() -> (Consts24, [Word12; 5], Word12, u64, Word12, Word12) {
    let c = Consts24::frozen();
    let vk_commit = wrap_vk_commit_field(&wrap_real_burn(&make_burn_bundle(&BurnPIs {
        remote_chain_id: w(1), anchored_head: w(2), burn_contract: w(3), amount: 1, dest_owner: w(4),
        nf: expected_nf(&c, &w(1), &w(6)), burn_id: w(6),
    })).0);
    let params = reg_param_words(&vk_commit, 0x1000);
    let chain_id = chain_id_12(&c, &params);
    (c, params, chain_id, 25_000u64, w(0x2000), w(0x7001))
}

#[test]
fn baseline_honest_bridged_release_proves() {
    let (c, params, chain_id, net, dest, burn_id) = setup();
    assert!(proves(&c, &params, &chain_id, net, &dest, &burn_id, Forge::default()),
        "the honest, fully-consistent bridged release MUST prove (positive baseline for the weld forgeries)");
}

#[test]
fn weld1_coin_nf_ne_null_nf_is_unprovable() {
    let (c, params, chain_id, net, dest, burn_id) = setup();
    let f = Forge { null_nf: Some(w(0xBEE1)), ..Default::default() };
    common::assert_unprovable!(proves(&c, &params, &chain_id, net, &dest, &burn_id, f),
        "weld-1: a release minting coin.nf but retiring null.nf != coin.nf MUST NOT prove");
}

#[test]
fn weld6_debit_chain_ne_null_chain_is_unprovable() {
    let (c, params, chain_id, net, dest, burn_id) = setup();
    let f = Forge { null_chain: Some(w(0xC6A1)), ..Default::default() };
    common::assert_unprovable!(proves(&c, &params, &chain_id, net, &dest, &burn_id, f),
        "weld-6: a release debiting chain X but retiring a null.chain != X MUST NOT prove");
}

#[test]
fn weld2_coin_nf_ne_pair_b_is_unprovable() {
    let (c, params, chain_id, net, dest, burn_id) = setup();
    let f = Forge { pair_b: Some(w(0xB2B2)), ..Default::default() };
    common::assert_unprovable!(proves(&c, &params, &chain_id, net, &dest, &burn_id, f),
        "weld-2: a pair whose b (nf) != coin.nf MUST NOT prove");
}

#[test]
fn weld3_coin_rc_ne_pair_a_is_unprovable() {
    let (c, params, chain_id, net, dest, burn_id) = setup();
    let f = Forge { pair_a: Some(w(0xA3A3)), ..Default::default() };
    common::assert_unprovable!(proves(&c, &params, &chain_id, net, &dest, &burn_id, f),
        "weld-3: a pair whose a (RC) != coin.RC MUST NOT prove");
}

#[test]
fn weld4_pair_ne_opfold_pair_is_unprovable() {
    let (c, params, chain_id, net, dest, burn_id) = setup();
    let f = Forge { opfold_pair: Some(w(0x4F4F)), ..Default::default() };
    common::assert_unprovable!(proves(&c, &params, &chain_id, net, &dest, &burn_id, f),
        "weld-4: an op-fold folding pair' != the built pair MUST NOT prove");
}

#[test]
fn optype_not_4_is_unprovable() {
    let (c, params, chain_id, net, dest, burn_id) = setup();
    let f = Forge { op_type: Some(5), ..Default::default() };
    common::assert_unprovable!(proves(&c, &params, &chain_id, net, &dest, &burn_id, f),
        "op4: a composed RELEASE whose op-fold op_type != 4 MUST NOT prove");
}

#[test]
fn weld7_debit_amount_ne_gross_is_unprovable() {
    let (c, params, chain_id, net, dest, burn_id) = setup();
    common::assert_unprovable!(proves(&c, &params, &chain_id, net, &dest, &burn_id, Forge { debit_under: Some(1), ..Default::default() }),
        "weld-7 : a release whose reserve debit is one atom short of gross composed");
}
