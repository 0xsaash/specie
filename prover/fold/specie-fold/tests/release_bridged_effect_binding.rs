//! Tests that the bridged release binds the verified burn to the release effect.
//! The burn proof's public inputs must match the effect the release applies: destination,
//! nullifier, gross amount, anchor and burn contract, plus the registration parameters' chain id. Without these bindings a producer could verify a burn for one effect
//! while the release applies another (pay a different recipient, mint more than was burned, or
//! release twice). Each case attests one mismatched field in an otherwise consistent release and
//! must be unprovable; an honest baseline must prove. Run with `--release`.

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

#[allow(clippy::too_many_arguments)]
fn proves_with_burn(
    c: &Consts24, param_words: &[Word12; 5], chain_id: &Word12, net: u64, dest: &Word12, burn_id: &Word12,
    burn_pis: BurnPIs,
) -> bool {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut reg = Registry::seeded();
        reg.register(chain_id, &param_words[specie_prover::tx_wire::pw::ANCHOR_GENESIS]).unwrap();
        reg.credit(chain_id, 500_000).unwrap();
        let mut q = Nullifier::seeded();
        q.insert(c, chain_id, &w(0x11)).unwrap();
        q.insert(c, chain_id, &w(0x5_000_000)).unwrap();
        let gross = net + F_FEE;
        let nf = expected_nf(c, chain_id, burn_id);
        let (null_wrap, _o, _n) = specie_fold::testkit::build_release_nullifier_side_on(&mut q, chain_id, &nf);
        let (debit_wrap, _ro, _rn) = specie_fold::testkit::build_release_debit_side_on(&mut reg, chain_id, gross);
        let coin_bundle = specie_fold::testkit::make_real_bridge_release_coin_proof24(net, dest, &nf);
        let rc: Word12 = core::array::from_fn(|i| coin_bundle.pis[36 + i]);
        let pair_bundle = specie_fold::testkit::make_real_bridge_pair_proof24(&rc, &nf);
        let pair_v: Word12 = core::array::from_fn(|i| pair_bundle.pis[24 + i]);
        let opfold_bundle = specie_fold::testkit::make_real_bridge_op_fold_proof24(&ZERO12, 4, 1, &pair_v, 0);
        let (burn_d, burn_p) = wrap_real_burn(&make_burn_bundle(&burn_pis));
        let cfold = specie_fold::testkit::wrap_real_cidfold24(&specie_fold::testkit::make_real_chain_id_fold_proof24(param_words));
        specie_fold::testkit::wrap_composed_release_bridged(
            c, &null_wrap, &debit_wrap, &coin_bundle, &pair_bundle, &opfold_bundle,
            &burn_d.common, &burn_d.verifier_only, &burn_p, &cfold,
        )
    }))
    .map(|o| o.is_some())
    .unwrap_or(false)
}

#[test]
fn burn_effect_bindings_reject_every_field_mismatch() {
    let c = Consts24::frozen();
    let vk_commit = wrap_vk_commit_field(&wrap_real_burn(&make_burn_bundle(&BurnPIs {
        remote_chain_id: w(1), anchored_head: w(2), burn_contract: w(3), amount: 1, dest_owner: w(4),
        nf: expected_nf(&c, &w(1), &w(6)), burn_id: w(6),
    })).0);
    let params = reg_param_words(&vk_commit, 0x1000);
    let chain_id = chain_id_12(&c, &params);
    let (net, dest, burn_id) = (25_000u64, w(0x2000), w(0x7001));
    let gross = net + F_FEE;
    let nf = expected_nf(&c, &chain_id, &burn_id);
    let honest = BurnPIs {
        remote_chain_id: chain_id, anchored_head: params[specie_prover::tx_wire::pw::ANCHOR_GENESIS], burn_contract: params[specie_prover::tx_wire::pw::BURN_CONTRACT],
        amount: gross, dest_owner: dest, nf, burn_id,
    };

    assert!(proves_with_burn(&c, &params, &chain_id, net, &dest, &burn_id, honest),
        "the honest, fully-matched burn+release MUST prove (positive baseline)");
    eprintln!("EFFECT-BINDING baseline: honest burn+release proves ✓");

    let mut m = honest; m.amount = gross + 1;
    common::assert_unprovable!(proves_with_burn(&c, &params, &chain_id, net, &dest, &burn_id, m),
        "a burn attesting amount != GROSS MUST NOT prove (inflation seam)");
    eprintln!("EFFECT-BINDING NEG burn.amount != gross REJECTED (no inflation) ✓");

    let mut m = honest; m.dest_owner = w(0xBEEF);
    common::assert_unprovable!(proves_with_burn(&c, &params, &chain_id, net, &dest, &burn_id, m),
        "a burn attesting dest != the released coin's dest MUST NOT prove (fund-theft seam)");
    eprintln!("EFFECT-BINDING NEG burn.dest != coin.dest REJECTED (no fund theft) ✓");

    let other_bid = w(0x7002);
    let mut m = honest; m.burn_id = other_bid; m.nf = expected_nf(&c, &chain_id, &other_bid);
    common::assert_unprovable!(proves_with_burn(&c, &params, &chain_id, net, &dest, &burn_id, m),
        "a burn whose nf != the release nullifier's nf MUST NOT prove (double-release seam)");
    eprintln!("EFFECT-BINDING NEG burn.nf != release nf REJECTED (no double-release) ✓");

    let mut m = honest; m.anchored_head = w(0xA5A5);
    common::assert_unprovable!(proves_with_burn(&c, &params, &chain_id, net, &dest, &burn_id, m),
        "a burn attesting anchored_head != the registered anchor MUST NOT prove (stale-anchor seam)");
    eprintln!("EFFECT-BINDING NEG burn.anchor != registered anchor REJECTED ✓");

    let mut m = honest; m.burn_contract = w(0xC0C0);
    common::assert_unprovable!(proves_with_burn(&c, &params, &chain_id, net, &dest, &burn_id, m),
        "a burn attesting burn_contract != the registered contract MUST NOT prove (contract-confusion seam)");
    eprintln!("EFFECT-BINDING NEG burn.contract != registered burn contract REJECTED ✓");

    let mut p = params;
    p[specie_prover::tx_wire::pw::RECOVERY_RULE] = w(0xDEAD);
    common::assert_unprovable!(proves_with_burn(&c, &p, &chain_id, net, &dest, &burn_id, honest),
        "a cfold whose chain_id != the burn/debit chain MUST NOT prove (registration params decoupled from the debited chain)");
    eprintln!("EFFECT-BINDING NEG cfp.chain != burn.chain REJECTED (params bound to the debited chain) ✓");
}
