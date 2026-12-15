//! Test: wrapping a burn attestation into a plonky2 proof with a compact verifying key, and the native
//! bridge-in release path built on it.
//!
//! A Plonky3 uni-STARK has no compact verifying key, so a foreign chain's raw proof cannot be checked
//! without its AIR code. The plonky2 wrap has a deserializable key, so vk_commit = H(wrap VK) and
//! verification is generic. The wrap's common data (the envelope shape) is independent of the witness,
//! which lets the in-fold verifier be a fixed circuit.
//!
//! The tests cover shape stability, vk_commit determinism, rejection of wrong, tampered or wrong- shape
//! keys, a full permissionless release with its adversary cases (drain, redirect, replay, stale anchor,
//! unbacked, below-fee, unregistered, amount range, release cap), and hostile key bytes and proof
//! deserialization. Run with --release.

use specie_fold::*;
use specie_prover::bridge_verify::{expected_nf, BurnPIs};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};

fn w(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s + i as u32))
}

#[test]
fn burn_wrap_gives_compact_vk_and_frozen_shape() {
    eprintln!(
        "COMPILED AT: outer D = {}, inner D_INNER = {}",
        specie_fold::D, specie_fold::D_INNER
    );
    let c = Consts24::frozen();

    let dest = w(0x2000);
    let amount = 25_000u64;
    let burn_id = w(0x7001);
    let nf = expected_nf(&c, &w(0x1000), &burn_id);
    let pis = BurnPIs { remote_chain_id: w(0x1000), anchored_head: w(0x11), burn_contract: w(0x9), amount, dest_owner: dest, nf, burn_id };
    let (data, _proof) = wrap_real_burn(&make_burn_bundle(&pis));
    eprintln!(
        "BURN WRAP: common 2^{}, {} PIs; compact VK digest = {:?}",
        data.common.degree_bits(),
        data.common.num_public_inputs,
        data.verifier_only.circuit_digest
    );

    let dest2 = w(0x7777);
    let amt2 = 99_000u64;
    let burn_id2 = w(0x7002);
    let nf2 = expected_nf(&c, &w(0xABCD), &burn_id2);
    let pis2 = BurnPIs { remote_chain_id: w(0xABCD), anchored_head: w(0x22), burn_contract: w(0x5), amount: amt2, dest_owner: dest2, nf: nf2, burn_id: burn_id2 };
    let (data2, _p2) = wrap_real_burn(&make_burn_bundle(&pis2));
    assert_eq!(data.common, data2.common, "all BurnAttest wraps share ONE CommonCircuitData = the frozen envelope shape");
    eprintln!("BURN WRAP: two distinct burns share the SAME common (frozen shape) ✓");

    let commit = wrap_vk_commit_field(&data);
    assert_eq!(commit, wrap_vk_commit_field(&data), "field vk_commit must be deterministic");
    assert_eq!(commit, wrap_vk_commit_field(&data2), "same VK (diff witness) ⇒ same field vk_commit");
    let work = wrap_real_work24(&make_work24_bundle(HP_NBITS));
    assert_ne!(commit, wrap_vk_commit_field(&work.0), "a different verifier MUST fold to a different field vk_commit");
    eprintln!("FIELD vk_commit: deterministic, VK-invariant across witnesses, distinguishes verifiers ✓");
}

#[test]
fn native_generic_verify_against_supplied_vk() {
    let c = Consts24::frozen();
    let dest = w(0x2000);
    let amount = 25_000u64;
    let burn_id = w(0x7003);
    let nf = expected_nf(&c, &w(0x1000), &burn_id);
    let pis = BurnPIs { remote_chain_id: w(0x1000), anchored_head: w(0x11), burn_contract: w(0x9), amount, dest_owner: dest, nf, burn_id };
    let (data, proof) = wrap_real_burn(&make_burn_bundle(&pis));

    let vk_bytes = data.verifier_only.to_bytes().expect("verifier-only data encodes");
    let vk_commit = wrap_vk_commit_field(&data);

    assert!(verify_supplied_wrap(&vk_bytes, &proof, &vk_commit, &data.common), "a chain-supplied VK matching its commit + the frozen common must verify");
    eprintln!("GENERIC VERIFY: chain-supplied wrap VK verified (no AIR code) ✓");

    assert!(!verify_supplied_wrap(&vk_bytes, &proof, &w(0x0BAD), &data.common), "a VK not matching the registered commit MUST be rejected");
    eprintln!("GENERIC VERIFY NEG: VK not matching vk_commit REJECTED ✓");

    let mut bad = vk_bytes.clone();
    bad[12] ^= 0x01;
    assert!(!verify_supplied_wrap(&bad, &proof, &vk_commit, &data.common), "a tampered verifier_only MUST be rejected (fold mismatch / parse error)");
    eprintln!("GENERIC VERIFY NEG: tampered verifier_only REJECTED (fold mismatch) ✓");

    let work = wrap_real_work24(&make_work24_bundle(HP_NBITS));
    let work_vk_bytes = work.0.verifier_only.to_bytes().expect("verifier-only data encodes");
    let work_commit = wrap_vk_commit_field(&work.0);
    assert_ne!(work.0.common, data.common, "sanity: the work wrap has a different common than the burn envelope");
    assert!(
        !verify_supplied_wrap(&work_vk_bytes, &work.1, &work_commit, &data.common),
        "a VK whose common ≠ the frozen envelope MUST be rejected — even with a valid self-commit (FRI-floor/shape enforcement)"
    );
    eprintln!("GENERIC VERIFY NEG: wrong-shape/weak-FRI VK (common ≠ frozen envelope) REJECTED (shape enforcement) ✓");
}

#[test]
fn permissionless_native_e2e() {
    use specie_prover::state_machine::F_FEE;
    let c = Consts24::frozen();

    let chain_id = w(0x1000);
    let anchor = w(0x11);
    let burn_contract = w(0x9);
    let mut registry = specie_prover::registry_w24::Registry::seeded();
    let mut nullifier = specie_prover::nullifier_w24::Nullifier::seeded();
    let mut tree = specie_prover::indexed_tree_w24::BlockStateTree::new(c.clone(), 30);
    registry.register(&chain_id, &anchor).expect("register the chain");
    registry.credit(&chain_id, 300_000).expect("lock funds the reserve");

    let dest = w(0x2000);
    let amount = 25_000u64;
    let burn_id = w(0x7004);
    let nf = expected_nf(&c, &chain_id, &burn_id);
    let pis = BurnPIs { remote_chain_id: chain_id, anchored_head: anchor, burn_contract, amount, dest_owner: dest, nf, burn_id };
    let (data, proof) = wrap_real_burn(&make_burn_bundle(&pis));
    let vk_bytes = data.verifier_only.to_bytes().expect("verifier-only data encodes");
    let registered_vk_commit = wrap_vk_commit_field(&data);
    let canonical = &data.common;
    let reg = |cid: &Word12| -> Option<(Word12, Word12)> {
        if *cid == chain_id { Some((registered_vk_commit, burn_contract)) } else { None }
    };

    let reserve0 = registry.balance(&chain_id);
    let r_before = tree.root();
    let rel = WrapRelease { chain_id: &chain_id, amount, dest: &dest, nf: &nf, vk_bytes: &vk_bytes, proof: &proof };
    assert_eq!(verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &rel), Ok(()), "honest release applies");
    let net = amount - F_FEE;
    let coin = specie_prover::hash::bridge_released_coin_12(&c, net, &dest, &nf);
    assert_ne!(tree.root(), r_before);
    assert_eq!(tree.index_of(&coin), 0, "released coin live in S");
    assert_eq!(registry.balance(&chain_id), reserve0 - amount, "reserve debited");
    eprintln!("PERMISSIONLESS E2E: registered verifier → RELEASE (trusted-bound) → minted, debited ✓");

    let bal = registry.balance(&chain_id);
    let nroot = nullifier.root(&c);
    let attacker = wrap_real_work24(&make_work24_bundle(HP_NBITS));
    let att_vk_bytes = attacker.0.verifier_only.to_bytes().expect("verifier-only data encodes");
    let nf_att = w(0x5151);
    let theft = WrapRelease { chain_id: &chain_id, amount, dest: &dest, nf: &nf_att, vk_bytes: &att_vk_bytes, proof: &attacker.1 };
    assert_eq!(
        verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &theft),
        Err(WrapReleaseError::BadProofOrVk),
        "an attacker's own verifier must be rejected: the gate uses the chain's registered commit"
    );
    assert_eq!(registry.balance(&chain_id), bal, "reserve UNCHANGED — drain-any-chain blocked");
    assert_eq!(nullifier.root(&c), nroot, "nullifier UNCHANGED");
    eprintln!("PERMISSIONLESS E2E NEG: attacker's own verifier for a chain registered with another REJECTED (Finding-1 drain blocked) ✓");

    let dest_attacker = w(0x9999);
    let redirect = WrapRelease { chain_id: &chain_id, amount, dest: &dest_attacker, nf: &nf, vk_bytes: &vk_bytes, proof: &proof };
    assert_eq!(verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &redirect), Err(WrapReleaseError::PiUnbound), "redirected dest REJECTED");
    eprintln!("PERMISSIONLESS E2E NEG: redirected dest REJECTED (PiUnbound) ✓");

    let bal = registry.balance(&chain_id);
    assert_eq!(verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &rel), Err(WrapReleaseError::Apply), "replay REJECTED");
    assert_eq!(registry.balance(&chain_id), bal, "reserve UNCHANGED on replay");
    eprintln!("PERMISSIONLESS E2E NEG: replay REJECTED (Apply) ✓");

    let stale_head = w(0x0BAD);
    let dest_s = w(0x7777);
    let burn_id_s = w(0x7005);
    let nf_s = expected_nf(&c, &chain_id, &burn_id_s);
    let pis_s = BurnPIs { remote_chain_id: chain_id, anchored_head: stale_head, burn_contract, amount, dest_owner: dest_s, nf: nf_s, burn_id: burn_id_s };
    let (data_s, proof_s) = wrap_real_burn(&make_burn_bundle(&pis_s));
    let vk_s = data_s.verifier_only.to_bytes().expect("verifier-only data encodes");
    let stale = WrapRelease { chain_id: &chain_id, amount, dest: &dest_s, nf: &nf_s, vk_bytes: &vk_s, proof: &proof_s };
    assert_eq!(verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &stale), Err(WrapReleaseError::PiUnbound), "burn vs a head != registry anchor REJECTED (StaleAnchor)");
    eprintln!("PERMISSIONLESS E2E NEG: burn proven vs wrong (non-registry) anchor REJECTED (StaleAnchor) ✓");

    let dest_u = w(0x3333);
    let big = 300_000u64;
    let burn_id_u = w(0x7006);
    let nf_u = expected_nf(&c, &chain_id, &burn_id_u);
    let pis_u = BurnPIs { remote_chain_id: chain_id, anchored_head: anchor, burn_contract, amount: big, dest_owner: dest_u, nf: nf_u, burn_id: burn_id_u };
    let (data_u, proof_u) = wrap_real_burn(&make_burn_bundle(&pis_u));
    let vk_u = data_u.verifier_only.to_bytes().expect("verifier-only data encodes");
    let bal = registry.balance(&chain_id);
    let unbacked = WrapRelease { chain_id: &chain_id, amount: big, dest: &dest_u, nf: &nf_u, vk_bytes: &vk_u, proof: &proof_u };
    assert_eq!(verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &unbacked), Err(WrapReleaseError::Apply), "unbacked release REJECTED (no mint-from-nothing)");
    assert_eq!(registry.balance(&chain_id), bal, "reserve UNCHANGED on unbacked");
    eprintln!("PERMISSIONLESS E2E NEG: unbacked release REJECTED (Apply) ✓");

    let dest_b = w(0x4444);
    let tiny = 100u64;
    let burn_id_b = w(0x7007);
    let nf_bf = expected_nf(&c, &chain_id, &burn_id_b);
    let pis_b = BurnPIs { remote_chain_id: chain_id, anchored_head: anchor, burn_contract, amount: tiny, dest_owner: dest_b, nf: nf_bf, burn_id: burn_id_b };
    let (data_b, proof_b) = wrap_real_burn(&make_burn_bundle(&pis_b));
    let vk_bf = data_b.verifier_only.to_bytes().expect("verifier-only data encodes");
    let below = WrapRelease { chain_id: &chain_id, amount: tiny, dest: &dest_b, nf: &nf_bf, vk_bytes: &vk_bf, proof: &proof_b };
    assert_eq!(verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &below), Err(WrapReleaseError::BelowFee), "below-fee REJECTED");
    eprintln!("PERMISSIONLESS E2E NEG: below-fee REJECTED (BelowFee) ✓");

    let unreg = w(0xDEAD);
    let unreg_rel = WrapRelease { chain_id: &unreg, amount, dest: &dest, nf: &nf, vk_bytes: &vk_bytes, proof: &proof };
    assert_eq!(verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &unreg_rel), Err(WrapReleaseError::Unregistered), "unregistered chain REJECTED");
    eprintln!("PERMISSIONLESS E2E NEG: unregistered chain REJECTED (Unregistered) ✓");

    let huge = (u32::MAX as u64) + 1;
    let nf_hu = w(0x1234);
    let over = WrapRelease { chain_id: &chain_id, amount: huge, dest: &dest, nf: &nf_hu, vk_bytes: &vk_bytes, proof: &proof };
    assert_eq!(verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &over), Err(WrapReleaseError::AmountRange), "amount >= 2^32 REJECTED (aliasing)");
    eprintln!("PERMISSIONLESS E2E NEG: amount >= 2^32 REJECTED (AmountRange) ✓");

    let cap = specie_prover::state_machine::MAX_RELEASE_AMOUNT;
    let root_before = tree.root();
    let null_before = nullifier.root(&c);
    let balance_before = registry.balance(&chain_id);
    let over_cap = WrapRelease { chain_id: &chain_id, amount: cap + 1, dest: &dest, nf: &nf, vk_bytes: &vk_bytes, proof: &proof };
    assert_eq!(verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &over_cap), Err(WrapReleaseError::AmountLimitExceeded), "gross cap + 1 rejected by the wrap gate");
    let at_cap = WrapRelease { chain_id: &chain_id, amount: cap, dest: &dest, nf: &nf, vk_bytes: &vk_bytes, proof: &proof };
    assert_eq!(verify_and_apply_wrap_release(&c, &mut tree, &mut registry, &mut nullifier, canonical, &reg, &at_cap), Err(WrapReleaseError::PiUnbound), "gross at the cap passes that guard, then fails the intentionally mismatched proof amount");
    assert_eq!(tree.root(), root_before, "gross-cap rejects leave the state tree unchanged");
    assert_eq!(nullifier.root(&c), null_before, "gross-cap rejects leave nullifiers unchanged");
    assert_eq!(registry.balance(&chain_id), balance_before, "gross-cap rejects leave the reserve unchanged");
    eprintln!("PERMISSIONLESS E2E NEG: gross above cap REJECTED (AmountLimitExceeded), at cap passes guard ✓");
}

#[test]
fn supplied_wrap_survives_hostile_vk_bytes() {
    let c = Consts24::frozen();
    let dest = w(0x2000);
    let amount = 25_000u64;
    let nf = expected_nf(&c, &w(0x1000), &w(0x7008));
    let pis = BurnPIs { remote_chain_id: w(0x1000), anchored_head: w(0x11), burn_contract: w(0x9), amount, dest_owner: dest, nf, burn_id: w(0x7008) };
    let (data, proof) = wrap_real_burn(&make_burn_bundle(&pis));
    let real = data.verifier_only.to_bytes().expect("verifier-only data encodes");

    let dummy_commit = w(0);
    let garbage = vec![0xABu8; 512];
    let trunc = real[..24].to_vec();
    let huge = vec![0u8; MAX_WRAP_VK_BYTES + 1];
    let mut craft = real.clone();
    craft[0..8].copy_from_slice(&(1u64 << 60).to_le_bytes());
    let mut craft_small = real.clone();
    let canon_h = data.common.config.fri_config.cap_height as u64;
    craft_small[0..8].copy_from_slice(&(canon_h + 1).to_le_bytes());

    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r_garbage = verify_supplied_wrap(&garbage, &proof, &dummy_commit, &data.common);
    let r_trunc = verify_supplied_wrap(&trunc, &proof, &dummy_commit, &data.common);
    let r_huge = verify_supplied_wrap(&huge, &proof, &dummy_commit, &data.common);
    let r_craft = verify_supplied_wrap(&craft, &proof, &dummy_commit, &data.common);
    let r_craft_small = verify_supplied_wrap(&craft_small, &proof, &dummy_commit, &data.common);
    std::panic::set_hook(prev);

    assert!(!r_garbage, "malformed VK bytes (matching commit) must be REJECTED, not crash the node");
    assert!(!r_trunc, "truncated VK bytes (matching commit) must be REJECTED, not crash the node");
    assert!(!r_huge, "oversized VK bytes must be rejected by the size cap");
    assert!(!r_craft, "crafted huge cap_height (2^60) must be REJECTED without crashing");
    assert!(!r_craft_small, "wrong (non-canonical) cap_height must be REJECTED by the shape pre-check");
    eprintln!("HOSTILE VK: malformed / truncated / oversized / crafted-huge-height / wrong-height all REJECTED without crashing — closure = verifier_only-only parse + trusted canonical common ✓");
}

#[test]
fn wrap_proof_deserialization_is_bounded() {
    let c = Consts24::frozen();
    let dest = w(0x2000);
    let amount = 25_000u64;
    let nf = expected_nf(&c, &w(0x1000), &w(0x7009));
    let pis = BurnPIs { remote_chain_id: w(0x1000), anchored_head: w(0x11), burn_contract: w(0x9), amount, dest_owner: dest, nf, burn_id: w(0x7009) };
    let (data, proof) = wrap_real_burn(&make_burn_bundle(&pis));

    let good = proof.to_bytes();
    eprintln!(
        "BURN WRAP PROOF: {} bytes; bound MAX_WRAP_PROOF_BYTES = {} ({}), VK bound = {}",
        good.len(),
        specie_fold::MAX_WRAP_PROOF_BYTES,
        if good.len() <= specie_fold::MAX_WRAP_PROOF_BYTES { "fits" } else { "OVER" },
        specie_fold::MAX_WRAP_VK_BYTES,
    );
    let round = deserialize_wrap_proof(&good, &data.common).expect("a real proof must round-trip through the bounded parse");
    assert_eq!(round.public_inputs, proof.public_inputs, "bounded proof parse must recover the same PIs");

    let garbage = vec![0xCDu8; 4096];
    let trunc = good[..good.len() / 2].to_vec();
    let oversized = vec![0u8; specie_fold::MAX_WRAP_PROOF_BYTES + 1];

    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r_garbage = deserialize_wrap_proof(&garbage, &data.common);
    let r_trunc = deserialize_wrap_proof(&trunc, &data.common);
    let r_oversized = deserialize_wrap_proof(&oversized, &data.common);
    std::panic::set_hook(prev);

    assert!(r_garbage.is_none(), "garbage proof bytes must return None, not crash");
    assert!(r_trunc.is_none(), "truncated proof bytes must return None, not crash");
    assert!(r_oversized.is_none(), "oversized proof bytes must be rejected by the size cap");
    eprintln!("BOUNDED PROOF PARSE: real proof round-trips; garbage / truncated / oversized all rejected ✓");
}
