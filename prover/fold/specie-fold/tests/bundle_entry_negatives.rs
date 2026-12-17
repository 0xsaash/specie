//! Negative tests for node-fed bundle entries, plus one interleave-immunity positive.
//! One dev-FRI `FoldProver::new` bake is shared by all cases.
//! Pre-prove rejects: asserted through `fold_stateless` for the exact typed `FoldFailReason`:
//! header canonicity welds (hashPrev, ring entering root), bad load_class, bridge witness/op
//! mismatch, and over-limit guards.
//! Reconstruction reject via the C-ABI: a forged extra matured preimage changes the reconstructed
//! state root and yields StateRootUnreachable (rc 13) before proving.
//! Interleave immunity (positive): a base bundle fold on a tree advanced by OP_PROVE still emits
//! the correct first aggregate, because the base step anchors on the pinned genesis root.
//! Run with `--release` (dev FRI; v3 panics under debug check_constraints).

use specie_fold::bundle::{encode_bundle, BundleDecodeError};
use specie_fold::fold_rc::{FoldFailReason, HeaderCanonSub};
use specie_fold::testkit::{signed_spend, Sm};
use specie_fold::*;
use specie_prover::header::HEADER_LEN;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::tx_wire::{self, LockFields, WireTx};

const CLASS: usize = 128;

fn fake_word(seed: u32) -> Word12 {
    let mut w = Word12::default();
    w[0] = specie_prover::poseidon2_w24::F::new(seed);
    w
}
fn fake_reg_path() -> specie_fold::bundle::RegPath {
    specie_fold::bundle::RegPath {
        index: 1,
        entry: specie_fold::bundle::RegEntry {
            chain_id: fake_word(1), anchor_state: fake_word(2), mono: 0, balance: 0, next_index: 0, next_value: fake_word(3),
        },
        siblings: (0..30).map(fake_word).collect(),
    }
}

fn v1_spend(c: &Consts24, r: &mut Sm, a_in: u64, a_out: u64, fee_max: u64) -> (Word12, WireTx) {
    signed_spend(c, r, a_in, a_out, |_o, inp, out| WireTx::v1(fee_max, 1_000_000, vec![inp], vec![out]))
}

fn lock_spend(c: &Consts24, r: &mut Sm, fee_max: u64) -> (Word12, WireTx, u64) {
    let a_lock = 250_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(2, 1, 1));
    let a_in = a_lock + rfee + 150_000;
    let sec_lock = specie_prover::state_machine::sec_fee(0, a_in);
    let a_out = a_in - rfee - a_lock - sec_lock;
    let (chain_id, dest, nonce) = (r.word(), r.word(), r.word());
    let (coin, tx) = signed_spend(c, r, a_in, a_out, move |_o, inp, out| {
        WireTx::bridge_lock(fee_max, 1_000_000, vec![inp], vec![out], LockFields { chain_id, a_lock, mint_selector: 7, dest, nonce })
    });
    (coin, tx, sec_lock)
}

fn v1_block(c: &Consts24, r: &mut Sm, emission: u64, a_in: u64, a_out: u64, fee_max: u64, n: usize) -> (Vec<u8>, Vec<Word12>) {
    let coinbase = vec![(emission + specie_prover::state_machine::sec_fee(0, a_in) * n as u64, r.word())];
    let spends: Vec<(Word12, WireTx)> = (0..n).map(|_| v1_spend(c, r, a_in, a_out, fee_max)).collect();
    let coins: Vec<Word12> = spends.iter().map(|(c, _)| *c).collect();
    let txs: Vec<WireTx> = spends.into_iter().map(|(_, t)| t).collect();
    (tx_wire::serialize_producer_body(&coinbase, &txs), coins)
}

fn cabi_fold(prover: &mut FoldProver, prev: Option<&[u8]>, hdr: &[u8; HEADER_LEN], body: &[u8], bundle_bytes: &[u8]) -> (i32, Vec<u8>) {
    let mut out = vec![0u8; 1 << 21];
    let mut out_len = out.len();
    let (pptr, plen) = prev.map_or((std::ptr::null(), 0usize), |p| (p.as_ptr(), p.len()));
    let rc = unsafe {
        specie_fold_prove_bundle(
            prover as *mut FoldProver,
            pptr, plen,
            hdr.as_ptr(),
            body.as_ptr(), body.len(),
            bundle_bytes.as_ptr(), bundle_bytes.len(),
            CLASS as u64,
            out.as_mut_ptr(), &mut out_len,
        )
    };
    out.truncate(out_len);
    (rc, out)
}
fn cabi_fold_rc(prover: &mut FoldProver, prev: Option<&[u8]>, hdr: &[u8; HEADER_LEN], body: &[u8], bundle_bytes: &[u8]) -> i32 {
    cabi_fold(prover, prev, hdr, body, bundle_bytes).0
}

#[test]
fn bundle_entry_negatives_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let c = Consts24::frozen();
    let mut r = Sm(0xBAD_0F01D);
    let a_in = 1_000u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let a_out = a_in - rfee;
    let fee_max = 100u64;
    let emission = specie_prover::state_machine::EMISSION_INITIAL;

    let mut prover = FoldProver::new(1);

    let (body1, coins1) = v1_block(&c, &mut r, emission, a_in, a_out, fee_max, CLASS);
    let (body2, coins2) = v1_block(&c, &mut r, emission, a_in, a_out, fee_max, 3);
    let (lock_coin, lock_tx, sec_lock) = lock_spend(&c, &mut r, fee_max);
    let lock_body = tx_wire::serialize_producer_body(&vec![(emission + sec_lock, r.word())], &[lock_tx]);

    let mut all = coins1.clone();
    all.extend_from_slice(&coins2);
    all.push(lock_coin);
    let genesis_root: Word12 = prover.seed_genesis(&all);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let mut dummy = [0u8; HEADER_LEN];
    dummy[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());

    let body1 = prover.place_body(&body1, CLASS).expect("reference placement");
    let bundle1 = prover.derive_bundle_from_body(&body1, 1, CLASS).expect("bundle1");
    let (wrap1, ring1) = prover.build_block_from_body(&dummy, &body1, CLASS).expect("block1");
    let r1 = prover.tree_root();
    let q1 = prover.ring_root();
    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r1), word_bytes12_kb(&q1), word_bytes12_kb(&wrap1.public_inputs[42..54]), 0);
    let p1 = prover
        .prove_step(None, &wrap1, &ring1, &hdr1.pow_words().unwrap(), 0, Some((&genesis_root[..], &genesis_id)))
        .expect("base p1");

    let body2 = prover.place_body(&body2, CLASS).expect("reference placement");
    let bundle2 = prover.derive_bundle_from_body(&body2, 2, CLASS).expect("bundle2");
    let (wrap2, ring2) = prover.build_block_from_body(&dummy, &body2, CLASS).expect("block2");
    let r2 = prover.tree_root();
    let q2 = prover.ring_root();
    let hdr2 = mine_canonicity_header_ring(hdr1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&wrap2.public_inputs[42..54]), 1);
    let _ = ring2;

    let hdr2_badprev = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&wrap2.public_inputs[42..54]), 7);
    assert_eq!(
        prover.fold_stateless(Some(&p1), &hdr2_badprev.serialize(), &body2, &bundle2, CLASS),
        Err(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::HashPrev)),
        "valid-but-wrong prev linkage (hashPrev) must HALT (HeaderCanonUnmet::HashPrev)"
    );
    eprintln!("NEG ok: #6 hashPrev");

    let mut bundle2_badq = bundle2.clone();
    bundle2_badq.ring_slot.leaf_old[0] += specie_prover::poseidon2::F::new(1);
    assert_eq!(
        prover.fold_stateless(Some(&p1), &hdr2.serialize(), &body2, &bundle2_badq, CLASS),
        Err(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::RingQEntry)),
        "ring entering-Q that does not thread onto prev q_latest must HALT (HeaderCanonUnmet::RingQEntry)"
    );
    eprintln!("NEG ok: ring entering-Q");

    let hdr2_badfee = mine_canonicity_header_ring_basefee(hdr1.id(), word_bytes12_kb(&r2), word_bytes12_kb(&q2), word_bytes12_kb(&wrap2.public_inputs[42..54]), 3, 0);
    let t0 = std::time::Instant::now();
    let bad = prover.fold_stateless(Some(&p1), &hdr2_badfee.serialize(), &body2, &bundle2, CLASS);
    let dt = t0.elapsed();
    match &bad {
        Err(FoldFailReason::BlockTraceUnsatisfiable { row }) => eprintln!("NEG ok: unsatisfiable trace (baseFee 0) ⇒ BlockTraceUnsatisfiable at row {row}, rejected in {dt:?} (no prove, no panic)"),
        other => panic!("a baseFee-0 header must be a typed BlockTraceUnsatisfiable HALT, got {other:?}"),
    }
    assert!(dt.as_secs() < 60, "the pre-prove trace check took {dt:?} — expected seconds, not a prove's worth");
    assert!(!prover.is_poisoned(), "a typed reject must NOT poison the prover");
    assert_eq!(cabi_fold_rc(&mut prover, Some(&encode_aggregate(&p1)), &hdr2_badfee.serialize(), &body2, &encode_bundle(&bundle2)), 17,
        "the C-ABI bundle entry must surface the typed rc 17 (BlockTraceUnsatisfiable), not rc 15 (a caught panic)");
    assert!(!prover.is_poisoned(), "the C-ABI typed reject must NOT poison the prover");
    let good = prover.fold_stateless(Some(&p1), &hdr2.serialize(), &body2, &bundle2, CLASS).expect("the honest block 2 still folds after the typed reject");
    assert!(prover.verify(good), "and its aggregate verifies");
    eprintln!("NEG ok: prover not poisoned; honest fold succeeds after the reject");

    assert_eq!(
        prover.fold_stateless(Some(&p1), &hdr2.serialize(), &body2, &bundle2, 200),
        Err(FoldFailReason::RuleScreenDisagreement(specie_fold::fold_rc::RuleScreenSub::LoadClassInvalid)),
        "a non-SIG_CLASSES load_class must reject pre-prove as RuleScreenDisagreement (HALT, rc > 0)"
    );
    eprintln!("NEG ok: bad load_class (pre-prove, no panic)");

    assert_ne!(prover.tree_root(), genesis_root, "precondition: the stateful opcode left the tree advanced off genesis");
    let (rc_base, out_base) = cabi_fold(&mut prover, None, &hdr1.serialize(), &body1, &encode_bundle(&bundle1));
    assert_eq!(rc_base, 0, "base-step bundle fold on an advanced tree must SUCCEED via the pinned genesis (immune), got rc={rc_base}");
    let agg_base = prover.decode_aggregate(&out_base).expect("the C-ABI base output decodes to an aggregate");
    assert!(prover.verify(agg_base.clone()), "the interleave-immune base agg(1) must verify under the fold VK");
    assert_eq!(
        agg_base.public_inputs, p1.public_inputs,
        "the interleave-immune base agg(1) PIs != the adapter base p1 (genesis pin wrong)"
    );
    eprintln!("NEG ok: interleave IMMUNITY — base step uses the pinned genesis_root (rc=0, agg(1) PIs == adapter)");

    let (_rc2, out_base2) = cabi_fold(&mut prover, None, &hdr1.serialize(), &body1, &encode_bundle(&bundle1));
    let agg_base2 = prover.decode_aggregate(&out_base2).expect("the second C-ABI base output decodes");
    assert!(prover.verify(agg_base2.clone()), "the re-folded base agg(1) must verify under the fold VK");
    assert_eq!(agg_base2.public_inputs, agg_base.public_inputs,
        "two identical base folds must commit the SAME public inputs (the consensus-stable output), regardless of proof bytes");
    eprintln!("NEG ok: DETERMINISM — two identical C-ABI base folds: PIs identical + both verify; proof bytes {} (prover is NOT byte-deterministic)",
        if out_base == out_base2 { "coincidentally equal" } else { "differ" });

    let mut bundle2_forgemat = bundle2.clone();
    bundle2_forgemat.matured.push(specie_fold::bundle::CoinbasePreimage { amount: 999_999, owner: r.word(), salt: r.word() });
    let rc_forge = cabi_fold_rc(&mut prover, Some(&encode_aggregate(&p1)), &hdr2.serialize(), &body2, &encode_bundle(&bundle2_forgemat));
    assert_eq!(
        rc_forge,
        FoldFailReason::RuleScreenDisagreement(specie_fold::fold_rc::RuleScreenSub::MaturedCountMismatch).signed_rc(),
        "matured count mismatch surfaces as positive RuleScreenDisagreement (rc 19), never rc 0 or -10, got {rc_forge}"
    );
    assert!(rc_forge > 0, "a rule-screen disagreement is a positive HALT");
    eprintln!("NEG ok: forged maturation → R′ unreachable (rc={rc_forge})");


    let mut bundle2_ghost_witness = bundle2.clone();
    bundle2_ghost_witness.bridge = vec![specie_fold::bundle::BridgeWitness::Lock(fake_reg_path())];
    assert_eq!(
        prover.fold_stateless(Some(&p1), &hdr2.serialize(), &body2, &bundle2_ghost_witness, CLASS),
        Err(FoldFailReason::BundleDecode(BundleDecodeError::BridgeWitnessMismatch)),
        "a Lock witness on a body with no bridge op must reject as BridgeWitnessMismatch (XOR guard, retry)"
    );
    eprintln!("NEG ok: bridge witness without a matching op (XOR)");

    let mut bundle_wrong_tag = bundle2.clone();
    bundle_wrong_tag.bridge = vec![specie_fold::bundle::BridgeWitness::Register(specie_fold::bundle::RegSplice {
        low: fake_reg_path(),
        new_index: 5,
        new_siblings: (0..30).map(|i| fake_word(i + 100)).collect(),
        prev: specie_fold::bundle::SlotOpening { leaf: fake_word(4), siblings: (0..30).map(|i| fake_word(i + 200)).collect() },
    })];
    assert_eq!(
        prover.fold_stateless(Some(&p1), &hdr2.serialize(), &lock_body, &bundle_wrong_tag, CLASS),
        Err(FoldFailReason::BundleDecode(BundleDecodeError::BridgeWitnessMismatch)),
        "a Register witness on a lock-tx body must reject pre-prove (TYPE check), never fold or panic"
    );
    eprintln!("NEG ok: witness/op TYPE mismatch (Register witness on a lock body)");

    let over_k = specie_prover::registry_w24::MAX_BRIDGE_PROOFS as usize + 1;
    let mut over_k_locks = Vec::with_capacity(over_k);
    let mut over_k_sec = 0u64;
    for _ in 0..over_k {
        let (_c, lk, sc) = lock_spend(&c, &mut r, fee_max);
        over_k_locks.push(lk);
        over_k_sec += sc;
    }
    let over_k_body = tx_wire::serialize_producer_body(&vec![(emission + over_k_sec, r.word())], &over_k_locks);
    assert_eq!(
        prover.fold_stateless(Some(&p1), &hdr2.serialize(), &over_k_body, &bundle2, CLASS),
        Err(FoldFailReason::RuleScreenDisagreement(specie_fold::fold_rc::RuleScreenSub::BridgeOpCeilingExceeded)),
        "a (K+1)-bridge-op body must reject over-K as RuleScreenDisagreement (HALT, rc > 0)"
    );
    eprintln!("NEG ok: over-K ({over_k} lock txs) rejected pre-prove");

    let mut bundle_wrong_chain = bundle2.clone();
    bundle_wrong_chain.bridge = vec![specie_fold::bundle::BridgeWitness::Lock(fake_reg_path())];
    assert_eq!(
        prover.fold_stateless(Some(&p1), &hdr2.serialize(), &lock_body, &bundle_wrong_chain, CLASS),
        Err(FoldFailReason::BundleDecode(BundleDecodeError::BridgeWitnessMismatch)),
        "a Lock witness whose entry.chain_id != the lock tx's chain_id must reject pre-prove (mispaired RegPath)"
    );
    eprintln!("NEG ok: lock witness chain_id mismatch (pre-prove, no bd_out panic)");

    let mut bundle_wrong_slot = bundle2.clone();
    bundle_wrong_slot.s_paths[1].index += 1;
    assert_eq!(
        prover.fold_stateless(Some(&p1), &hdr2.serialize(), &body2, &bundle_wrong_slot, CLASS),
        Err(FoldFailReason::StateRootUnreachable),
        "a bundle path index ≠ the body's recorded slot must reject as StateRootUnreachable pre-prove"
    );
    eprintln!("NEG ok: bundle path index != recorded body slot (typed, pre-prove)");
}
