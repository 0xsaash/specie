//! Test: the node's coinbase-only block driven through the real C-ABI entry specie_fold_prove.
//!
//! Other tests use the direct Rust API; this one uses the C boundary with the node's exact inputs: a
//! 69-byte coinbase-only body, a 356-byte header, the genesis root bytes and a zero genesis id. It
//! checks that an all-zero header gives the documented precondition code rather than a panic, that a
//! correctly bound header proves with rc 0, that a byte-reversed groot and a tampered executionRoot
//! each return a clean rc, and that a refusal poisons the handle. Dev FRI.

use specie_fold::*;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Word12;
use specie_prover::tx_wire;

#[test]
fn cabi_specie_fold_prove_zero_header() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let cb_owner: Word12 = { let mut w = [F::new(0); 12]; w[0] = F::new(1); w };
    let body = tx_wire::serialize_producer_body(&[(50_000_000u64, cb_owner)], &[]);
    assert_eq!(body.len(), 69, "matches the node's 69-byte DIAG body");

    let prover = specie_fold_prover_new(1, 1);
    assert!(!prover.is_null(), "prover_new");

    let header = [0u8; 356];
    let groot: [u8; 48] = [
        0xd2,0x4b,0xa9,0x4f,0x54,0x27,0x22,0x1f,0x72,0x84,0xbc,0x4e,0x91,0x2d,0x59,0x1a,
        0x44,0xc4,0xa4,0x4d,0x76,0x67,0x2f,0x63,0x9c,0x26,0xda,0x42,0xc8,0xdf,0x6b,0x5b,
        0xef,0x8b,0xe4,0x74,0x30,0xad,0x8b,0x3b,0xc3,0x2d,0x35,0x4b,0x9e,0xf2,0x84,0x1a];
    let gid = [0u8; 32];
    let mut out = vec![0u8; 400_000];
    let mut outlen = out.len();

    let rc = unsafe {
        specie_fold_prove(
            prover, core::ptr::null(), 0,
            header.as_ptr(), body.as_ptr(), body.len(), 128,
            groot.as_ptr(), gid.as_ptr(), out.as_mut_ptr(), &mut outlen,
        )
    };
    let poisoned_rc = unsafe {
        specie_fold_prove(
            prover, core::ptr::null(), 0,
            header.as_ptr(), body.as_ptr(), body.len(), 128,
            groot.as_ptr(), gid.as_ptr(), out.as_mut_ptr(), &mut outlen,
        )
    };
    unsafe { specie_fold_prover_free(prover) };
    println!("specie_fold_prove(zero header) rc = {rc}; second call rc = {poisoned_rc}");
    assert_eq!(rc, 5, "base-step header stateRoot mismatch must return rc 5, not panic→rc 4");
    assert_eq!(poisoned_rc, 7, "the caught mismatch poisons the handle ⇒ rc 7 until a genesis reseed");
}

#[test]
fn cabi_specie_fold_prove_valid_header() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    use specie_prover::header::HEADER_LEN;

    let cb_owner: Word12 = { let mut w = [F::new(0); 12]; w[0] = F::new(1); w };
    let body = tx_wire::serialize_producer_body(&[(50_000_000u64, cb_owner)], &[]);

    let prover_ptr = specie_fold_prover_new(1, 1);
    assert!(!prover_ptr.is_null());
    // SAFETY: single-threaded test; we hold the only reference to the handle.
    let prover: &mut FoldProver = unsafe { &mut *prover_ptr };

    let genesis_root = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let dummy_hdr = [0u8; HEADER_LEN];
    let (dry_wrap, _) =
        specie_fold::testkit::build_block_or_explain(prover, &dummy_hdr, &body, 128, "dry-run block");
    let exec_root = word_bytes12_kb(&dry_wrap.public_inputs[42..54]);
    let r_new = prover.tree_root();
    let q_new = prover.ring_root();
    assert_eq!(prover.reset_to_empty_genesis(), genesis_root, "reseed to genesis after the dry run");

    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new), exec_root, 0);
    let header_bytes = hdr1.serialize();
    let groot = word_bytes12_kb(&genesis_root);

    let mut out = vec![0u8; 400_000];
    let mut outlen = out.len();
    let rc = unsafe {
        specie_fold_prove(
            prover_ptr, core::ptr::null(), 0,
            header_bytes.as_ptr(), body.as_ptr(), body.len(), 128,
            groot.as_ptr(), genesis_id.as_ptr(), out.as_mut_ptr(), &mut outlen,
        )
    };
    unsafe { specie_fold_prover_free(prover_ptr) };
    println!("specie_fold_prove(valid header, stateRoot=R′) rc = {rc}, agg {outlen} bytes");
    assert_eq!(rc, 0, "a header binding R′ must prove through the C-ABI (rc 0)");
    assert!(outlen > 0, "a valid aggregate was written");
}

#[test]
fn cabi_reversed_groot_is_clean_rc_not_panic() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    use specie_prover::header::HEADER_LEN;

    let cb_owner: Word12 = { let mut w = [F::new(0); 12]; w[0] = F::new(1); w };
    let body = tx_wire::serialize_producer_body(&[(50_000_000u64, cb_owner)], &[]);

    let prover_ptr = specie_fold_prover_new(1, 1);
    assert!(!prover_ptr.is_null());
    let prover: &mut FoldProver = unsafe { &mut *prover_ptr };

    let genesis_root = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let dummy_hdr = [0u8; HEADER_LEN];
    let (dry_wrap, _) =
        specie_fold::testkit::build_block_or_explain(prover, &dummy_hdr, &body, 128, "dry-run block");
    let exec_root = word_bytes12_kb(&dry_wrap.public_inputs[42..54]);
    let r_new = prover.tree_root();
    let q_new = prover.ring_root();
    assert_eq!(prover.reset_to_empty_genesis(), genesis_root, "reseed to genesis after the dry run");

    let hdr1 = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new), exec_root, 0);
    let header_bytes = hdr1.serialize();
    let mut groot_rev = word_bytes12_kb(&genesis_root);
    for limb in groot_rev.chunks_mut(4) { limb.reverse(); }
    assert_ne!(groot_rev, word_bytes12_kb(&genesis_root), "the reversed groot differs from the correct one");

    let mut out = vec![0u8; 400_000];
    let mut outlen = out.len();
    let rc = unsafe {
        specie_fold_prove(
            prover_ptr, core::ptr::null(), 0,
            header_bytes.as_ptr(), body.as_ptr(), body.len(), 128,
            groot_rev.as_ptr(), genesis_id.as_ptr(), out.as_mut_ptr(), &mut outlen,
        )
    };
    unsafe { specie_fold_prover_free(prover_ptr) };
    println!("specie_fold_prove(reversed groot) rc = {rc} (expect 2 non-canonical or 5 entry-weld)");
    assert_ne!(rc, 4, "a wrong groot MUST NOT be a panic-backstop rc 4 (chain halt)");
    assert_ne!(rc, 0, "a wrong groot MUST NOT silently prove (rc 0)");
    assert!(rc == 2 || rc == 5, "reversed groot must be a documented clean rc (2 non-canonical / 5 entry-weld), got {rc}");
}

#[test]
fn cabi_specie_fold_prove_tampered_execroot() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    use specie_prover::header::HEADER_LEN;

    let cb_owner: Word12 = { let mut w = [F::new(0); 12]; w[0] = F::new(1); w };
    let body = tx_wire::serialize_producer_body(&[(50_000_000u64, cb_owner)], &[]);

    let prover_ptr = specie_fold_prover_new(1, 1);
    assert!(!prover_ptr.is_null());
    let prover: &mut FoldProver = unsafe { &mut *prover_ptr };

    let genesis_root = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let dummy_hdr = [0u8; HEADER_LEN];
    let (dry_wrap, _) =
        specie_fold::testkit::build_block_or_explain(prover, &dummy_hdr, &body, 128, "dry-run block");
    let real_execroot = word_bytes12_kb(&dry_wrap.public_inputs[42..54]);
    let r_new = prover.tree_root();
    let q_new = prover.ring_root();
    assert_eq!(prover.reset_to_empty_genesis(), genesis_root, "reseed to genesis after the dry run");

    let bad_execroot = word_bytes12_kb(&r_new);
    assert_ne!(bad_execroot, real_execroot, "the tampered execRoot must differ from the block's op-digest");
    let hdr_bad = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new), bad_execroot, 0);
    let header_bytes = hdr_bad.serialize();
    let groot = word_bytes12_kb(&genesis_root);

    let mut out = vec![0u8; 400_000];
    let mut outlen = out.len();
    let rc = unsafe {
        specie_fold_prove(
            prover_ptr, core::ptr::null(), 0,
            header_bytes.as_ptr(), body.as_ptr(), body.len(), 128,
            groot.as_ptr(), genesis_id.as_ptr(), out.as_mut_ptr(), &mut outlen,
        )
    };
    let poisoned_rc = unsafe {
        specie_fold_prove(
            prover_ptr, core::ptr::null(), 0,
            header_bytes.as_ptr(), body.as_ptr(), body.len(), 128,
            groot.as_ptr(), genesis_id.as_ptr(), out.as_mut_ptr(), &mut outlen,
        )
    };
    unsafe { specie_fold_prover_free(prover_ptr) };
    println!("specie_fold_prove(tampered executionRoot) rc = {rc}; second call rc = {poisoned_rc}");
    assert_eq!(rc, 5, "header executionRoot not binding the proven op-digest must return rc 5, not panic→rc 4");
    assert_eq!(poisoned_rc, 7, "the caught execRoot mismatch poisons the handle ⇒ rc 7 until a genesis reseed");
}
