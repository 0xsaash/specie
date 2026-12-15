//! Tests the specie_xmss_* wallet ABI: keygen, BDS-backed signing, cursor persistence, verify.
//!
//! The leaf cursor is the whole one-time discipline: signing twice with one leaf discloses that
//! leaf's WOTS key, and since the auth path is public a forger could then spend any coin at that
//! address. The tests check that the API shape makes this hard: the cursor only moves forward,
//! signing advances it, and a restored state resumes where it left off rather than at zero.
//! Run with --release (keygen at H=16 materializes 2^16 leaves).

use std::ffi::c_void;
use std::ptr;

use specie_prover::wallet_abi::{
    specie_xmss_cursor, specie_xmss_free, specie_xmss_height, specie_xmss_keygen, specie_xmss_sig_bytes,
    specie_xmss_sign, specie_xmss_state_load, specie_xmss_state_save, specie_xmss_verify, SPECIE_INVALID,
    SPECIE_OK,
};

fn sk_seed(v: u8) -> [u8; 48] {
    let mut b = [0u8; 48];
    for (i, x) in b.iter_mut().enumerate() {
        *x = if i % 4 == 3 { 0 } else { v.wrapping_add(i as u8) };
    }
    b
}
fn kp_tree(v: u8) -> [u8; 16] {
    let mut b = [0u8; 16];
    for (i, x) in b.iter_mut().enumerate() {
        *x = if i % 4 == 3 { 0 } else { v.wrapping_add(i as u8).wrapping_mul(3) };
    }
    b
}
fn msg(v: u8) -> [u8; 48] {
    let mut b = [0u8; 48];
    for (i, x) in b.iter_mut().enumerate() {
        *x = if i % 4 == 3 { 0 } else { v.wrapping_mul(7).wrapping_add(i as u8) };
    }
    b
}

struct Handle(*mut c_void);
impl Drop for Handle {
    fn drop(&mut self) {
        unsafe { specie_xmss_free(self.0) };
    }
}

fn keygen(seed: u8, kp: u8) -> (Handle, [u8; 48]) {
    let mut root = [0u8; 48];
    let mut h: *mut c_void = ptr::null_mut();
    let rc = unsafe { specie_xmss_keygen(sk_seed(seed).as_ptr(), kp_tree(kp).as_ptr(), root.as_mut_ptr(), &mut h) };
    assert_eq!(rc, SPECIE_OK, "keygen must succeed");
    assert!(!h.is_null());
    (Handle(h), root)
}

fn sign(h: &Handle, m: &[u8; 48]) -> Vec<u8> {
    let mut sig = vec![0u8; specie_xmss_sig_bytes()];
    let rc = unsafe { specie_xmss_sign(h.0, m.as_ptr(), sig.as_mut_ptr(), sig.len()) };
    assert_eq!(rc, SPECIE_OK, "sign must succeed");
    sig
}

fn cursor(h: &Handle) -> (u64, u64) {
    let (mut leaf, mut rem) = (0u64, 0u64);
    let rc = unsafe { specie_xmss_cursor(h.0, &mut leaf, &mut rem) };
    assert_eq!(rc, SPECIE_OK);
    (leaf, rem)
}

fn save(h: &Handle) -> Vec<u8> {
    let mut len = 0usize;
    assert_eq!(unsafe { specie_xmss_state_save(h.0, ptr::null_mut(), &mut len) }, SPECIE_OK, "length query");
    assert!(len > 0);
    let mut buf = vec![0u8; len];
    let mut cap = len;
    assert_eq!(unsafe { specie_xmss_state_save(h.0, buf.as_mut_ptr(), &mut cap) }, SPECIE_OK);
    buf
}

#[test]
fn keygen_signs_and_verifies_against_the_root() {
    let (h, root) = keygen(1, 2);
    assert_eq!(specie_xmss_height(), 16);
    assert_eq!(specie_xmss_sig_bytes(), 7192);

    let m = msg(9);
    let sig = sign(&h, &m);
    assert_eq!(sig.len(), 7192);
    assert_eq!(
        unsafe { specie_xmss_verify(root.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len()) },
        SPECIE_OK,
        "a signature must verify against the address ROOT"
    );
}

#[test]
fn signing_advances_the_cursor_and_never_repeats_a_leaf() {
    let (h, root) = keygen(3, 4);
    assert_eq!(cursor(&h).0, 0, "a fresh signer starts at leaf 0");

    let mut seen = Vec::new();
    for i in 0..8u8 {
        let m = msg(i);
        let sig = sign(&h, &m);
        assert_eq!(
            unsafe { specie_xmss_verify(root.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len()) },
            SPECIE_OK
        );
        let li_off = 6404 + 16 * 48;
        let leaf = u32::from_le_bytes(sig[li_off..li_off + 4].try_into().unwrap());
        seen.push(leaf);
        assert_eq!(cursor(&h).0, (i as u64) + 1, "cursor advances once per signature");
    }
    assert_eq!(seen, (0..8u32).collect::<Vec<_>>(), "leaves are consumed in order, never repeated");
}

#[test]
fn cursor_reports_remaining_capacity() {
    let (h, _) = keygen(5, 6);
    let (leaf, rem) = cursor(&h);
    assert_eq!(leaf, 0);
    assert_eq!(rem, 1u64 << 16, "a fresh address has 2^H signatures");
    sign(&h, &msg(1));
    assert_eq!(cursor(&h), (1, (1u64 << 16) - 1));
}

#[test]
fn saved_state_resumes_at_the_same_leaf_not_at_zero() {
    let (h, root) = keygen(7, 8);
    for i in 0..5u8 {
        sign(&h, &msg(i));
    }
    assert_eq!(cursor(&h).0, 5);
    let blob = save(&h);
    drop(h);

    let mut h2: *mut c_void = ptr::null_mut();
    assert_eq!(
        unsafe { specie_xmss_state_load(blob.as_ptr(), blob.len(), &mut h2) },
        SPECIE_OK,
        "a saved state must load"
    );
    let h2 = Handle(h2);
    assert_eq!(cursor(&h2).0, 5, "the restored signer resumes at leaf 5, NOT at 0");

    let m = msg(99);
    let sig = sign(&h2, &m);
    let li_off = 6404 + 16 * 48;
    assert_eq!(u32::from_le_bytes(sig[li_off..li_off + 4].try_into().unwrap()), 5);
    assert_eq!(
        unsafe { specie_xmss_verify(root.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len()) },
        SPECIE_OK,
        "signatures after a restore still verify against the same root"
    );
}

#[test]
fn restore_is_indistinguishable_from_never_restarting() {
    let (a, _) = keygen(11, 12);
    let (b, _) = keygen(11, 12);
    for i in 0..4u8 {
        sign(&a, &msg(i));
        sign(&b, &msg(i));
    }
    let blob = save(&b);
    drop(b);
    let mut hb: *mut c_void = ptr::null_mut();
    assert_eq!(unsafe { specie_xmss_state_load(blob.as_ptr(), blob.len(), &mut hb) }, SPECIE_OK);
    let b = Handle(hb);

    for i in 4..12u8 {
        let m = msg(i);
        assert_eq!(sign(&a, &m), sign(&b, &m), "restored signer diverged at step {i}");
    }
}

#[test]
fn state_load_rejects_corruption() {
    let (h, _) = keygen(13, 14);
    sign(&h, &msg(1));
    let good = save(&h);

    let mut out: *mut c_void = ptr::null_mut();
    let mut bad = |b: &[u8]| unsafe { specie_xmss_state_load(b.as_ptr(), b.len(), &mut out) };

    assert_eq!(bad(&good[..good.len() - 1]), SPECIE_INVALID, "truncated state rejected");
    let mut longer = good.clone();
    longer.push(0);
    assert_eq!(bad(&longer), SPECIE_INVALID, "trailing bytes rejected");
    let mut wrong_magic = good.clone();
    wrong_magic[0] ^= 1;
    assert_eq!(bad(&wrong_magic), SPECIE_INVALID, "bad magic rejected");
    assert_eq!(bad(&[]), SPECIE_INVALID, "empty rejected");
    let mut noncanon = good.clone();
    let off = 4 + 4 + 4 + 4 + 8;
    noncanon[off..off + 4].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
    assert_eq!(bad(&noncanon), SPECIE_INVALID, "non-canonical limb rejected");
}

#[test]
fn signature_does_not_verify_under_another_address() {
    let (a, root_a) = keygen(21, 22);
    let (_b, root_b) = keygen(23, 24);
    assert_ne!(root_a, root_b);

    let m = msg(5);
    let sig = sign(&a, &m);
    assert_eq!(unsafe { specie_xmss_verify(root_a.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len()) }, SPECIE_OK);
    assert_eq!(
        unsafe { specie_xmss_verify(root_b.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len()) },
        SPECIE_INVALID,
        "a valid signature must NOT spend a coin owned by a different address"
    );
}

#[test]
fn verify_rejects_a_wrong_message_and_a_malformed_blob() {
    let (h, root) = keygen(31, 32);
    let m = msg(1);
    let sig = sign(&h, &m);
    assert_eq!(
        unsafe { specie_xmss_verify(root.as_ptr(), msg(2).as_ptr(), sig.as_ptr(), sig.len()) },
        SPECIE_INVALID,
        "a different message must not verify"
    );
    assert_eq!(
        unsafe { specie_xmss_verify(root.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len() - 1) },
        SPECIE_INVALID,
        "a truncated blob must be rejected at parse"
    );
}

#[test]
fn sign_refuses_an_undersized_buffer() {
    let (h, _) = keygen(41, 42);
    let mut small = vec![0u8; 6404];
    let rc = unsafe { specie_xmss_sign(h.0, msg(1).as_ptr(), small.as_mut_ptr(), small.len()) };
    assert_ne!(rc, SPECIE_OK, "an undersized buffer must be refused, not written past");
    assert_eq!(cursor(&h).0, 0, "a refused sign must NOT consume a leaf");
}

#[test]
fn specie_sig_verify_dispatches_to_xmss_not_bare_wots() {
    use specie_prover::wallet_abi::specie_sig_verify;

    let (h, root) = keygen(51, 52);
    let m = msg(7);
    let sig = sign(&h, &m);

    assert_eq!(
        unsafe { specie_sig_verify(root.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len()) },
        SPECIE_OK,
        "the generic entry point MUST accept a valid production signature against the ROOT"
    );
    assert_eq!(
        unsafe { specie_sig_verify(root.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len()) },
        unsafe { specie_xmss_verify(root.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len()) },
        "specie_sig_verify and specie_xmss_verify MUST NOT diverge"
    );

    let (_o, other_root) = keygen(53, 54);
    assert_eq!(
        unsafe { specie_sig_verify(root.as_ptr(), msg(8).as_ptr(), sig.as_ptr(), sig.len()) },
        SPECIE_INVALID
    );
    assert_eq!(
        unsafe { specie_sig_verify(other_root.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len()) },
        SPECIE_INVALID,
        "a signature must not spend another address's coin"
    );
    assert_eq!(
        unsafe { specie_sig_verify(root.as_ptr(), m.as_ptr(), sig.as_ptr(), 6404) },
        SPECIE_INVALID,
        "the retired bare-WOTS length must be refused at parse, not verified as a leaf signature"
    );
}

#[test]
fn skip_to_fences_the_cursor_forward_and_refuses_to_go_back() {
    use specie_prover::wallet_abi::specie_xmss_skip_to;

    let (h, root) = keygen(61, 62);
    sign(&h, &msg(1));
    assert_eq!(cursor(&h).0, 1);

    assert_eq!(unsafe { specie_xmss_skip_to(h.0, 40) }, SPECIE_OK);
    assert_eq!(cursor(&h).0, 40, "the cursor lands exactly on the fenced leaf");

    let m = msg(2);
    let sig = sign(&h, &m);
    let li_off = 6404 + 16 * 48;
    assert_eq!(
        u32::from_le_bytes(sig[li_off..li_off + 4].try_into().unwrap()),
        40,
        "the signature after a fence consumes the fenced leaf"
    );
    assert_eq!(
        unsafe { specie_xmss_verify(root.as_ptr(), m.as_ptr(), sig.as_ptr(), sig.len()) },
        SPECIE_OK,
        "a skipped-to leaf still produces a valid auth path — BDS state stayed consistent"
    );

    assert_eq!(unsafe { specie_xmss_skip_to(h.0, 10) }, SPECIE_INVALID, "backward refused");
    assert_eq!(unsafe { specie_xmss_skip_to(h.0, 41) }, SPECIE_INVALID, "same-as-cursor refused");
    assert_eq!(unsafe { specie_xmss_skip_to(h.0, 1u64 << 16) }, SPECIE_INVALID, "beyond capacity refused");
    assert_eq!(cursor(&h).0, 41, "a refused skip leaves the cursor untouched");
}

#[test]
fn skip_to_matches_signing_all_the_way_there() {
    use specie_prover::wallet_abi::specie_xmss_skip_to;

    let (a, _) = keygen(71, 72);
    let (b, _) = keygen(71, 72);
    for i in 0..20u8 {
        sign(&a, &msg(i));
    }
    assert_eq!(unsafe { specie_xmss_skip_to(b.0, 20) }, SPECIE_OK);
    assert_eq!(cursor(&a).0, cursor(&b).0);

    for i in 20..26u8 {
        let m = msg(i);
        assert_eq!(sign(&a, &m), sign(&b, &m), "skipped signer diverged at leaf {i}");
    }
}

#[test]
fn state_load_refuses_a_non_consensus_height() {
    use specie_prover::poseidon2::F;
    use specie_prover::poseidon2_w24::{Consts24, Word12};
    use specie_prover::xmss_w24::{Bds, KpSeed};

    let c = Consts24::frozen();
    let sk: Word12 = core::array::from_fn(|i| F::new((i as u32) * 7 + 3));
    let kp: KpSeed = core::array::from_fn(|i| F::new((i as u32) * 11 + 5));
    let blob = Bds::new(&c, 6, 2, sk, kp).save();
    assert!(Bds::load(&c, &blob).is_some(), "control: Bds::load accepts the valid h=6 state");

    let mut h: *mut c_void = ptr::null_mut();
    assert_eq!(
        unsafe { specie_xmss_state_load(blob.as_ptr(), blob.len(), &mut h) },
        SPECIE_INVALID,
        "a valid state at a non-consensus height (h=6) MUST be refused by the ABI"
    );
    assert!(h.is_null(), "no handle is produced for a rejected state");
}
