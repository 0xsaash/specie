//! Tests for the XMSS wire signature: round trip, two-layer verification, and parse-gate negatives.
//! The owner of a coin is the XMSS root and the circuit enforces it, so the auth path reaching the
//! root must also be on the wire for an independent verifier to check the rule.
//! These tests make the wire blob a consensus object: lossless round trip, WOTS blob as unchanged
//! prefix, rejection under a wrong root, wrong message or tampered kp_seed, and strict parsing.
//! Run with `--release`.

use p3_field::AbstractField;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::xmss_sig::{self, XMSS_SIG_BYTES, WOTS_PREFIX_BYTES};
use specie_prover::xmss_w24::{self, H};

struct Fixture {
    c: Consts24,
    sk_seed: Word12,
    kp_tree: xmss_w24::KpSeed,
    x: xmss_w24::Xmss,
}

fn fixture(seed: u64) -> Fixture {
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(seed);
    let sk_seed: Word12 = core::array::from_fn(|i| F::new(i as u32 + 1));
    let kp_tree: xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>() | 1));
    let x = xmss_w24::keygen_parallel(&c, H, sk_seed, kp_tree);
    Fixture { c, sk_seed, kp_tree, x }
}

fn msg_of(v: u32) -> Word12 {
    core::array::from_fn(|i| F::new(v.wrapping_mul(31).wrapping_add(i as u32 + 7)))
}

#[test]
fn wire_roundtrips_and_verifies_against_the_root() {
    let f = fixture(0x51);
    for &leaf in &[0u32, 1, (1u32 << H) / 3, (1u32 << H) - 1] {
        let msg = msg_of(leaf);
        let auth = f.x.auth_path(&f.c, leaf as usize);
        let sig = xmss_sig::sign(&f.c, &f.sk_seed, &f.kp_tree, leaf, &msg, &auth);

        let bytes = xmss_sig::serialize(&sig);
        assert_eq!(bytes.len(), XMSS_SIG_BYTES, "wire blob must be exactly {XMSS_SIG_BYTES} B");

        let back = xmss_sig::deserialize(&bytes).expect("canonical blob must parse");
        assert_eq!(back, sig, "round-trip must be lossless");

        assert!(
            xmss_sig::verify(&f.c, &f.x.root, &msg, &back),
            "leaf {leaf}: a real signature must verify against the ADDRESS ROOT"
        );
    }
}

/// The first bytes of the wire blob parse as a bare WOTS signature that verifies to the leaf.
#[test]
fn wots_blob_is_an_unchanged_prefix() {
    let f = fixture(0x52);
    let leaf = 4242u32;
    let msg = msg_of(leaf);
    let auth = f.x.auth_path(&f.c, leaf as usize);
    let sig = xmss_sig::sign(&f.c, &f.sk_seed, &f.kp_tree, leaf, &msg, &auth);
    let bytes = xmss_sig::serialize(&sig);

    let wots = specie_prover::sig::wots_deserialize(&bytes[..WOTS_PREFIX_BYTES])
        .expect("the WOTS prefix must still parse with the bare-WOTS codec");
    assert_eq!(wots, sig.wots, "the prefix must be exactly the WOTS signature");

    let digits = specie_prover::digest_w24::message_digits(&f.c, &msg);
    let leaf_pk = xmss_sig::leaf_of(&f.c, &msg, &sig);
    assert!(
        specie_prover::wots_w24::verify(&f.c, &leaf_pk, &wots, &digits),
        "the WOTS prefix must verify against the tree LEAF"
    );
    assert_eq!(leaf_pk, f.x.leaves[leaf as usize], "and that leaf must be the tree's leaf");
    assert_ne!(leaf_pk, f.x.root, "leaf and root must differ, or these tests prove nothing");
}

/// A signature valid at its own leaf must not authorize a coin owned by another address's root.
#[test]
fn valid_wots_under_the_wrong_root_is_rejected() {
    let a = fixture(0x53);
    let b = fixture(0x54);
    assert_ne!(a.x.root, b.x.root, "the two fixtures must be different addresses");

    let leaf = 77u32;
    let msg = msg_of(leaf);
    let auth = a.x.auth_path(&a.c, leaf as usize);
    let sig = xmss_sig::sign(&a.c, &a.sk_seed, &a.kp_tree, leaf, &msg, &auth);

    assert!(xmss_sig::verify(&a.c, &a.x.root, &msg, &sig), "control: valid under its OWN root");
    assert!(
        !xmss_sig::verify(&a.c, &b.x.root, &msg, &sig),
        "a signature valid at its own leaf MUST NOT spend a coin owned by another address's root"
    );
}

/// The wire kp_seed is bound: a tampered one yields a different leaf and rejection.
#[test]
fn tampered_wire_kp_seed_is_rejected() {
    let f = fixture(0x6b);
    let leaf = 9u32;
    let msg = msg_of(leaf);
    let auth = f.x.auth_path(&f.c, leaf as usize);
    let sig = xmss_sig::sign(&f.c, &f.sk_seed, &f.kp_tree, leaf, &msg, &auth);
    assert!(xmss_sig::verify(&f.c, &f.x.root, &msg, &sig), "control: the honest signature verifies");

    let derived = specie_prover::xmss_w24::wots_kp_for_leaf(&f.c, &f.kp_tree, leaf);
    assert_eq!(sig.wots.kp, derived, "an honest wire kp equals wots_kp_for_leaf(kp_tree, leaf)");

    let mut tampered = sig.clone();
    tampered.wots.kp[0] += p3_field::AbstractField::one();
    assert_ne!(tampered.wots.kp, derived);
    assert!(
        !xmss_sig::verify(&f.c, &f.x.root, &msg, &tampered),
        "a tampered per-leaf kp_seed MUST be rejected — the wire kp is bound, not re-derived"
    );
}

#[test]
fn wrong_message_is_rejected() {
    let f = fixture(0x55);
    let leaf = 9u32;
    let auth = f.x.auth_path(&f.c, leaf as usize);
    let sig = xmss_sig::sign(&f.c, &f.sk_seed, &f.kp_tree, leaf, &msg_of(leaf), &auth);
    assert!(xmss_sig::verify(&f.c, &f.x.root, &msg_of(leaf), &sig), "control");
    assert!(
        !xmss_sig::verify(&f.c, &f.x.root, &msg_of(leaf + 1), &sig),
        "a signature must not authorize a DIFFERENT message"
    );
}

/// Parsing rejects every deviation from the canonical blob instead of just failing verification.
#[test]
fn parse_gate_rejects_malformed_blobs() {
    let f = fixture(0x56);
    let leaf = 1234u32;
    let msg = msg_of(leaf);
    let auth = f.x.auth_path(&f.c, leaf as usize);
    let good = xmss_sig::serialize(&xmss_sig::sign(&f.c, &f.sk_seed, &f.kp_tree, leaf, &msg, &auth));
    assert!(xmss_sig::deserialize(&good).is_some(), "control: the canonical blob parses");

    assert!(xmss_sig::deserialize(&good[..good.len() - 1]).is_none(), "truncated must be rejected");
    let mut long = good.clone();
    long.push(0);
    assert!(xmss_sig::deserialize(&long).is_none(), "over-long must be rejected");
    assert!(xmss_sig::deserialize(&[]).is_none(), "empty must be rejected");
    assert!(
        xmss_sig::deserialize(&good[..WOTS_PREFIX_BYTES]).is_none(),
        "a pre-seam-2 6404-byte blob must NOT parse as an XMSS wire signature"
    );

    let kp_off = WOTS_PREFIX_BYTES - specie_prover::wots_w24::KP * 4;
    for &off in &[0usize, kp_off, WOTS_PREFIX_BYTES] {
        let mut bad = good.clone();
        bad[off..off + 4].copy_from_slice(&specie_prover::tx_wire::P.to_le_bytes());
        assert!(
            xmss_sig::deserialize(&bad).is_none(),
            "a non-canonical limb (= p, reduces to 0) at offset {off} must be rejected (two encodings)"
        );
    }

    let li_off = WOTS_PREFIX_BYTES + H * 48;
    let mut bad_idx = good.clone();
    bad_idx[li_off..li_off + 4].copy_from_slice(&(1u32 << H).to_le_bytes());
    assert!(xmss_sig::deserialize(&bad_idx).is_none(), "leaf_index == 2^H must be rejected");
    let mut max_idx = good.clone();
    max_idx[li_off..li_off + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(xmss_sig::deserialize(&max_idx).is_none(), "leaf_index == u32::MAX must be rejected");
}

#[test]
fn suffix_is_load_bearing() {
    let f = fixture(0x57);
    let leaf = 555u32;
    let msg = msg_of(leaf);
    let auth = f.x.auth_path(&f.c, leaf as usize);
    let sig = xmss_sig::sign(&f.c, &f.sk_seed, &f.kp_tree, leaf, &msg, &auth);
    assert!(xmss_sig::verify(&f.c, &f.x.root, &msg, &sig), "control");

    let mut s = sig.clone();
    s.auth[0][0] += F::one();
    assert!(!xmss_sig::verify(&f.c, &f.x.root, &msg, &s), "tampered auth sibling must fail");

    let mut s = sig.clone();
    s.leaf_index ^= 1;
    assert!(!xmss_sig::verify(&f.c, &f.x.root, &msg, &s), "wrong leaf_index must fail");

    let mut s = sig.clone();
    s.kp_tree[0] += F::one();
    assert!(!xmss_sig::verify(&f.c, &f.x.root, &msg, &s), "wrong kp_tree must fail");
}

#[test]
fn wire_sig_len_matches_the_codec() {
    assert_eq!(
        specie_prover::state_machine::WIRE_SIG_LEN as usize,
        XMSS_SIG_BYTES,
        "state_machine::WIRE_SIG_LEN must equal the real serialized length — it feeds vsize() and the fee model"
    );
}
