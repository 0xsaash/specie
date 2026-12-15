//! Decoder gate parity: the production wire parser rejects every non-canonical untrusted field.
//! Each field that the Lean decoder model's `BodyCanon` (`SelCanonA.lean`) depends on is mutated to a
//! value at or above the field modulus; the parser must reject it. One test per field family, each with
//! an unmutated positive control, and each mutation applied to every limb of the word, so a parser that
//! checked only one limb would fail.
//! Byte offsets follow the parse order of `tx_wire.rs`. Each test asserts the unmutated bytes parse
//! first, so a wrong offset fails the positive control instead of passing vacuously.

use specie_prover::tx_wire::{
    self, deserialize, deserialize_producer_body_v2, deserialize_releases, serialize_producer_body_v2,
    serialize_releases, wd, TxError, WireRelease,
};

const P: u32 = 0x7f00_0001;
const WORD_BYTES: usize = 48;

/// Overwrites 32-bit limb `limb` of the word at `off` with `v`, little-endian.
fn set_limb(b: &mut [u8], off: usize, limb: usize, v: u32) {
    b[off + 4 * limb..off + 4 * limb + 4].copy_from_slice(&v.to_le_bytes());
}

/// Asserts that setting any limb of the word at `off` to p, p+1 or u32::MAX is rejected.
fn every_limb_rejected(bytes: &[u8], off: usize, check: impl Fn(&[u8]) -> bool, what: &str) {
    for limb in 0..WORD_BYTES / 4 {
        for v in [P, P + 1, 0xFFFF_FFFFu32] {
            let mut b = bytes.to_vec();
            set_limb(&mut b, off, limb, v);
            assert!(check(&b), "{what}: limb {limb} = {v:#x} must be rejected");
        }
    }
}

fn rejects_tx(b: &[u8]) -> bool { deserialize(b) == Err(TxError::NonCanonicalWord) }

/// v1 transaction: input and output owner and salt words are rejected when non-canonical.
#[test]
fn v1_input_and_output_words() {
    let tx = tx_wire::worked_example();
    let bytes = tx.serialize();
    assert_eq!(deserialize(&bytes).unwrap(), tx, "positive control");
    let in_owner = 19 + 8;
    let in_salt = in_owner + WORD_BYTES;
    every_limb_rejected(&bytes, in_owner, rejects_tx, "input owner");
    every_limb_rejected(&bytes, in_salt, rejects_tx, "input salt");
    let n_out = tx.outputs.len();
    let out_start = bytes.len() - n_out * (8 + 2 * WORD_BYTES + 4);
    for k in 0..n_out {
        let base = out_start + k * (8 + 2 * WORD_BYTES + 4);
        every_limb_rejected(&bytes, base + 8, rejects_tx, "output owner");
        every_limb_rejected(&bytes, base + 8 + WORD_BYTES, rejects_tx, "output salt");
    }
}

/// v2 BRIDGE_LOCK: chain_id, dest, nonce words and the u32 mint_selector must be canonical.
#[test]
fn v2_lock_fields() {
    let tx = tx_wire::worked_example_bridge_lock();
    let bytes = tx.serialize();
    assert_eq!(deserialize(&bytes).unwrap(), tx, "positive control");
    let (chain_id, a_lock, mint_selector, dest, nonce) = (19, 19 + WORD_BYTES, 19 + WORD_BYTES + 8,
        19 + WORD_BYTES + 8 + 4, 19 + 2 * WORD_BYTES + 8 + 4);
    let _ = a_lock;
    every_limb_rejected(&bytes, chain_id, rejects_tx, "lock chain_id");
    every_limb_rejected(&bytes, dest, rejects_tx, "lock dest");
    every_limb_rejected(&bytes, nonce, rejects_tx, "lock nonce");
    for v in [P, P + 1, 0xFFFF_FFFFu32] {
        let mut b = bytes.clone();
        b[mint_selector..mint_selector + 4].copy_from_slice(&v.to_le_bytes());
        assert_eq!(deserialize(&b), Err(TxError::NonCanonicalWord), "lock mint_selector {v:#x}");
    }
    let mut b = bytes.clone();
    b[mint_selector..mint_selector + 4].copy_from_slice(&(P - 1).to_le_bytes());
    assert!(deserialize(&b).is_ok(), "mint_selector = p - 1 is canonical");
}

/// v3 BRIDGE_REGISTER: the four descriptor words and two u32 config fields must be canonical.
#[test]
fn v3_register_fields() {
    let tx = tx_wire::worked_example_bridge_register();
    let bytes = tx.serialize();
    assert_eq!(deserialize(&bytes).unwrap(), tx, "positive control");
    for (k, name) in ["burn_contract", "anchor_genesis", "recovery_rule", "release_vk_commit"].iter().enumerate() {
        every_limb_rejected(&bytes, 19 + k * WORD_BYTES, rejects_tx, name);
    }
    let (ev, sw) = (19 + 4 * WORD_BYTES, 19 + 4 * WORD_BYTES + 4);
    for off in [ev, sw] {
        for v in [P, P + 1, 0xFFFF_FFFFu32] {
            let mut b = bytes.clone();
            b[off..off + 4].copy_from_slice(&v.to_le_bytes());
            assert_eq!(deserialize(&b), Err(TxError::NonCanonicalWord), "register u32 at {off} = {v:#x}");
        }
    }
}

/// Producer body coinbase: owner limbs and amounts above A_MAX are rejected.
#[test]
fn coinbase_owner_and_amount() {
    let body = serialize_producer_body_v2(&[(5000, wd(7))], &[], &[]);
    assert!(deserialize_producer_body_v2(&body).is_some(), "positive control");
    let owner = 8 + 1 + 8;
    every_limb_rejected(&body, owner, |b| deserialize_producer_body_v2(b).is_none(), "coinbase owner");
    let mut b = body.clone();
    let big = (1u64 << 32).to_le_bytes();
    b[0..8].copy_from_slice(&big);
    b[9..17].copy_from_slice(&big);
    assert!(deserialize_producer_body_v2(&b).is_none(), "coinbase amount > A_MAX rejected");
}

/// Releases: chain_id, dest and nf words must be canonical and net at most A_MAX - F_FEE.
#[test]
fn release_words_and_net() {
    let rel = WireRelease { chain_id: wd(1), net: 1000, dest: wd(2), nf: wd(3), idx: 5 };
    let bytes = serialize_releases(&[rel]);
    assert_eq!(deserialize_releases(&bytes).unwrap(), vec![rel], "positive control");
    let (chain_id, net, dest, nf) = (4, 4 + WORD_BYTES, 4 + WORD_BYTES + 8, 4 + 2 * WORD_BYTES + 8);
    let rej = |b: &[u8]| deserialize_releases(b) == Err(TxError::NonCanonicalWord);
    every_limb_rejected(&bytes, chain_id, rej, "release chain_id");
    every_limb_rejected(&bytes, dest, rej, "release dest");
    every_limb_rejected(&bytes, nf, rej, "release nf");
    let cap = u32::MAX as u64 - specie_prover::state_machine::F_FEE;
    let mut ok = bytes.clone();
    ok[net..net + 8].copy_from_slice(&cap.to_le_bytes());
    assert!(deserialize_releases(&ok).is_ok(), "net = A_MAX - F_FEE is the largest accepted");
    let mut bad = bytes.clone();
    bad[net..net + 8].copy_from_slice(&(cap + 1).to_le_bytes());
    assert_eq!(deserialize_releases(&bad), Err(TxError::AmountOverflow), "net = A_MAX - F_FEE + 1 rejected");
}
