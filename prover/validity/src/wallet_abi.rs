//! C ABI (specie_*) for wallets and nodes: hash and commitment helpers plus the signature surface.
//! The active scheme is XMSS over one-time WOTS leaves; a coin's owner is the tree root.
//! specie_xmss_* covers keygen (slow: it builds all 2^H leaves), signing with a monotonic leaf cursor,
//! cursor persistence, and verify. specie_sig_verify is the scheme-agnostic entry for nodes; it
//! dispatches to the XMSS root verify, not to a leaf check.
//! Words are encoded as 12 little-endian 32-bit limbs, 48 bytes (the width-24 consensus wire encoding).
//! Every extern function is panic-guarded and returns SPECIE_OK, SPECIE_INVALID or SPECIE_ERR.

use std::sync::OnceLock;

use crate::hash::{commitment_of_12, A_MAX};
use crate::poseidon2_w24::{hash_two_n12, Consts24};
use crate::tx_wire::{word_from_bytes_12, word_to_bytes_12};

/// Success, or a valid signature.
pub const SPECIE_OK: i32 = 1;
/// The input was well-formed but rejected (bad signature, exhausted address, bad state).
pub const SPECIE_INVALID: i32 = 0;
/// Null argument, internal panic, or other caller error.
pub const SPECIE_ERR: i32 = -1;

/// Converts a panic in an extern body into SPECIE_ERR instead of unwinding across the FFI.
#[inline]
fn ffi_guard(f: impl FnOnce() -> i32) -> i32 {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_or(SPECIE_ERR)
}

fn consts() -> &'static Consts24 {
    static C: OnceLock<Consts24> = OnceLock::new();
    C.get_or_init(Consts24::frozen)
}

unsafe fn rd48(p: *const u8) -> [u8; 48] {
    let mut b = [0u8; 48];
    unsafe { core::ptr::copy_nonoverlapping(p, b.as_mut_ptr(), 48) };
    b
}


pub fn h2_bytes(x: &[u8; 48], y: &[u8; 48]) -> [u8; 48] {
    word_to_bytes_12(&hash_two_n12(consts(), &word_from_bytes_12(x), &word_from_bytes_12(y)))
}
pub fn commit_bytes(amount: u64, owner: &[u8; 48], salt: &[u8; 48]) -> [u8; 48] {
    word_to_bytes_12(&commitment_of_12(consts(), amount, &word_from_bytes_12(owner), &word_from_bytes_12(salt)))
}
// spec: def:mintcommit, def:registry
/// Bridge mint commitment from the registry chain id, selector, destination and nonce.
pub fn mint_commitment_bytes(chain_id: &[u8; 48], mint_selector: u32, dest: &[u8; 48], nonce: &[u8; 48]) -> [u8; 48] {
    word_to_bytes_12(&crate::hash::mint_commitment_12(
        consts(),
        mint_selector,
        &word_from_bytes_12(chain_id),
        &word_from_bytes_12(dest),
        &word_from_bytes_12(nonce),
    ))
}


use crate::xmss_w24::{Bds, H as XMSS_H};

const BDS_K: usize = 2;

/// Generates an XMSS address; slow, since it builds every leaf key.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_xmss_keygen(
    sk_seed: *const u8, kp_tree: *const u8, out_root: *mut u8, out_handle: *mut *mut core::ffi::c_void,
) -> i32 {
    ffi_guard(move || {
    if sk_seed.is_null() || kp_tree.is_null() || out_root.is_null() || out_handle.is_null() { return SPECIE_ERR; }
    let sk = word_from_bytes_12(&unsafe { rd48(sk_seed) });
    let kt = match unsafe { read_kp_tree(kp_tree) } { Some(k) => k, None => return SPECIE_ERR };
    let bds = Bds::new(consts(), XMSS_H, BDS_K, sk, kt);
    let root = word_to_bytes_12(&bds.root);
    unsafe {
        core::ptr::copy_nonoverlapping(root.as_ptr(), out_root, 48);
        *out_handle = Box::into_raw(Box::new(bds)) as *mut core::ffi::c_void;
    }
    SPECIE_OK
    })
}

/// Signs a 48-byte digest with the current leaf and advances the cursor.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_xmss_sign(
    handle: *mut core::ffi::c_void, msg: *const u8, out_sig: *mut u8, out_sig_len: usize,
) -> i32 {
    ffi_guard(move || {
    if handle.is_null() || msg.is_null() || out_sig.is_null() { return SPECIE_ERR; }
    if out_sig_len < crate::xmss_sig::XMSS_SIG_BYTES { return SPECIE_ERR; }
    let bds = unsafe { &mut *(handle as *mut Bds) };
    if bds.h != XMSS_H { return SPECIE_INVALID; }
    if bds.leaf_idx >= (1u64 << bds.h) { return SPECIE_INVALID; }
    let m = word_from_bytes_12(&unsafe { rd48(msg) });
    let digits = crate::digest_w24::message_digits(consts(), &m);
    let leaf_index = bds.leaf_idx as u32;
    let kp_tree = bds.kp_tree();
    let auth = bds.current_auth().to_vec();
    let inner = bds.sign(&digits);
    let wire = crate::xmss_sig::serialize(&crate::xmss_sig::XmssSignature {
        wots: crate::wots_w24::Signature {
            sigma: inner.sigma,
            kp: crate::xmss_w24::wots_kp_for_leaf(consts(), &kp_tree, leaf_index),
        },
        auth,
        leaf_index,
        kp_tree,
    });
    unsafe { core::ptr::copy_nonoverlapping(wire.as_ptr(), out_sig, wire.len()) };
    SPECIE_OK
    })
}

/// Reports the current leaf cursor and the signatures remaining.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_xmss_cursor(
    handle: *const core::ffi::c_void, out_leaf: *mut u64, out_remaining: *mut u64,
) -> i32 {
    ffi_guard(move || {
    if handle.is_null() { return SPECIE_ERR; }
    let bds = unsafe { &*(handle as *const Bds) };
    let cap = 1u64 << bds.h;
    unsafe {
        if !out_leaf.is_null() { *out_leaf = bds.leaf_idx; }
        if !out_remaining.is_null() { *out_remaining = cap.saturating_sub(bds.leaf_idx); }
    }
    SPECIE_OK
    })
}

/// Moves the cursor forward to a leaf, burning the ones between; never backward.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_xmss_skip_to(handle: *mut core::ffi::c_void, leaf: u64) -> i32 {
    ffi_guard(move || {
    if handle.is_null() { return SPECIE_ERR; }
    let bds = unsafe { &mut *(handle as *mut Bds) };
    if leaf <= bds.leaf_idx || leaf >= (1u64 << bds.h) { return SPECIE_INVALID; }
    while bds.leaf_idx < leaf {
        bds.advance();
    }
    SPECIE_OK
    })
}

/// Serializes the signer state, secret seed included, for durable storage.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_xmss_state_save(
    handle: *const core::ffi::c_void, out: *mut u8, out_len: *mut usize,
) -> i32 {
    ffi_guard(move || {
    if handle.is_null() || out_len.is_null() { return SPECIE_ERR; }
    let bds = unsafe { &*(handle as *const Bds) };
    let bytes = bds.save();
    let cap = unsafe { *out_len };
    unsafe { *out_len = bytes.len() };
    if out.is_null() { return SPECIE_OK; }
    if cap < bytes.len() { return SPECIE_ERR; }
    unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), out, bytes.len()) };
    SPECIE_OK
    })
}

/// Restores a signer from saved state; any malformed input returns SPECIE_INVALID.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_xmss_state_load(
    state: *const u8, state_len: usize, out_handle: *mut *mut core::ffi::c_void,
) -> i32 {
    ffi_guard(move || {
    if state.is_null() || out_handle.is_null() { return SPECIE_ERR; }
    let b = unsafe { core::slice::from_raw_parts(state, state_len) };
    match Bds::load(consts(), b) {
        Some(bds) if bds.h == XMSS_H => {
            unsafe { *out_handle = Box::into_raw(Box::new(bds)) as *mut core::ffi::c_void };
            SPECIE_OK
        }
        _ => SPECIE_INVALID,
    }
    })
}

/// Releases a signer handle; a null handle is ignored.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_xmss_free(handle: *mut core::ffi::c_void) {
    if handle.is_null() { return; }
    drop(unsafe { Box::from_raw(handle as *mut Bds) });
}

/// Consensus verify: does the wire signature authorize msg under the tree root?
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_xmss_verify(
    root: *const u8, msg: *const u8, sig: *const u8, sig_len: usize,
) -> i32 {
    ffi_guard(move || {
    if root.is_null() || msg.is_null() || sig.is_null() { return SPECIE_ERR; }
    let buf = unsafe { core::slice::from_raw_parts(sig, sig_len) };
    let parsed = match crate::xmss_sig::deserialize(buf) { Some(p) => p, None => return SPECIE_INVALID };
    let (r, m) = unsafe { (rd48(root), rd48(msg)) };
    let (Some(rw), Some(mw)) = (
        crate::tx_wire::word_from_bytes_checked_12(&r),
        crate::tx_wire::word_from_bytes_checked_12(&m),
    ) else {
        return SPECIE_INVALID;
    };
    let ok = crate::xmss_sig::verify(consts(), &rw, &mw, &parsed);
    if ok { SPECIE_OK } else { SPECIE_INVALID }
    })
}

/// Returns the wire signature length in bytes.
#[unsafe(no_mangle)]
pub extern "C" fn specie_xmss_sig_bytes() -> usize { crate::xmss_sig::XMSS_SIG_BYTES }

/// Returns the tree height H; an address signs 2^H times.
#[unsafe(no_mangle)]
pub extern "C" fn specie_xmss_height() -> u32 { XMSS_H as u32 }

unsafe fn read_kp_tree(p: *const u8) -> Option<crate::xmss_w24::KpSeed> {
    use crate::poseidon2::F;
    use p3_field::AbstractField;
    let mut kt = [F::zero(); crate::xmss_w24::KP];
    for (i, e) in kt.iter_mut().enumerate() {
        let mut b = [0u8; 4];
        unsafe { core::ptr::copy_nonoverlapping(p.add(i * 4), b.as_mut_ptr(), 4) };
        let v = u32::from_le_bytes(b);
        if v >= crate::tx_wire::P { return None; }
        *e = F::new(v);
    }
    Some(kt)
}


// spec: def:hash
/// Two-to-one hash of two canonical 48-byte words; returns SPECIE_ERR on null or non-canonical limbs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_hash_h2(x: *const u8, y: *const u8, out: *mut u8) -> i32 {
    ffi_guard(move || {
    if x.is_null() || y.is_null() || out.is_null() { return SPECIE_ERR; }
    let (xb, yb) = unsafe { (rd48(x), rd48(y)) };
    let (Some(xw), Some(yw)) = (
        crate::tx_wire::word_from_bytes_checked_12(&xb),
        crate::tx_wire::word_from_bytes_checked_12(&yb),
    ) else { return SPECIE_ERR };
    let r = word_to_bytes_12(&hash_two_n12(consts(), &xw, &yw));
    unsafe { core::ptr::copy_nonoverlapping(r.as_ptr(), out, 48) };
    SPECIE_OK
    })
}

/// Coin commitment from amount, owner and salt; returns SPECIE_ERR on null or non-canonical limbs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_commit(amount: u64, owner: *const u8, salt: *const u8, out: *mut u8) -> i32 {
    ffi_guard(move || {
    if owner.is_null() || salt.is_null() || out.is_null() { return SPECIE_ERR; }
    if amount > A_MAX { return SPECIE_INVALID; }
    let (ob, sb) = unsafe { (rd48(owner), rd48(salt)) };
    let (Some(ow), Some(sw)) = (
        crate::tx_wire::word_from_bytes_checked_12(&ob),
        crate::tx_wire::word_from_bytes_checked_12(&sb),
    ) else { return SPECIE_ERR };
    let r = word_to_bytes_12(&commitment_of_12(consts(), amount, &ow, &sw));
    unsafe { core::ptr::copy_nonoverlapping(r.as_ptr(), out, 48) };
    SPECIE_OK
    })
}

// spec: def:mintcommit
/// Bridge-lock mint commitment; returns SPECIE_ERR on null, mint_selector >= p, or non-canonical limbs.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_mint_commitment(chain_id: *const u8, mint_selector: u32, dest: *const u8, nonce: *const u8, out: *mut u8) -> i32 {
    ffi_guard(move || {
    if chain_id.is_null() || dest.is_null() || nonce.is_null() || out.is_null() { return SPECIE_ERR; }
    if mint_selector >= crate::tx_wire::P { return SPECIE_ERR; }
    let (cb, db, nb) = unsafe { (rd48(chain_id), rd48(dest), rd48(nonce)) };
    let (Some(cw), Some(dw), Some(nw)) = (
        crate::tx_wire::word_from_bytes_checked_12(&cb),
        crate::tx_wire::word_from_bytes_checked_12(&db),
        crate::tx_wire::word_from_bytes_checked_12(&nb),
    ) else { return SPECIE_ERR };
    let r = word_to_bytes_12(&crate::hash::mint_commitment_12(consts(), mint_selector, &cw, &dw, &nw));
    unsafe { core::ptr::copy_nonoverlapping(r.as_ptr(), out, 48) };
    SPECIE_OK
    })
}


/// Returns the signature ABI version.
#[unsafe(no_mangle)]
pub extern "C" fn specie_sig_abi_version() -> i32 { 1 }


/// Verifies a wire signature under the active scheme with the owner as XMSS root.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_sig_verify(owner: *const u8, msg: *const u8, sig: *const u8, sig_len: usize) -> i32 {
    ffi_guard(move || {
    if owner.is_null() || msg.is_null() || sig.is_null() { return SPECIE_ERR; }
    let buf = unsafe { core::slice::from_raw_parts(sig, sig_len) };
    let (o, m) = unsafe { (rd48(owner), rd48(msg)) };
    let Some(parsed) = crate::xmss_sig::deserialize(buf) else { return SPECIE_INVALID };
    let (Some(ow), Some(mw)) = (
        crate::tx_wire::word_from_bytes_checked_12(&o),
        crate::tx_wire::word_from_bytes_checked_12(&m),
    ) else {
        return SPECIE_INVALID;
    };
    let ok = crate::xmss_sig::verify(consts(), &ow, &mw, &parsed);
    if ok { SPECIE_OK } else { SPECIE_INVALID }
    })
}

#[cfg(test)]
mod ffi_guard_tests {
    use super::{ffi_guard, SPECIE_ERR, SPECIE_OK};

    #[test]
    fn ffi_guard_converts_panic_to_err_not_abort() {
        assert_eq!(ffi_guard(|| SPECIE_OK), SPECIE_OK, "a clean return passes through unchanged");
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(|_| {}));
        let got = ffi_guard(|| panic!("intentional: a primitive guard fired"));
        std::panic::set_hook(prev);
        assert_eq!(got, SPECIE_ERR, "a panic is contained and mapped to SPECIE_ERR");
    }

    #[test]
    fn hash_commit_and_mint_reject_noncanonical_limbs_and_selector() {
        use super::{specie_commit, specie_hash_h2, specie_mint_commitment};
        let canon = [0u8; 48];
        let mut noncanon_p = [0u8; 48];
        noncanon_p[..4].copy_from_slice(&crate::tx_wire::P.to_le_bytes());
        let mut noncanon_max = [0u8; 48];
        noncanon_max[..4].copy_from_slice(&u32::MAX.to_le_bytes());
        let mut out = [0u8; 48];

        unsafe {
            assert_eq!(specie_hash_h2(canon.as_ptr(), canon.as_ptr(), out.as_mut_ptr()), SPECIE_OK);
            assert_eq!(specie_hash_h2(noncanon_p.as_ptr(), canon.as_ptr(), out.as_mut_ptr()), SPECIE_ERR);
            assert_eq!(specie_hash_h2(canon.as_ptr(), noncanon_max.as_ptr(), out.as_mut_ptr()), SPECIE_ERR);

            assert_eq!(specie_commit(100, canon.as_ptr(), canon.as_ptr(), out.as_mut_ptr()), SPECIE_OK);
            assert_eq!(specie_commit(100, noncanon_p.as_ptr(), canon.as_ptr(), out.as_mut_ptr()), SPECIE_ERR);
            assert_eq!(specie_commit(100, canon.as_ptr(), noncanon_max.as_ptr(), out.as_mut_ptr()), SPECIE_ERR);

            assert_eq!(specie_mint_commitment(canon.as_ptr(), 0, canon.as_ptr(), canon.as_ptr(), out.as_mut_ptr()), SPECIE_OK);
            assert_eq!(specie_mint_commitment(canon.as_ptr(), crate::tx_wire::P, canon.as_ptr(), canon.as_ptr(), out.as_mut_ptr()), SPECIE_ERR);
            assert_eq!(specie_mint_commitment(noncanon_p.as_ptr(), 0, canon.as_ptr(), canon.as_ptr(), out.as_mut_ptr()), SPECIE_ERR);
            assert_eq!(specie_mint_commitment(canon.as_ptr(), 0, noncanon_max.as_ptr(), canon.as_ptr(), out.as_mut_ptr()), SPECIE_ERR);
            assert_eq!(specie_mint_commitment(canon.as_ptr(), 0, canon.as_ptr(), noncanon_p.as_ptr(), out.as_mut_ptr()), SPECIE_ERR);
        }
    }
}
