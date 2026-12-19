// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
//! Test-only C-ABI shim exposing unmodified `specie-prover` and `specie-relayer` consensus
//! functions for in-process C++ <-> Rust differential testing and fuzzing.

use core::slice;
use p3_field::PrimeField32;
use specie_prover::bridge_release::{apply_releases_12, Release12, ReleaseError};
use specie_prover::difficulty::asert_target;
use specie_prover::header::{nbits_from_target, target_from_nbits, Header, HEADER_LEN};
use specie_prover::history_w24::{leaf as hist_leaf, Frontier};
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::nullifier_w24::Nullifier;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::registry_w24::Registry;
use specie_prover::ring_w24::CoinbaseRing;
use specie_prover::signing_domain::Network;
use specie_prover::state_machine::{
    base_fee_next, block_capacity_class, block_load, check_release_amount, emission,
    release_fee, release_fee_bps, sec_fee, sec_fee_bps, vsize, ReleaseAmountError,
};
use specie_prover::tx_wire::{
    deserialize as deserialize_tx, dig as tx_dig, word_from_bytes_checked_12, word_to_bytes_12,
    WORD_BYTES,
};
use specie_relayer::wire::{compute_batch_id, encode_unplaced, UnplacedReleaseItem};

fn word_to_out(w: &Word12, out: *mut u8) {
    let bytes = word_to_bytes_12(w);
    unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), out, WORD_BYTES) };
}

fn word_from_raw(p: *const u8) -> Option<Word12> {
    let mut b = [0u8; WORD_BYTES];
    unsafe { core::ptr::copy_nonoverlapping(p, b.as_mut_ptr(), WORD_BYTES) };
    word_from_bytes_checked_12(&b)
}

// =========================================================================
// 1. Pure consensus math
// =========================================================================

#[no_mangle]
pub extern "C" fn diff_rust_emission(height: u64) -> u64 {
    emission(height)
}

#[no_mangle]
pub extern "C" fn diff_rust_base_fee_next(b: u64, payload_len: u64, load: u64) -> u64 {
    base_fee_next(b, payload_len, load)
}

#[no_mangle]
pub extern "C" fn diff_rust_sec_fee_bps(height: u64) -> u64 {
    sec_fee_bps(height)
}

#[no_mangle]
pub extern "C" fn diff_rust_sec_fee(height: u64, sum_in: u64) -> u64 {
    sec_fee(height, sum_in)
}

#[no_mangle]
pub extern "C" fn diff_rust_release_fee_bps(height: u64) -> u64 {
    release_fee_bps(height)
}

#[no_mangle]
pub extern "C" fn diff_rust_release_fee(height: u64, gross: u64) -> u64 {
    release_fee(height, gross)
}

#[no_mangle]
pub unsafe extern "C" fn diff_rust_check_release_amount(
    height: u64,
    gross: u64,
    out_net: *mut u64,
    out_fee: *mut u64,
) -> i32 {
    match check_release_amount(height, gross) {
        Ok((fee, net)) => {
            *out_fee = fee;
            *out_net = net;
            0
        }
        Err(ReleaseAmountError::AmountRange) => 1,
        Err(ReleaseAmountError::AmountLimitExceeded) => 2,
        Err(ReleaseAmountError::BelowFloor) => 3,
    }
}

#[no_mangle]
pub extern "C" fn diff_rust_vsize(version: u8, n_in: usize, n_out: usize) -> u64 {
    vsize(version, n_in, n_out)
}

#[no_mangle]
pub extern "C" fn diff_rust_block_load(
    n_cb: u64,
    n_in: u64,
    n_out: u64,
    n_lock: u64,
    n_reg: u64,
    n_rel: u64,
) -> u64 {
    block_load(n_cb, n_in, n_out, n_lock, n_reg, n_rel)
}

#[no_mangle]
pub extern "C" fn diff_rust_block_capacity_class(load: u64) -> u64 {
    block_capacity_class(load).unwrap_or(0)
}

#[no_mangle]
pub unsafe extern "C" fn diff_rust_target_from_nbits(nbits: u32, out32: *mut u8) -> i32 {
    match target_from_nbits(nbits) {
        Some(t) => {
            core::ptr::copy_nonoverlapping(t.as_ptr(), out32, 32);
            1
        }
        None => 0,
    }
}

#[no_mangle]
pub unsafe extern "C" fn diff_rust_nbits_from_target(t32: *const u8) -> u32 {
    let mut t = [0u8; 32];
    core::ptr::copy_nonoverlapping(t32, t.as_mut_ptr(), 32);
    nbits_from_target(&t)
}

#[no_mangle]
pub unsafe extern "C" fn diff_rust_asert_target(
    anchor_h: u64,
    anchor_t: i64,
    anchor_t32: *const u8,
    height: u64,
    parent_t: i64,
    max_t32: *const u8,
    out32: *mut u8,
) {
    let mut at = [0u8; 32];
    let mut mt = [0u8; 32];
    core::ptr::copy_nonoverlapping(anchor_t32, at.as_mut_ptr(), 32);
    core::ptr::copy_nonoverlapping(max_t32, mt.as_mut_ptr(), 32);
    let out = asert_target(anchor_h, anchor_t, &at, height, parent_t, &mt);
    core::ptr::copy_nonoverlapping(out.as_ptr(), out32, 32);
}

#[no_mangle]
pub unsafe extern "C" fn diff_rust_signing_domain(
    net_id: u32,
    height: u64,
    out4: *mut u32,
) -> i32 {
    let Some(net) = Network::from_id(net_id) else {
        return 0;
    };
    let d = net.domain_limbs(height);
    core::ptr::copy_nonoverlapping(d.as_ptr(), out4, 4);
    1
}

#[no_mangle]
pub extern "C" fn diff_rust_ring_slot_of(depth: usize, height: u64) -> usize {
    CoinbaseRing::new_with_depth(Consts24::frozen(), depth).slot_of(height)
}

// =========================================================================
// 2. Wire codecs & digests (Header, Tx, RELBATCH)
// =========================================================================

/// Deserializes a 292-byte header, re-encodes it, and computes pow_words and pow_hash.
/// Returns 1 if canonical (writing pow_limbs and pow_hash32), 0 if any root is non-canonical.
#[no_mangle]
pub unsafe extern "C" fn diff_rust_header_check(
    hdr292: *const u8,
    out_reenc292: *mut u8,
    out_pow_limbs108: *mut u32,
    out_pow_hash32: *mut u8,
) -> i32 {
    let mut raw = [0u8; HEADER_LEN];
    core::ptr::copy_nonoverlapping(hdr292, raw.as_mut_ptr(), HEADER_LEN);
    let h = Header::deserialize(&raw);
    let reenc = h.serialize();
    core::ptr::copy_nonoverlapping(reenc.as_ptr(), out_reenc292, HEADER_LEN);
    let c = Consts24::frozen();
    let Some(words) = h.pow_words() else {
        return 0;
    };
    for (w_idx, w) in words.iter().enumerate() {
        for (k, limb) in w.iter().enumerate() {
            *out_pow_limbs108.add(w_idx * 12 + k) = limb.as_canonical_u32();
        }
    }
    let Some(ph) = h.pow_hash(&c) else {
        return 0;
    };
    core::ptr::copy_nonoverlapping(ph.as_ptr(), out_pow_hash32, 32);
    1
}

/// Decodes a wire transaction, checks canonical re-encode, and computes its signing digest.
/// Returns 1 on valid tx, 0 on parse/digest rejection.
#[no_mangle]
pub unsafe extern "C" fn diff_rust_tx_decode_and_digest(
    raw: *const u8,
    len: usize,
    net_id: u32,
    height: u64,
    out_dig48: *mut u8,
    out_reenc_eq: *mut i32,
) -> i32 {
    let bytes = slice::from_raw_parts(raw, len);
    let Ok(tx) = deserialize_tx(bytes) else {
        return 0;
    };
    let Ok(reenc) = tx.try_serialize() else {
        return 0;
    };
    *out_reenc_eq = if reenc.as_slice() == bytes { 1 } else { 0 };
    let Some(net) = Network::from_id(net_id) else {
        return 0;
    };
    let c = Consts24::frozen();
    let Ok(d) = tx_dig(&c, &tx, net.domain_limbs(height)) else {
        return 0;
    };
    word_to_out(&d, out_dig48);
    1
}

/// Encodes an unplaced RELBATCH using `specie_relayer::wire::encode_unplaced` and returns its
/// 32-byte `batch_id`. Items are packed as n_items * (48B cid + 8B gross + 48B dest + 48B nf).
/// Returns 1 on success, 0 on error.
#[no_mangle]
pub unsafe extern "C" fn diff_rust_relbatch_encode(
    items_raw: *const u8,
    n_items: usize,
    proof: *const u8,
    proof_len: usize,
    vk: *const u8,
    vk_len: usize,
    pws240: *const u8,
    out_buf: *mut u8,
    out_cap: usize,
    out_len: *mut usize,
    out_id32: *mut u8,
) -> i32 {
    let mut items = Vec::with_capacity(n_items);
    for i in 0..n_items {
        let base = items_raw.add(i * 152);
        let Some(chain_id) = word_from_raw(base) else { return 0 };
        let mut g = [0u8; 8];
        core::ptr::copy_nonoverlapping(base.add(48), g.as_mut_ptr(), 8);
        let gross = u64::from_le_bytes(g);
        let Some(dest) = word_from_raw(base.add(56)) else { return 0 };
        let Some(nf) = word_from_raw(base.add(104)) else { return 0 };
        items.push(UnplacedReleaseItem { chain_id, gross, dest, nf });
    }
    let mut pws = [ZERO12; 5];
    for i in 0..5 {
        let Some(w) = word_from_raw(pws240.add(i * WORD_BYTES)) else { return 0 };
        pws[i] = w;
    }
    let proof_s = slice::from_raw_parts(proof, proof_len);
    let vk_s = slice::from_raw_parts(vk, vk_len);
    let Ok(encoded) = encode_unplaced(&items, proof_s, vk_s, &pws) else {
        return 0;
    };
    if encoded.len() > out_cap {
        return -1;
    }
    core::ptr::copy_nonoverlapping(encoded.as_ptr(), out_buf, encoded.len());
    *out_len = encoded.len();
    let id = compute_batch_id(&encoded);
    core::ptr::copy_nonoverlapping(id.as_ptr(), out_id32, 32);
    1
}

// =========================================================================
// 3. Stateful consensus transitions (MMR, Nullifier, Bridge Release, StateTree)
// =========================================================================

/// Appends n_ids 32-byte header ids into a fresh Frontier and writes the 48-byte root.
#[no_mangle]
pub unsafe extern "C" fn diff_rust_history_mmr(
    ids32: *const u8,
    n_ids: usize,
    out_root48: *mut u8,
) -> i32 {
    let c = Consts24::frozen();
    let mut f = Frontier::empty();
    for i in 0..n_ids {
        let mut id = [0u8; 32];
        core::ptr::copy_nonoverlapping(ids32.add(i * 32), id.as_mut_ptr(), 32);
        let lf = hist_leaf(&c, &id);
        if f.append(&c, &lf).is_err() {
            return 0;
        }
    }
    let r = f.root(&c);
    word_to_out(&r, out_root48);
    1
}

/// Replays n_ops (48B chain_id || 48B nf) nullifier inserts, writing per-op ok(1)/dup(0) and root.
#[no_mangle]
pub unsafe extern "C" fn diff_rust_nullifier_replay(
    ops96: *const u8,
    n_ops: usize,
    out_ok: *mut u8,
    out_root48: *mut u8,
) -> i32 {
    let c = Consts24::frozen();
    let mut nul = Nullifier::seeded();
    for i in 0..n_ops {
        let base = ops96.add(i * 96);
        let Some(cid) = word_from_raw(base) else { return -1 };
        let Some(nf) = word_from_raw(base.add(48)) else { return -1 };
        *out_ok.add(i) = if nul.insert(&c, &cid, &nf).is_ok() { 1 } else { 0 };
    }
    let r = nul.root(&c);
    word_to_out(&r, out_root48);
    1
}

/// Reports rejection of the reserved chain id by register, lock and release.
#[no_mangle]
pub unsafe extern "C" fn diff_rust_zero_chain(
    amount: u64, height: u64, nf48: *const u8, reg_root48: *mut u8, nul_root48: *mut u8,
) -> u8 {
    use specie_prover::registry_w24::RegistryError;
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    let mut nul = Nullifier::seeded();
    let Some(nf) = word_from_raw(nf48) else { return 0 };
    let register = reg.register(&ZERO12, &ZERO12) == Err(RegistryError::DuplicateRegistration);
    let lock = reg.credit(&ZERO12, amount) == Err(RegistryError::NotRegistered);
    let rel = Release12 { chain_id: ZERO12, amount, nf };
    let release = apply_releases_12(&c, &mut reg, &mut nul, &[rel], height)
        == Err(ReleaseError::NotRegistered);
    word_to_out(&reg.root(&c), reg_root48);
    word_to_out(&nul.root(&c), nul_root48);
    u8::from(register) | (u8::from(lock) << 1) | (u8::from(release) << 2)
}

/// Registers + credits n_reg chains (48B cid || 8B credit), pre-inserts n_pre_nf (96B) nullifiers,
/// runs `apply_releases_12` on n_rel (48B cid || 8B amount || 48B nf) at height, and returns:
/// 0=Ok, 1=NotRegistered, 2=InactivePool, 3=ReserveUnderflow, 4=ReplayedNullifier, -1=bad input.
#[no_mangle]
pub unsafe extern "C" fn diff_rust_bridge_release_replay(
    reg56: *const u8,
    n_reg: usize,
    pre_nf96: *const u8,
    n_pre_nf: usize,
    rel104: *const u8,
    n_rel: usize,
    height: u64,
    out_reg_root48: *mut u8,
    out_nul_root48: *mut u8,
) -> i32 {
    let c = Consts24::frozen();
    let mut reg = Registry::seeded();
    for i in 0..n_reg {
        let base = reg56.add(i * 56);
        let Some(cid) = word_from_raw(base) else { return -1 };
        let mut amt_b = [0u8; 8];
        core::ptr::copy_nonoverlapping(base.add(48), amt_b.as_mut_ptr(), 8);
        let amt = u64::from_le_bytes(amt_b);
        if reg.register(&cid, &ZERO12).is_err() {
            return -1;
        }
        if amt > 0 && reg.credit(&cid, amt).is_err() {
            return -1;
        }
    }
    let mut nul = Nullifier::seeded();
    for i in 0..n_pre_nf {
        let base = pre_nf96.add(i * 96);
        let Some(cid) = word_from_raw(base) else { return -1 };
        let Some(nf) = word_from_raw(base.add(48)) else { return -1 };
        let _ = nul.insert(&c, &cid, &nf);
    }
    let mut rels = Vec::with_capacity(n_rel);
    for i in 0..n_rel {
        let base = rel104.add(i * 104);
        let Some(cid) = word_from_raw(base) else { return -1 };
        let mut amt_b = [0u8; 8];
        core::ptr::copy_nonoverlapping(base.add(48), amt_b.as_mut_ptr(), 8);
        let amount = u64::from_le_bytes(amt_b);
        let Some(nf) = word_from_raw(base.add(56)) else { return -1 };
        rels.push(Release12 { chain_id: cid, amount, nf });
    }
    let rc = match apply_releases_12(&c, &mut reg, &mut nul, &rels, height) {
        Ok(()) => 0,
        Err(ReleaseError::NotRegistered) => 1,
        Err(ReleaseError::InactivePool) => 2,
        Err(ReleaseError::ReserveUnderflow) => 3,
        Err(ReleaseError::ReplayedNullifier) => 4,
    };
    word_to_out(&reg.root(&c), out_reg_root48);
    word_to_out(&nul.root(&c), out_nul_root48);
    rc
}

/// Replays n_ops on a BlockStateTree(depth): op_kind 0=insert(word48), 1=remove(word48),
/// 2=commit_block. Writes assigned slot index for inserts (or u64::MAX otherwise) and final root.
#[no_mangle]
pub unsafe extern "C" fn diff_rust_state_tree_replay(
    depth: usize,
    kinds: *const u8,
    words48: *const u8,
    n_ops: usize,
    out_indices: *mut u64,
    out_root48: *mut u8,
) -> i32 {
    let c = Consts24::frozen();
    let mut st = BlockStateTree::new(c, depth);
    for i in 0..n_ops {
        let kind = *kinds.add(i);
        match kind {
            0 => {
                let Some(w) = word_from_raw(words48.add(i * WORD_BYTES)) else { return -1 };
                *out_indices.add(i) = st.insert(w);
            }
            1 => {
                let Some(w) = word_from_raw(words48.add(i * WORD_BYTES)) else { return -1 };
                if st.contains(&w) {
                    st.remove(&w);
                }
                *out_indices.add(i) = u64::MAX;
            }
            2 => {
                st.commit_block();
                *out_indices.add(i) = u64::MAX;
            }
            _ => return -1,
        }
    }
    word_to_out(&st.root(), out_root48);
    1
}

/// Encoded per-block step for multi-block chain replay across C++ and Rust.
#[repr(C)]
pub struct ChainBlockStep {
    pub height: u64,
    pub payload_len: u64,
    pub load: u64,
    pub n_cb: u32,
    pub n_spend: u32,
    pub n_create: u32,
    pub do_register: u32,
    pub lock_amount: u64,
    pub n_rel: u32,
    pub _pad: u32,
    pub cb_words: [[u8; 48]; 2],
    pub spend_words: [[u8; 48]; 3],
    pub create_words: [[u8; 48]; 3],
    pub reg_cid: [u8; 48],
    pub lock_cid: [u8; 48],
    pub rel_cids: [[u8; 48]; 3],
    pub rel_amts: [u64; 3],
    pub rel_nfs: [[u8; 48]; 3],
    pub hdr_id: [u8; 32],
}

/// Per-block post-state snapshot compared bit-for-bit against C++.
#[repr(C)]
pub struct ChainBlockSnap {
    pub state_root: [u8; 48],
    pub ring_root: [u8; 48],
    pub reg_root: [u8; 48],
    pub nul_root: [u8; 48],
    pub hist_root: [u8; 48],
    pub next_base_fee: u64,
    pub release_rc: i32,
    pub _pad: i32,
}

/// Replays a multi-block chain (coinbase ring maturity -> state tree spends/creates -> bridge
/// register/lock/release -> history MMR -> base_fee_next) and snapshots all 5 roots per block.
#[no_mangle]
pub unsafe extern "C" fn diff_rust_chain_replay(
    ring_depth: usize,
    state_depth: usize,
    init_base_fee: u64,
    steps: *const ChainBlockStep,
    n_blocks: usize,
    out_snaps: *mut ChainBlockSnap,
) -> i32 {
    let c = Consts24::frozen();
    let mut ring = CoinbaseRing::new_with_depth(c.clone(), ring_depth);
    let mut st = BlockStateTree::new(c.clone(), state_depth);
    let mut reg = Registry::seeded();
    let mut nul = Nullifier::seeded();
    let mut hist = Frontier::empty();
    let mut base_fee = init_base_fee;

    for b in 0..n_blocks {
        let s = &*steps.add(b);
        let slot = ring.slot_of(s.height);
        for matured in ring.pop(slot) {
            st.insert(matured);
        }
        let mut cbs = Vec::with_capacity(s.n_cb as usize);
        for i in 0..(s.n_cb as usize) {
            let Some(w) = word_from_bytes_checked_12(&s.cb_words[i]) else { return -1 };
            cbs.push(w);
        }
        ring.push(slot, &cbs);

        for i in 0..(s.n_spend as usize) {
            let Some(w) = word_from_bytes_checked_12(&s.spend_words[i]) else { return -1 };
            if st.contains(&w) {
                st.remove(&w);
            }
        }
        for i in 0..(s.n_create as usize) {
            let Some(w) = word_from_bytes_checked_12(&s.create_words[i]) else { return -1 };
            st.insert(w);
        }
        st.commit_block();

        if s.do_register != 0 {
            let Some(cid) = word_from_bytes_checked_12(&s.reg_cid) else { return -1 };
            let _ = reg.register(&cid, &ZERO12);
        }
        if s.lock_amount > 0 {
            let Some(cid) = word_from_bytes_checked_12(&s.lock_cid) else { return -1 };
            let _ = reg.credit(&cid, s.lock_amount);
        }
        let mut rels = Vec::with_capacity(s.n_rel as usize);
        for i in 0..(s.n_rel as usize) {
            let Some(cid) = word_from_bytes_checked_12(&s.rel_cids[i]) else { return -1 };
            let Some(nf) = word_from_bytes_checked_12(&s.rel_nfs[i]) else { return -1 };
            rels.push(Release12 { chain_id: cid, amount: s.rel_amts[i], nf });
        }
        let release_rc = match apply_releases_12(&c, &mut reg, &mut nul, &rels, s.height) {
            Ok(()) => 0,
            Err(ReleaseError::NotRegistered) => 1,
            Err(ReleaseError::InactivePool) => 2,
            Err(ReleaseError::ReserveUnderflow) => 3,
            Err(ReleaseError::ReplayedNullifier) => 4,
        };

        let lf = hist_leaf(&c, &s.hdr_id);
        if hist.append(&c, &lf).is_err() {
            return -1;
        }
        base_fee = base_fee_next(base_fee, s.payload_len, s.load);

        let snap = &mut *out_snaps.add(b);
        snap.state_root = word_to_bytes_12(&st.root());
        snap.ring_root = word_to_bytes_12(&ring.root());
        snap.reg_root = word_to_bytes_12(&reg.root(&c));
        snap.nul_root = word_to_bytes_12(&nul.root(&c));
        snap.hist_root = word_to_bytes_12(&hist.root(&c));
        snap.next_base_fee = base_fee;
        snap.release_rc = release_rc;
        snap._pad = 0;
    }
    1
}
