// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Rust FFI shim exposing unmodified `specie-prover` full-block functions to the C++ full-block
// differential harness and libFuzzer target.
//
// Zero changes under `prover/`; every call delegates directly to production crate entry points.

use std::slice;
use std::sync::OnceLock;

use specie_prover::air::base_fee_next_model as bfn;
use specie_prover::air::block_tx24::{bridge_op_digest_of_slots, Op, Seg};
use specie_prover::exec_root::{
    exec_root_w24, OP_BRIDGE_LOCK_RESERVE, OP_BRIDGE_REGISTER_INSERT, OP_COINBASE_INSERT,
    OP_INPUT_DELETE, OP_OUTPUT_INSERT,
};
use specie_prover::hash::{amount_word_12, commitment_of_12};
use specie_prover::indexed_tree_w24::{
    apply_block, apply_block_placed, assign_placement, revert_block, revert_block_placed, Block,
    PlacedBlock, PlacedTx, Reject as IdxReject, State, Tx as IdxTx,
};
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};
use specie_prover::state_machine::{
    bridge_tx_position_reject, check_release_amount, coinbase_outputs_valid, emission, expiry_ok,
    payload_vbytes, realized_fee, sec_fee, v2_lock_change_floor_ok, vsize, AGG_LAG,
};
use specie_prover::tx_wire::{
    deserialize_batch_witnesses, deserialize_producer_body_batch_v2, deserialize_releases_gross,
    serialize_batch_witnesses, serialize_releases_gross, word_from_bytes_12, word_to_bytes_12,
};

fn c24() -> &'static Consts24 {
    static C: OnceLock<Consts24> = OnceLock::new();
    C.get_or_init(Consts24::frozen)
}

unsafe fn read_word48(ptr: *const u8) -> Word12 {
    let mut b = [0u8; 48];
    std::ptr::copy_nonoverlapping(ptr, b.as_mut_ptr(), 48);
    word_from_bytes_12(&b)
}

unsafe fn write_word48(w: &Word12, out: *mut u8) {
    let b = word_to_bytes_12(w);
    std::ptr::copy_nonoverlapping(b.as_ptr(), out, 48);
}

fn reject_code(r: IdxReject) -> i32 {
    match r {
        IdxReject::CommitmentIsEmpty => 1,
        IdxReject::InputNotInState => 2,
        IdxReject::CapacityExhausted => 3,
        IdxReject::IndexOutOfRange => 4,
        IdxReject::InputSlotMismatch => 5,
        IdxReject::InputSlotConsumed => 6,
        IdxReject::OutputSlotOccupied => 7,
    }
}

/// Parses a raw bridge-in suffix (`releases_gross || batch_witnesses`) and canonically re-encodes.
/// Returns 1 on accept (writing counts and re-encoded bytes into `reenc_out`), 0 on reject.
#[no_mangle]
pub unsafe extern "C" fn fb_rust_parse_bridge_in_suffix(
    bytes: *const u8,
    len: usize,
    n_rel_out: *mut u32,
    n_wit_out: *mut u32,
    reenc_out: *mut u8,
    reenc_cap: usize,
    reenc_len_out: *mut usize,
) -> i32 {
    let data = if len == 0 { &[] } else { slice::from_raw_parts(bytes, len) };
    if data.is_empty() {
        *n_rel_out = 0;
        *n_wit_out = 0;
        *reenc_len_out = 0;
        return 1;
    }
    if data.len() < 4 {
        return 0;
    }
    let n_rel = u32::from_le_bytes([data[0], data[1], data[2], data[3]]) as usize;
    if n_rel == 0 || n_rel > 32 {
        return 0;
    }
    let rel_bytes = match 4usize.checked_add(n_rel.saturating_mul(156)) {
        Some(n) if n <= data.len() => n,
        _ => return 0,
    };
    let Ok(rels) = deserialize_releases_gross(&data[..rel_bytes]) else {
        return 0;
    };
    let Ok(wits) = deserialize_batch_witnesses(&data[rel_bytes..], n_rel) else {
        return 0;
    };
    let mut enc = serialize_releases_gross(&rels);
    enc.extend_from_slice(&serialize_batch_witnesses(&wits));
    if enc.len() > reenc_cap {
        return -1;
    }
    std::ptr::copy_nonoverlapping(enc.as_ptr(), reenc_out, enc.len());
    *n_rel_out = rels.len() as u32;
    *n_wit_out = wits.len() as u32;
    *reenc_len_out = enc.len();
    1
}

/// Parses a full producer body (`deserialize_producer_body_batch_v2`), derives canonical
/// `executionRoot`, `bridge_op_digest_of_slots`, and `payload_vbytes`.
/// Returns 1 on accept, 0 on parse/release reject.
#[no_mangle]
pub unsafe extern "C" fn fb_rust_producer_body_exec_and_bridge(
    body_bytes: *const u8,
    body_len: usize,
    matured_coms_48: *const u8,
    n_matured: usize,
    height: u64,
    exec_root_out48: *mut u8,
    bridge_digest_out48: *mut u8,
    vbytes_out: *mut u64,
) -> i32 {
    let data = if body_len == 0 { &[] } else { slice::from_raw_parts(body_bytes, body_len) };
    let Some((_emis, coinbase, matured_slots, txs, releases, _batches)) =
        deserialize_producer_body_batch_v2(data)
    else {
        return 0;
    };
    if n_matured > 0 && matured_slots.len() != n_matured {
        return 0;
    }
    let c = c24();

    // Build both the executionRoot fold and the block_tx24 Seg + slots stream in canonical order.
    let mut exec_d = ZERO12;
    let mut segs: Vec<Seg> = Vec::new();
    let mut slots: Vec<u32> = Vec::new();

    for j in 0..n_matured {
        let cm = read_word48(matured_coms_48.add(j * 48));
        let slot = matured_slots[j];
        let leaf = exec_root_w24::exec_leaf_12_txbound(c, OP_COINBASE_INSERT, 0, slot, &cm);
        exec_d = hash_two_n12(c, &exec_d, &leaf);
        segs.push(Seg { op: Op::MaturedCoinbaseInsert, amount: 0, owner: ZERO12, salt: ZERO12 });
        slots.push(slot);
    }

    let mut txi = 0u32;
    for tx in &txs {
        txi += 1;
        for inp in &tx.inputs {
            let cm = commitment_of_12(c, inp.amount, &inp.owner, &inp.salt);
            let leaf =
                exec_root_w24::exec_leaf_12_txbound(c, OP_INPUT_DELETE, txi, inp.idx, &cm);
            exec_d = hash_two_n12(c, &exec_d, &leaf);
            let op = if tx.version == 2 { Op::InputDeleteLock } else { Op::InputDelete };
            segs.push(Seg { op, amount: inp.amount, owner: inp.owner, salt: inp.salt });
            slots.push(inp.idx);
        }
        for out in &tx.outputs {
            let cm = commitment_of_12(c, out.amount, &out.owner, &out.salt);
            let leaf =
                exec_root_w24::exec_leaf_12_txbound(c, OP_OUTPUT_INSERT, txi, out.idx, &cm);
            exec_d = hash_two_n12(c, &exec_d, &leaf);
            segs.push(Seg {
                op: Op::OutputInsert,
                amount: out.amount,
                owner: out.owner,
                salt: out.salt,
            });
            slots.push(out.idx);
        }
        if tx.version == 2 {
            let Some(lk) = tx.lock else {
                return 0;
            };
            let lw = amount_word_12(lk.a_lock);
            let mc = lk.mint_commitment(c);
            let pair = hash_two_n12(c, &lw, &mc);
            let leaf =
                exec_root_w24::exec_leaf_12_txbound(c, OP_BRIDGE_LOCK_RESERVE, txi, 0, &pair);
            exec_d = hash_two_n12(c, &exec_d, &leaf);
            segs.push(Seg { op: Op::BridgeLock, amount: lk.a_lock, owner: mc, salt: ZERO12 });
            slots.push(0);
        } else if tx.version == 3 {
            let Some(rp) = &tx.reg_params else {
                return 0;
            };
            let cid = rp.chain_id(c);
            let pair = hash_two_n12(c, &cid, &cid);
            let leaf =
                exec_root_w24::exec_leaf_12_txbound(c, OP_BRIDGE_REGISTER_INSERT, txi, 0, &pair);
            exec_d = hash_two_n12(c, &exec_d, &leaf);
            segs.push(Seg { op: Op::BridgeRegister, amount: 0, owner: cid, salt: ZERO12 });
            slots.push(0);
        }
    }

    if height > AGG_LAG {
        for r in &releases {
            if check_release_amount(height, r.gross).is_err() {
                return 0;
            }
            let seg = Seg::bridge_release(c, r.nf, r.gross, height, r.dest);
            let coin = commitment_of_12(c, seg.amount, &seg.owner, &seg.salt);
            let pair = hash_two_n12(c, &coin, &r.nf);
            let leaf = exec_root_w24::exec_leaf_12_release(c, txi, r.idx, r.gross, &pair);
            exec_d = hash_two_n12(c, &exec_d, &leaf);
            segs.push(seg);
            slots.push(r.idx);
        }
    }

    let bd = bridge_op_digest_of_slots(c, &segs, &[], &slots);
    write_word48(&exec_d, exec_root_out48);
    write_word48(&bd, bridge_digest_out48);
    *vbytes_out = payload_vbytes(
        coinbase.len() as u64,
        txs.iter().map(|t| (t.version, t.inputs.len(), t.outputs.len())),
        releases.len() as u64,
    );
    1
}

#[repr(C)]
pub struct FbPlacedItem {
    pub com: [u8; 48],
    pub slot: u64,
}

#[repr(C)]
pub struct FbPlacedResult {
    pub rc: i32,
    pub root: [u8; 48],
    pub h: u64,
    pub free_len: u64,
    pub reverted_root: [u8; 48],
    pub reverted_h: u64,
    pub reverted_free_len: u64,
}

/// Seeds a Rust `indexed_tree_w24::State` with `init_coms` (via `apply_block`), optionally runs
/// `assign_placement` + `apply_block_placed` + `revert_block_placed` on a test placed block, and
/// writes exact reject codes, post-apply root/allocator state, and post-revert state.
#[no_mangle]
pub unsafe extern "C" fn fb_rust_placed_block_check(
    init_coms_48: *const u8,
    n_init: usize,
    seed_spend_coms_48: *const u8,
    n_seed_spend: usize,
    matured: *const FbPlacedItem,
    n_matured: usize,
    inputs: *const FbPlacedItem,
    n_in: usize,
    outputs: *const FbPlacedItem,
    n_out: usize,
    use_auto_assign: u8,
    assigned_slots_out: *mut u64,
    res_out: *mut FbPlacedResult,
) {
    let mut st = State::new(c24().clone());
    if n_init > 0 {
        let init_vec: Vec<Word12> =
            (0..n_init).map(|i| read_word48(init_coms_48.add(i * 48))).collect();
        let seed_blk = Block { coinbase_matured: init_vec, txs: Vec::new() };
        apply_block(&mut st, &seed_blk).expect("seed init block");
    }
    if n_seed_spend > 0 {
        let spends: Vec<Word12> =
            (0..n_seed_spend).map(|i| read_word48(seed_spend_coms_48.add(i * 48))).collect();
        let blk = Block { coinbase_matured: Vec::new(), txs: vec![IdxTx { inputs: spends, outputs: Vec::new() }] };
        let j = apply_block(&mut st, &blk).expect("seed spend block");
        // Verify revert_block + re-apply identity on the seed spend block too.
        let r_after = st.root();
        revert_block(&mut st, &j);
        apply_block(&mut st, &blk).expect("re-apply seed spend block");
        assert_eq!(st.root(), r_after, "revert_block + re-apply root drift");
    }

    let placed = if use_auto_assign != 0 {
        let m_slice = if n_matured == 0 { &[] } else { slice::from_raw_parts(matured, n_matured) };
        let i_slice = if n_in == 0 { &[] } else { slice::from_raw_parts(inputs, n_in) };
        let o_slice = if n_out == 0 { &[] } else { slice::from_raw_parts(outputs, n_out) };
        let blk = Block {
            coinbase_matured: m_slice.iter().map(|x| word_from_bytes_12(&x.com)).collect(),
            txs: if i_slice.is_empty() && o_slice.is_empty() {
                Vec::new()
            } else {
                vec![IdxTx {
                    inputs: i_slice.iter().map(|x| word_from_bytes_12(&x.com)).collect(),
                    outputs: o_slice.iter().map(|x| word_from_bytes_12(&x.com)).collect(),
                }]
            },
        };
        match assign_placement(&st, &blk) {
            Ok(pb) => {
                let mut k = 0usize;
                for &(_, s) in &pb.coinbase_matured {
                    *assigned_slots_out.add(k) = s;
                    k += 1;
                }
                for tx in &pb.txs {
                    for &(_, s) in &tx.inputs {
                        *assigned_slots_out.add(k) = s;
                        k += 1;
                    }
                    for &(_, s) in &tx.outputs {
                        *assigned_slots_out.add(k) = s;
                        k += 1;
                    }
                }
                pb
            }
            Err(e) => {
                let r = st.root();
                (*res_out) = FbPlacedResult {
                    rc: reject_code(e),
                    root: word_to_bytes_12(&r),
                    h: st.alloc.h,
                    free_len: st.alloc.free.len() as u64,
                    reverted_root: word_to_bytes_12(&r),
                    reverted_h: st.alloc.h,
                    reverted_free_len: st.alloc.free.len() as u64,
                };
                return;
            }
        }
    } else {
        let m_slice = if n_matured == 0 { &[] } else { slice::from_raw_parts(matured, n_matured) };
        let i_slice = if n_in == 0 { &[] } else { slice::from_raw_parts(inputs, n_in) };
        let o_slice = if n_out == 0 { &[] } else { slice::from_raw_parts(outputs, n_out) };
        PlacedBlock {
            coinbase_matured: m_slice
                .iter()
                .map(|x| (word_from_bytes_12(&x.com), x.slot))
                .collect(),
            txs: if i_slice.is_empty() && o_slice.is_empty() {
                Vec::new()
            } else {
                vec![PlacedTx {
                    inputs: i_slice.iter().map(|x| (word_from_bytes_12(&x.com), x.slot)).collect(),
                    outputs: o_slice.iter().map(|x| (word_from_bytes_12(&x.com), x.slot)).collect(),
                }]
            },
        }
    };

    match apply_block_placed(&mut st, &placed) {
        Ok(journal) => {
            let post_root = word_to_bytes_12(&st.root());
            let post_h = st.alloc.h;
            let post_free = st.alloc.free.len() as u64;
            revert_block_placed(&mut st, &journal);
            (*res_out) = FbPlacedResult {
                rc: 0,
                root: post_root,
                h: post_h,
                free_len: post_free,
                reverted_root: word_to_bytes_12(&st.root()),
                reverted_h: st.alloc.h,
                reverted_free_len: st.alloc.free.len() as u64,
            };
        }
        Err(e) => {
            let r = word_to_bytes_12(&st.root());
            (*res_out) = FbPlacedResult {
                rc: reject_code(e),
                root: r,
                h: st.alloc.h,
                free_len: st.alloc.free.len() as u64,
                reverted_root: r,
                reverted_h: st.alloc.h,
                reverted_free_len: st.alloc.free.len() as u64,
            };
        }
    }
}

/// Checks Rust `state_machine` block-level rules (coinbase, bridge tx ordering, expiry, v2 floor).
#[no_mangle]
pub unsafe extern "C" fn fb_rust_state_machine_checks(
    height: u64,
    base_fee: u64,
    cb_amts: *const u64,
    n_cb: usize,
    required_cb: u64,
    tx_vers: *const u32,
    n_tx: usize,
    expiry_h: u64,
    v2_change: u64,
    vsize_ver: u8,
    vsize_in: usize,
    vsize_out: usize,
    sin_for_sec: u64,
    out_flags: *mut u32,
    out_realized: *mut u64,
    out_sec: *mut u64,
    out_emis: *mut u64,
) {
    let cb = if n_cb == 0 { &[] } else { slice::from_raw_parts(cb_amts, n_cb) };
    let vers = if n_tx == 0 { &[] } else { slice::from_raw_parts(tx_vers, n_tx) };
    let mut flags = 0u32;
    if coinbase_outputs_valid(cb, required_cb) {
        flags |= 1 << 0;
    }
    if bridge_tx_position_reject(vers).is_some() {
        flags |= 1 << 1;
    }
    if expiry_ok(expiry_h, height).is_ok() {
        flags |= 1 << 2;
    }
    if v2_lock_change_floor_ok(v2_change).is_ok() {
        flags |= 1 << 3;
    }
    *out_flags = flags;
    *out_realized = realized_fee(base_fee, vsize(vsize_ver, vsize_in, vsize_out));
    *out_sec = sec_fee(height, sin_for_sec);
    *out_emis = emission(height);
}

/// Runs the in-circuit AIR base_fee_next witness generator and constraint checker.
/// Returns 0 on success (writing `next` to `out_next`), 1 if witness failed, 2 if check failed.
#[no_mangle]
pub unsafe extern "C" fn fb_rust_air_base_fee_next(
    b: u64,
    payload_len: u64,
    load: u64,
    out_next: *mut u64,
) -> i32 {
    let Some(w) = bfn::witness(b, payload_len, load) else {
        return 1;
    };
    let Ok((lo, hi)) = bfn::check(&w, b & 0xFFFF, b >> 16, payload_len, load) else {
        return 2;
    };
    *out_next = lo | (hi << 16);
    0
}
