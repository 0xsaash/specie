//! C-ABI exports of the fold crate: aggregate verify, history receipts, proving, release screening.
//! The node links this library next to the prover library; all pointers are borrowed for the call.
//! `specie_verify_aggregate` returns 0 when the aggregate verifies under the fold VK and its public
//! inputs bind the genesis constants, tip header, cumulative work and height; 1 null or empty
//! arguments, 2 VK decode failure, 3 aggregate decode failure, 4 proof verification failure (with the
//! cyclic verifier-data binding), 5 public-input mismatch. The history-receipt export adds 7 (height
//! beyond the leaf count), 8 (bad path shape), 9 (recomputed header id not at the claimed position).
//! Public inputs begin R_initial [0..12], R_latest [12..24], id_initial [24..40], id_latest [40..56],
//! cumulative work [56..72], height [72]; the classed production lane continues with ring, bridge,
//! load and history-accumulator fields (`canonicity::HIST_OFF_CLASSED`).

use std::panic::{catch_unwind, AssertUnwindSafe};

use p3_field::PrimeField32;
use p3_koala_bear::KoalaBear;
use plonky2::plonk::circuit_data::VerifierCircuitData;
use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
use crate::gate_serializer::SpecieGateSerializer;
use specie_prover::header::off;
use specie_prover::header::{Header, HEADER_LEN, ROOT_LEN};

use crate::*;

fn parse_release_param_words(
    bytes: &[u8; specie_prover::tx_wire::pw::COUNT * ROOT_LEN],
) -> Option<[specie_prover::poseidon2_w24::Word12; specie_prover::tx_wire::pw::COUNT]> {
    use specie_prover::tx_wire::pw;
    let mut params = [specie_prover::poseidon2_w24::ZERO12; pw::COUNT];
    for (out, chunk) in params.iter_mut().zip(bytes.chunks_exact(ROOT_LEN)) {
        let word: &[u8; ROOT_LEN] = chunk.try_into().expect("one complete parameter Word");
        *out = specie_prover::tx_wire::word_from_bytes_checked_12(word)?;
    }
    Some(params)
}

#[cfg(test)]
mod release_param_word_tests {
    use super::*;
    use specie_prover::tx_wire::pw;

    #[test]
    fn c_buffer_is_exactly_five_words_and_checks_the_last_one() {
        const _: () = assert!(pw::COUNT == 5);
        let mut bytes = [0u8; pw::COUNT * ROOT_LEN];
        for i in 0..pw::COUNT {
            bytes[i * ROOT_LEN..i * ROOT_LEN + 4].copy_from_slice(&(i as u32 + 1).to_le_bytes());
        }
        let words = parse_release_param_words(&bytes).expect("five canonical Words");
        for (i, word) in words.iter().enumerate() {
            assert_eq!(word[0].as_canonical_u32(), i as u32 + 1);
        }

        bytes[(pw::COUNT - 1) * ROOT_LEN..(pw::COUNT - 1) * ROOT_LEN + 4]
            .copy_from_slice(&KoalaBear::ORDER_U32.to_le_bytes());
        assert!(parse_release_param_words(&bytes).is_none(), "the fifth Word is checked too");
    }

}

/// Verifies an encoded aggregate under the fold VK and binds its PIs to the node's consensus values.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_verify_aggregate(
    vk_bytes: *const u8,
    vk_len: usize,
    header: *const u8,
    height: u64,
    cum_work_be: *const u8,
    genesis_root48: *const u8,
    genesis_id32: *const u8,
    agg_bytes: *const u8,
    agg_len: usize,
) -> i32 {
    if vk_bytes.is_null()
        || header.is_null()
        || cum_work_be.is_null()
        || genesis_root48.is_null()
        || genesis_id32.is_null()
        || agg_bytes.is_null()
        || vk_len == 0
        || agg_len == 0
    {
        return 1;
    }
    let vk_slice = unsafe { core::slice::from_raw_parts(vk_bytes, vk_len) };
    let agg_slice = unsafe { core::slice::from_raw_parts(agg_bytes, agg_len) };
    let hdr_arr: &[u8; HEADER_LEN] = unsafe { &*(header as *const [u8; HEADER_LEN]) };
    let cum_arr: &[u8; 32] = unsafe { &*(cum_work_be as *const [u8; 32]) };
    let groot_arr: &[u8; ROOT_LEN] = unsafe { &*(genesis_root48 as *const [u8; ROOT_LEN]) };
    let gid_arr: &[u8; 32] = unsafe { &*(genesis_id32 as *const [u8; 32]) };
    match verify_aggregate_impl(vk_slice, hdr_arr, height, cum_arr, groot_arr, gid_arr, agg_slice) {
        Ok(_) => 0,
        Err(rc) => rc,
    }
}

/// Safe twin of `specie_verify_aggregate` that returns the verified public inputs, or the rc.
pub fn verify_aggregate_authenticated_pis(
    vk: &[u8], tip_header: &[u8; HEADER_LEN], height: u64, cum_work_be: &[u8; 32], genesis_root48: &[u8; ROOT_LEN], genesis_id32: &[u8; 32], agg: &[u8],
) -> Result<Vec<KoalaBear>, i32> {
    if vk.is_empty() || agg.is_empty() { return Err(1); }
    verify_aggregate_impl(vk, tip_header, height, cum_work_be, genesis_root48, genesis_id32, agg).map(|p| p.public_inputs)
}

fn verify_aggregate_impl(
    vk_slice: &[u8], hdr_arr: &[u8; HEADER_LEN], height: u64, cum_arr: &[u8; 32], groot_arr: &[u8; ROOT_LEN], gid_arr: &[u8; 32], agg_slice: &[u8],
) -> Result<plonky2::plonk::proof::ProofWithPublicInputs<KoalaBear, C, D, NHO>, i32> {
    debug_assert!(
        groot_arr.iter().any(|&b| b != 0) && gid_arr.iter().any(|&b| b != 0),
        "specie_verify_aggregate: genesis root/id are all-zero — a caller wired request-supplied/uninitialized \
         bytes into the pinned-genesis params"
    );

    // The VK MUST be the node's own pinned fold VK: a crafted length prefix aborts via OOM, which
    // `catch_unwind` cannot intercept. Chain-supplied VKs go through the bounded supplied-wrap path.
    let vk = match catch_unwind(AssertUnwindSafe(|| {
        VerifierCircuitData::<KoalaBear, C, D, NHO>::from_bytes(vk_slice.to_vec(), &SpecieGateSerializer)
    })) {
        Ok(Ok(vk)) => vk,
        _ => return Err(2),
    };

    let proof = match catch_unwind(AssertUnwindSafe(|| decode_aggregate(agg_slice, &vk.common))) {
        Ok(Ok(p)) => p,
        _ => return Err(3),
    };

    let verified = catch_unwind(AssertUnwindSafe(|| {
        check_cyclic_proof_verifier_data(&proof, &vk.verifier_only, &vk.common).is_ok()
            && vk.verify(proof.clone()).is_ok()
    }));
    if !matches!(verified, Ok(true)) {
        return Err(4);
    }

    const RW: usize = 12;
    const GW: usize = 16;
    let pis = &proof.public_inputs;
    if pis.len() < 2 * RW + 3 * GW + 1 {
        return Err(5);
    }
    let hdr = Header::deserialize(hdr_arr);
    if word_bytes12_kb(&pis[0..RW]) != *groot_arr {
        return Err(5);
    }
    if word_bytes12_kb(&pis[RW..2 * RW]) != hdr.state_root {
        return Err(5);
    }
    if pis[2 * RW..2 * RW + GW] != id_groups_kb(gid_arr)[..] {
        return Err(5);
    }
    let c24_tip = specie_prover::poseidon2_w24::Consts24::frozen();
    let tip_id = hdr.pow_hash(&c24_tip).ok_or(5)?;
    if pis[2 * RW + GW..2 * RW + 2 * GW] != id_groups_kb(&tip_id)[..] {
        return Err(5);
    }
    let mut cum_le = *cum_arr;
    cum_le.reverse();
    if pis[2 * RW + 2 * GW..2 * RW + 3 * GW] != id_groups_kb(&cum_le)[..] {
        return Err(5);
    }
    if pis[2 * RW + 3 * GW].as_canonical_u32() as u64 != height {
        return Err(5);
    }
    {
        use crate::canonicity::{NET_LIMBS, NET_OFF_CLASSED};
        let net = crate::network_pins::network_of_genesis(gid_arr).ok_or(5)?;
        if vk.common.num_public_inputs < NET_OFF_CLASSED + NET_LIMBS || pis.len() < NET_OFF_CLASSED + NET_LIMBS {
            return Err(5);
        }
        let id = net.network_id();
        let want = [id & 0xffff, id >> 16];
        for l in 0..NET_LIMBS {
            if pis[NET_OFF_CLASSED + l].as_canonical_u32() != want[l] {
                return Err(5);
            }
        }
    }
    #[cfg(feature = "history")]
    {
        use crate::canonicity::HIST_OFF_CLASSED;
        use specie_prover::history_w24::HIST_PEAKS;
        if vk.common.num_public_inputs < HIST_OFF_CLASSED + 12 + 12 * HIST_PEAKS
            || pis.len() < HIST_OFF_CLASSED + 12 + 12 * HIST_PEAKS
        {
            return Err(5);
        }
        let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
        let anchor = specie_prover::history_w24::Frontier::genesis(&c24, gid_arr).root(&c24);
        if pis[HIST_OFF_CLASSED..HIST_OFF_CLASSED + 12] != anchor[..] {
            return Err(5);
        }
    }
    let _ = &vk;
    Ok(proof)
}

#[cfg(feature = "history")]
fn word12_from_bytes_le(b: &[u8]) -> Option<[KoalaBear; 12]> {
    use p3_field::{AbstractField, PrimeField64};
    if b.len() != 48 { return None; }
    let mut w = [KoalaBear::zero(); 12];
    for i in 0..12 {
        let v = u32::from_le_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]);
        if (v as u64) >= KoalaBear::ORDER_U64 { return None; }
        w[i] = KoalaBear::from_canonical_u32(v);
    }
    Some(w)
}

/// Checks a history receipt against verified aggregate PIs; returns the header id, or the rc.
#[cfg(feature = "history")]
pub fn verify_history_receipt_against_pis(
    pis: &[KoalaBear], hist_off: usize, expect_net: specie_prover::signing_domain::Network,
    claim_height: u64, claim_header: &[u8; HEADER_LEN], path: &[[KoalaBear; 12]],
) -> Result<[u8; 32], i32> {
    use crate::canonicity::NET_LIMBS;
    use specie_prover::history_w24::{Frontier, HistError, HIST_PEAKS};
    const RW: usize = 12;
    const GW: usize = 16;
    if hist_off.checked_add(12 + 12 * HIST_PEAKS).is_none() || pis.len() <= 2 * RW + 3 * GW {
        return Err(5);
    }
    if pis.len() < hist_off + 12 + 12 * HIST_PEAKS { return Err(5); }
    {
        let net_off = hist_off.checked_sub(NET_LIMBS).ok_or(5)?;
        let id = expect_net.network_id();
        let want = [id & 0xffff, id >> 16];
        for l in 0..NET_LIMBS {
            if pis[net_off + l].as_canonical_u32() != want[l] { return Err(5); }
        }
    }
    let height = pis[2 * RW + 3 * GW].as_canonical_u32() as u64;
    let peaks: [[KoalaBear; 12]; HIST_PEAKS] = core::array::from_fn(|s| core::array::from_fn(|i| pis[hist_off + 12 + s * 12 + i]));
    let frontier = Frontier::from_authenticated(peaks, height + 1).map_err(|_| 7)?;
    let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
    let hdr = Header::deserialize(claim_header);
    match frontier.verify_receipt(&c24, claim_height, &hdr, path) {
        Ok(id) => Ok(id),
        Err(HistError::HeightNotInFrontier) => Err(7),
        Err(HistError::PathLength) | Err(HistError::NonCanonicalHeader) => Err(8),
        Err(HistError::PeakMismatch) => Err(9),
        Err(HistError::OutOfRange) => Err(7),
    }
}

/// Verifies the aggregate, then a history receipt against its frontier; writes the header id.
#[cfg(feature = "history")]
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn specie_verify_history_receipt(
    vk_bytes: *const u8, vk_len: usize,
    tip_header: *const u8, height: u64, cum_work_be: *const u8, genesis_root48: *const u8, genesis_id32: *const u8,
    agg_bytes: *const u8, agg_len: usize,
    claim_height: u64, claim_header: *const u8, path_words: *const u8, path_len: usize, out_id32: *mut u8,
) -> i32 {
    if vk_bytes.is_null() || tip_header.is_null() || cum_work_be.is_null() || genesis_root48.is_null() || genesis_id32.is_null()
        || agg_bytes.is_null() || claim_header.is_null() || out_id32.is_null() || (path_len > 0 && path_words.is_null())
        || vk_len == 0 || agg_len == 0 || path_len > specie_prover::history_w24::HIST_PEAKS
    {
        return 1;
    }
    let vk_slice = unsafe { core::slice::from_raw_parts(vk_bytes, vk_len) };
    let agg_slice = unsafe { core::slice::from_raw_parts(agg_bytes, agg_len) };
    let hdr_arr: &[u8; HEADER_LEN] = unsafe { &*(tip_header as *const [u8; HEADER_LEN]) };
    let cum_arr: &[u8; 32] = unsafe { &*(cum_work_be as *const [u8; 32]) };
    let groot_arr: &[u8; ROOT_LEN] = unsafe { &*(genesis_root48 as *const [u8; ROOT_LEN]) };
    let gid_arr: &[u8; 32] = unsafe { &*(genesis_id32 as *const [u8; 32]) };
    let claim_arr: &[u8; HEADER_LEN] = unsafe { &*(claim_header as *const [u8; HEADER_LEN]) };
    let proof = match verify_aggregate_impl(vk_slice, hdr_arr, height, cum_arr, groot_arr, gid_arr, agg_slice) { Ok(p) => p, Err(rc) => return rc };
    let raw: &[u8] = if path_len == 0 { &[] } else { unsafe { core::slice::from_raw_parts(path_words, 48 * path_len) } };
    let mut path = Vec::with_capacity(path_len);
    for l in 0..path_len {
        match word12_from_bytes_le(&raw[48 * l..48 * l + 48]) { Some(w) => path.push(w), None => return 8 }
    }
    let expect_net = match crate::network_pins::network_of_genesis(gid_arr) {
        Some(n) => n,
        None => return 5,
    };
    let r = catch_unwind(AssertUnwindSafe(|| verify_history_receipt_against_pis(&proof.public_inputs, crate::canonicity::HIST_OFF_CLASSED, expect_net, claim_height, claim_arr, &path)));
    match r {
        Ok(Ok(id)) => { unsafe { core::slice::from_raw_parts_mut(out_id32, 32) }.copy_from_slice(&id); 0 }
        Ok(Err(rc)) => rc,
        Err(_) => 9,
    }
}


/// Builds a cached fold prover for a designated network and FRI mode; returns null on failure.
#[unsafe(no_mangle)]
pub extern "C" fn specie_fold_prover_new(network_id: u32, fri_mode: u32) -> *mut FoldProver {
    let net = match specie_prover::signing_domain::Network::from_id(network_id) {
        Some(n) => n,
        None => return core::ptr::null_mut(), // not a designated network ⇒ refuse, never default
    };
    match catch_unwind(AssertUnwindSafe(|| {
        let mut p = FoldProver::new(fri_mode);
        p.set_network(net);
        p
    })) {
        Ok(prover) => Box::into_raw(Box::new(prover)),
        Err(_) => core::ptr::null_mut(),
    }
}

/// Builds a cached fold prover at an explicit ring depth (fixes maturity and the fold VK).
#[unsafe(no_mangle)]
pub extern "C" fn specie_fold_prover_new_with_ring_depth(
    network_id: u32,
    fri_mode: u32,
    ring_depth: u32,
) -> *mut FoldProver {
    let net = match specie_prover::signing_domain::Network::from_id(network_id) {
        Some(n) => n,
        None => return core::ptr::null_mut(), // not a designated network ⇒ refuse, never default
    };
    if ring_depth == 0 {
        return core::ptr::null_mut();
    }
    let d = ring_depth as usize;
    match catch_unwind(AssertUnwindSafe(|| {
        let mut p = FoldProver::new_with_ring_depth(fri_mode, d);
        p.set_network(net);
        p
    })) {
        Ok(prover) => Box::into_raw(Box::new(prover)),
        Err(_) => core::ptr::null_mut(),
    }
}

/// Frees a fold-prover handle; null is a no-op.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_fold_prover_free(prover: *mut FoldProver) {
    if !prover.is_null() {
        drop(unsafe { Box::from_raw(prover) });
    }
}

/// Proves one fold step on a cached prover, advancing its held state, and writes the aggregate.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_fold_prove(
    prover: *mut FoldProver,
    prev_agg: *const u8,
    prev_len: usize,
    header: *const u8,
    body: *const u8,
    body_len: usize,
    load_class: u64,
    r_genesis48: *const u8,
    genesis_id32: *const u8,
    out: *mut u8,
    out_len: *mut usize,
) -> i32 {
    use p3_field::AbstractField;

    if prover.is_null()
        || header.is_null()
        || body.is_null()
        || r_genesis48.is_null()
        || genesis_id32.is_null()
        || out.is_null()
        || out_len.is_null()
        || (prev_len != 0 && prev_agg.is_null())
        || body_len == 0
    {
        return 2;
    }
    let prover = unsafe { &mut *prover };

    if prover.is_poisoned() {
        return 7;
    }

    let class_index = match SIG_CLASSES.iter().position(|&c| c as u64 == load_class) {
        Some(i) => i,
        None => return 3,
    };

    let body_slice = unsafe { core::slice::from_raw_parts(body, body_len) };
    let hdr_arr: &[u8; HEADER_LEN] = unsafe { &*(header as *const [u8; HEADER_LEN]) };

    let dbg = std::env::var("SPECIE_FOLD_DEBUG").is_ok();
    if dbg {
        let groot8 = unsafe { core::slice::from_raw_parts(r_genesis48, 8) };
        eprintln!(
            "[fold_prove] HEADER_LEN={HEADER_LEN} prev_len={prev_len} body_len={body_len} class={load_class}\n  \
             hdr stateRoot@80[0..8]={:02x?}  ring@172[0..8]={:02x?}  exec@220[0..8]={:02x?}  bridge@268[0..8]={:02x?}\n  \
             groot[0..8]={groot8:02x?}",
            &hdr_arr[off::STATE_ROOT..off::STATE_ROOT + 8],
            &hdr_arr[off::RING_ROOT..off::RING_ROOT + 8],
            &hdr_arr[off::EXECUTION_ROOT..off::EXECUTION_ROOT + 8],
            &hdr_arr[off::BRIDGE_ROOT..off::BRIDGE_ROOT + 8]
        );
    }

    let (h_entry, r_entry, q_entry) = (prover.height(), prover.tree_root(), prover.ring_root());

    let result = catch_unwind(AssertUnwindSafe(|| {
        let hdr = Header::deserialize(hdr_arr);
        let pow_words = match hdr.pow_words() {
            Some(w) => w,
            None => {
                if dbg { eprintln!("[fold_prove rc2] hdr.pow_words()=None — a header Word-root (stateRoot@80 / mmr@128 / ringRoot@172 / executionRoot@220 / bridgeRoot@268) has a 4-byte LE limb group >= p (non-canonical). Check the node's root byte order."); }
                return None;
            }
        };

        // spec: def:pow
        let c24 = specie_prover::poseidon2_w24::Consts24::frozen();
        let recomputed_hashpow = hdr.pow_hash(&c24)?;
        let target = match specie_prover::header::target_from_nbits(hdr.n_bits) {
            Some(t) => t,
            None => {
                if dbg { eprintln!("[fold_prove rc5] target_from_nbits(nBits={:#010x})=None — non-canonical difficulty (sign bit/overflow); header is circuit-unprovable.", hdr.n_bits); }
                return Some(Err(5));
            }
        };
        if !specie_prover::header::meets_target(&recomputed_hashpow, &target) {
            if dbg {
                let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
                let pd = hdr.pow_digest(&c24).map(|d| specie_prover::header::pow_digest_bytes(&d));
                eprintln!(
                    "[fold_prove rc5] hashPow > target (PROVER-INTERNAL check; nBits={:#010x}, regtest target≈2^255 ⇒ ~50% random).\n  \
                     prover hashPow ={}\n  prover pow_digest={}\n  passed_header  ={}\n  \
                     ⇒ node lane: (1) does passed_header byte-equal the mined header you ran PowHash over? (2) does your C++ PowDigest of THESE bytes equal prover pow_digest? One of them will differ — that names the bug.",
                    hdr.n_bits, hex(&recomputed_hashpow), pd.as_ref().map(|b| hex(b)).unwrap_or_else(|| "<non-canonical>".into()), hex(hdr_arr)
                );
            }
            return Some(Err(5));
        }

        let r_old = prover.tree_root();

        let groot_arr: &[u8; ROOT_LEN] = unsafe { &*(r_genesis48 as *const [u8; ROOT_LEN]) };
        let gid_arr: &[u8; 32] = unsafe { &*(genesis_id32 as *const [u8; 32]) };
        let genesis_root = match specie_prover::tx_wire::word_from_bytes_checked_12(groot_arr) {
            Some(g) => g,
            None => {
                if dbg { eprintln!("[fold_prove rc2] groot decode=None — a 4-byte LE limb group >= p (non-canonical). The ABI wants per-limb LE, byte-identical to header.stateRoot@80 (NOT display/%08x-per-limb order)."); }
                return None;
            }
        };

        if prev_len == 0 && genesis_root.to_vec() != r_old.to_vec() {
            if dbg { eprintln!("[fold_prove rc5] BASE entry weld: passed genesis_root != prover tip r_old.\n  genesis_root(arg)={genesis_root:?}\n  r_old(prover) ={r_old:?}\n  ⇒ the groot passed to the C-ABI is not the producer's seeded genesis state root."); }
            return Some(Err(5));
        }

        let prev_slice;
        let prev_proof = if prev_len == 0 {
            None
        } else {
            prev_slice = unsafe { core::slice::from_raw_parts(prev_agg, prev_len) };
            // Ordering is load-bearing: the prev decode and entry welds read only caller bytes and run before
            // `build_block_from_body` advances the held state, so a bad prev is refused on an unchanged tip.
            let p = prover.decode_aggregate(prev_slice).ok()?;
            // Shape before index. Everything below reads this vector at fixed offsets (R_latest
            // at 12, id_latest at 40, and the welds that follow); a DECODABLE but short vector would
            // make one of those an out-of-range index, i.e. a panic, which this entry can only map to
            // its halt-class rc 4 + poison. A malformed caller blob would then read as a chain halt. The
            // length check makes it what it is: malformed INPUT, rc 2, on an unchanged tip.
            if p.public_inputs.len() < crate::fold_core::AGG_MIN_PIS {
                if dbg { eprintln!("[fold_prove rc2] prev aggregate decoded but carries {} public inputs, below the {} a well-shaped aggregate has — malformed prev, not a halt.", p.public_inputs.len(), crate::fold_core::AGG_MIN_PIS); }
                return None;
            }
            Some(p)
        };
        let genesis = if prev_len == 0 { Some((&genesis_root[..], gid_arr)) } else { None };

        if let Some(p) = &prev_proof {
            let prev_r_latest: Vec<KoalaBear> = (0..12).map(|i| p.public_inputs[12 + i]).collect();
            if prev_r_latest != r_old.to_vec() {
                if dbg { eprintln!("[fold_prove rc5] FOLD entry weld: prev aggregate's R_latest != prover tip r_old.\n  prev.R_latest={prev_r_latest:?}\n  r_old(prover)={:?}\n  ⇒ the prev aggregate does not thread onto the current tip (stale/wrong prev, or the running tree drifted).", r_old.to_vec()); }
                return Some(Err(5));
            }
        }

        let hp_groups = id_groups_kb(&hdr.hash_prev);
        let expected_prev: [KoalaBear; 16] = match &prev_proof {
            None => id_groups_kb(gid_arr),
            Some(p) => core::array::from_fn(|g| p.public_inputs[2 * 12 + 16 + g]),
        };
        if hp_groups != expected_prev {
            if dbg { eprintln!("[fold_prove rc5] hashPrev weld: header.hashPrev != expected {} id.\n  header.hashPrev={hp_groups:?}\n  expected       ={expected_prev:?}\n  ⇒ the header does not chain to the {} (wrong hashPrev byte order, or a stale/forked prev).", if prev_proof.is_none() { "genesis" } else { "prev tip" }, if prev_proof.is_none() { "genesis id" } else { "prev aggregate's id_latest" }); }
            return Some(Err(5));
        }

        let (block_wrap, ring_wrap) = match prover.build_block_from_body(hdr_arr, body_slice, load_class as usize) {
            Some(v) => v,
            None => {
                if dbg { eprintln!("[fold_prove rc2] build_block_from_body=None — producer body parse failed OR the body's signature-load does not fit class {load_class}. Body is tx_wire::serialize_producer_body (coinbase(s) + v2 txs); first bytes = {:02x?}", &body_slice[..body_slice.len().min(16)]); }
                return None;
            }
        };

        let r_new = prover.tree_root();
        let hdr_state_root: [KoalaBear; 12] = core::array::from_fn(|i| {
            let o = specie_prover::header::off::STATE_ROOT + i * 4;
            KoalaBear::from_canonical_u32(u32::from_le_bytes(hdr_arr[o..o + 4].try_into().unwrap()))
        });
        if hdr_state_root != r_new {
            if dbg { eprintln!("[fold_prove rc5] EXIT stateRoot weld: header.stateRoot != proven R′ (prover.tree_root after applying the block).\n  header.stateRoot={hdr_state_root:?}\n  proven R′      ={r_new:?}\n  ⇒ the node's post-block stateRoot diverges from the prover's (coinbase-model or state-machine gap)."); }
            return Some(Err(5));
        }
        let q_new = prover.ring_root();
        let hdr_ring_root: [KoalaBear; 12] = core::array::from_fn(|i| {
            let o = specie_prover::header::off::RING_ROOT + i * 4;
            KoalaBear::from_canonical_u32(u32::from_le_bytes(hdr_arr[o..o + 4].try_into().unwrap()))
        });
        if hdr_ring_root != q_new {
            if dbg { eprintln!("[fold_prove rc5] EXIT ringRoot weld: header.ringRoot != proven Q′ (prover.ring_root after applying the block).\n  header.ringRoot={hdr_ring_root:?}\n  proven Q′      ={q_new:?}\n  ⇒ the node's coinbase→ring Q′ diverges from the prover's (ring insert/maturation gap)."); }
            return Some(Err(5));
        }
        let op_digest: [KoalaBear; 12] = core::array::from_fn(|i| block_wrap.public_inputs[42 + i]);
        let hdr_exec_root: [KoalaBear; 12] = core::array::from_fn(|i| {
            let o = specie_prover::header::off::EXECUTION_ROOT + i * 4;
            KoalaBear::from_canonical_u32(u32::from_le_bytes(hdr_arr[o..o + 4].try_into().unwrap()))
        });
        if hdr_exec_root != op_digest {
            if dbg { eprintln!("[fold_prove rc5] EXIT executionRoot weld (tx-boundary): header.executionRoot != proven op_digest (the block's boundary-aware op-digest PI).\n  header.executionRoot={hdr_exec_root:?}\n  proven op_digest    ={op_digest:?}\n  ⇒ the node's executionRoot computation diverges from the prover's MD-fold op-digest (empty⇒ZERO12; leaf=h2_12([op_type,tx_index,0^10],right))."); }
            return Some(Err(5));
        }

        let proof = match prover.prove_step(prev_proof.as_ref(), &block_wrap, &ring_wrap, &pow_words, class_index, genesis) {
            Ok(p) => p,
            Err(e) => {
                if dbg { eprintln!("[fold_prove rc4] prove_step returned a typed Err (graceful, not a precondition): {e:?} — poisons the handle; restart the daemon (or reseed to genesis) and re-mine."); }
                return Some(Err(4));
            }
        };
        Some(Ok(encode_aggregate(&proof)))
    }));
    let state_advanced =
        prover.height() != h_entry || prover.tree_root() != r_entry || prover.ring_root() != q_entry;
    let encoded = match result {
        Ok(Some(Ok(bytes))) => bytes,
        Ok(Some(Err(rc))) => {
            if state_advanced {
                prover.poison();
            }
            return rc;
        }
        Ok(None) => {
            if state_advanced {
                prover.poison();
            }
            return 2;
        }
        Err(_) => {
            prover.poison();
            return 4;
        }
    };

    let cap = unsafe { *out_len };
    if encoded.len() > cap {
        unsafe { *out_len = encoded.len() };
        prover.hold_aggregate(encoded);
        return 6;
    }
    unsafe {
        core::ptr::copy_nonoverlapping(encoded.as_ptr(), out, encoded.len());
        *out_len = encoded.len();
    }
    let _ = prover.take_held_aggregate();
    0
}

/// Delivers, exactly once, an aggregate a prove call completed but could not write (rc 6).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_fold_take_last_aggregate(
    prover: *mut FoldProver,
    out: *mut u8,
    out_len: *mut usize,
) -> i32 {
    if prover.is_null() || out.is_null() || out_len.is_null() {
        return 2;
    }
    let prover = unsafe { &mut *prover };
    let held = prover.held_aggregate_len();
    if held == 0 {
        unsafe { *out_len = 0 };
        return 1;
    }
    let cap = unsafe { *out_len };
    if held > cap {
        unsafe { *out_len = held };
        return 6;
    }
    let bytes = match prover.take_held_aggregate() {
        Some(b) => b,
        None => { unsafe { *out_len = 0 }; return 1 }
    };
    unsafe {
        core::ptr::copy_nonoverlapping(bytes.as_ptr(), out, bytes.len());
        *out_len = bytes.len();
    }
    0
}

/// Stateless fold step from a node-supplied witness bundle; rc < 0 retry, rc > 0 halt.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn specie_fold_prove_bundle(
    prover: *mut FoldProver,
    prev_agg: *const u8,
    prev_len: usize,
    header: *const u8,
    body: *const u8,
    body_len: usize,
    bundle: *const u8,
    bundle_len: usize,
    load_class: u64,
    out: *mut u8,
    out_len: *mut usize,
) -> i32 {
    use crate::bundle::{decode_bundle, BundleDecodeError, STATE_DEPTH};
    use crate::fold_rc::{live_opcode_rc, FoldFailReason};

    let decode_rc = FoldFailReason::BundleDecode(BundleDecodeError::Truncated).signed_rc();
    if prover.is_null()
        || header.is_null()
        || body.is_null()
        || bundle.is_null()
        || out.is_null()
        || out_len.is_null()
        || body_len == 0
        || bundle_len == 0
        || (prev_len > 0 && prev_agg.is_null())
    {
        return decode_rc;
    }
    let prover = unsafe { &*prover };
    let hdr_arr: &[u8; HEADER_LEN] = unsafe { &*(header as *const [u8; HEADER_LEN]) };
    let body_slice = unsafe { core::slice::from_raw_parts(body, body_len) };
    let bundle_slice = unsafe { core::slice::from_raw_parts(bundle, bundle_len) };

    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<Vec<u8>, i32> {
        let prev_proof = if prev_len == 0 {
            None
        } else {
            let prev_slice = unsafe { core::slice::from_raw_parts(prev_agg, prev_len) };
            Some(prover.decode_aggregate(prev_slice).map_err(|_| decode_rc)?)
        };
        let wb = decode_bundle(bundle_slice, STATE_DEPTH as u8, prover.ring_depth() as u8)
            .map_err(|e| FoldFailReason::BundleDecode(e).signed_rc())?;
        match prover.fold_stateless(prev_proof.as_ref(), hdr_arr, body_slice, &wb, load_class as usize) {
            Ok(agg) => Ok(encode_aggregate(&agg)),
            Err(reason) => Err(reason.signed_rc()),
        }
    }));
    let encoded = match result {
        Ok(Ok(bytes)) => bytes,
        Ok(Err(rc)) => return rc,
        Err(_) => return FoldFailReason::ProveFailedDeterministic.signed_rc(),
    };

    let cap = unsafe { *out_len };
    if encoded.len() > cap {
        unsafe { *out_len = encoded.len() };
        return live_opcode_rc::OUTPUT_BUFFER_SMALL;
    }
    unsafe {
        core::ptr::copy_nonoverlapping(encoded.as_ptr(), out, encoded.len());
        *out_len = encoded.len();
    }
    0
}

/// State-independent accept screen for one batched release proof; returns the verdict code.
/// `network_id` is the signing-domain network (1 mainnet, 2 testnet, 3 regtest).
#[allow(clippy::too_many_arguments)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_accept_batch_release_stateless(
    network_id: u32,
    height: u64,
    releases_bytes: *const u8,
    releases_len: usize,
    proof_bytes: *const u8,
    proof_len: usize,
    vk_bytes: *const u8,
    vk_len: usize,
    param_words: *const u8,
    reg_vk_commit: *const u8,
    reg_burn_contract: *const u8,
    reg_anchor: *const u8,
) -> i32 {
    match catch_unwind(AssertUnwindSafe(|| {
        let Some(network) = specie_prover::signing_domain::Network::from_id(network_id) else {
            return -1;
        };
        if releases_bytes.is_null() || proof_bytes.is_null() || vk_bytes.is_null()
            || param_words.is_null() || reg_vk_commit.is_null() || reg_burn_contract.is_null() || reg_anchor.is_null()
            || releases_len < 4 || proof_len == 0 || vk_len == 0
        {
            return -1;
        }
        let word = |p: *const u8| -> Option<specie_prover::poseidon2_w24::Word12> {
            let a: &[u8; ROOT_LEN] = unsafe { &*(p as *const [u8; ROOT_LEN]) };
            specie_prover::tx_wire::word_from_bytes_checked_12(a)
        };
        let (Some(rc_vk), Some(rc_burn), Some(rc_anchor)) = (word(reg_vk_commit), word(reg_burn_contract), word(reg_anchor))
        else { return -2 };
        let pw_bytes = unsafe { &*(param_words as *const [u8; specie_prover::tx_wire::pw::COUNT * ROOT_LEN]) };
        let Some(params) = parse_release_param_words(pw_bytes) else { return -2 };

        let rb = unsafe { core::slice::from_raw_parts(releases_bytes, releases_len) };
        let n_rel = u32::from_le_bytes([rb[0], rb[1], rb[2], rb[3]]) as usize;
        const REC_LEN: usize = 48 + 8 + 48 + 48 + 4;
        if n_rel == 0 || n_rel > specie_prover::registry_w24::MAX_BRIDGE_PROOFS as usize {
            return crate::screen::ReleaseScreenVerdict::Malformed.code() as i32;
        }
        if rb.len() != 4 + n_rel * REC_LEN {
            return crate::screen::ReleaseScreenVerdict::Malformed.code() as i32;
        }
        let mut releases = Vec::with_capacity(n_rel);
        for k in 0..n_rel {
            let off = 4 + k * REC_LEN;
            let Some(chain_id) = specie_prover::tx_wire::word_from_bytes_checked_12(rb[off..off + 48].try_into().unwrap()) else { return -2 };
            let gross = u64::from_le_bytes(rb[off + 48..off + 56].try_into().unwrap());
            let Some(dest) = specie_prover::tx_wire::word_from_bytes_checked_12(rb[off + 56..off + 104].try_into().unwrap()) else { return -2 };
            let Some(nf) = specie_prover::tx_wire::word_from_bytes_checked_12(rb[off + 104..off + 152].try_into().unwrap()) else { return -2 };
            let idx = u32::from_le_bytes(rb[off + 152..off + 156].try_into().unwrap());
            releases.push(specie_prover::tx_wire::WireReleaseGross { chain_id, gross, dest, nf, idx });
        }
        let witness = specie_prover::tx_wire::WireBatchWitness {
            b_cnt: n_rel as u32,
            proof_bytes: unsafe { core::slice::from_raw_parts(proof_bytes, proof_len) }.to_vec(),
            vk_bytes: unsafe { core::slice::from_raw_parts(vk_bytes, vk_len) }.to_vec(),
            param_words: params,
        };
        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        let common = crate::pipeline::canonical_batch_burn_common();
        crate::screen::accept_batch_release_stateless(&c, &common, network, height, &releases, &witness, &rc_vk, &rc_burn, &rc_anchor).code() as i32
    })) {
        Ok(rc) => rc,
        // A caught panic is a local verifier fault (negative), never a positive submitter-fault reject.
        Err(_) => -3,
    }
}

/// Sets the process-wide fold FRI mode once (0 production, 1 dev), overriding the environment.
/// Returns 0 on success (newly set or already equal), or 1 if a conflicting mode was already frozen.
#[unsafe(no_mangle)]
pub extern "C" fn specie_fold_set_fri_mode(fri_mode: u32) -> i32 {
    match crate::config::set_fri_mode(fri_mode) {
        Ok(()) => 0,
        Err(_) => 1,
    }
}

/// Returns the FRI mode the release accept screen uses (0 production, 1 dev).
#[unsafe(no_mangle)]
pub extern "C" fn specie_fold_active_fri_mode() -> u32 {
    crate::config::active_fri_mode()
}

/// Computes the active release verifier profile pin from circuit-built batch-burn verifier data
/// (never from release-common.bin via include_bytes! and without proving a dummy burn wrap):
/// the 32-byte SHA-256 of the serialized common data and the 8 canonical u32 elements of D_release.
/// Returns 0 on success, 1 on null output pointers, 2 on derivation or serialization error.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_fold_release_profile_pin(
    out_common_sha256: *mut u8,
    out_d_release_u32: *mut u32,
) -> i32 {
    if out_common_sha256.is_null() || out_d_release_u32.is_null() {
        return 1;
    }
    let res = catch_unwind(AssertUnwindSafe(|| -> Result<([u8; 32], [u32; 8]), i32> {
        use sha2::{Digest, Sha256};
        let common = crate::pipeline::build_canonical_batch_burn_common();
        let bytes = common.to_bytes(&SpecieGateSerializer).map_err(|_| 2)?;
        let digest: [u8; 32] = Sha256::digest(&bytes).into();
        let d_rel = crate::pipeline::batch_release_preproc_commitment().map(|x| x.as_canonical_u32());
        Ok((digest, d_rel))
    }));
    match res {
        Ok(Ok((digest, d_rel))) => {
            unsafe {
                core::ptr::copy_nonoverlapping(digest.as_ptr(), out_common_sha256, 32);
                core::ptr::copy_nonoverlapping(d_rel.as_ptr(), out_d_release_u32, 8);
            }
            0
        }
        Ok(Err(rc)) => rc,
        Err(_) => 2,
    }
}

#[cfg(all(test, feature = "history"))]
mod history_receipt_abi_tests {
    use super::{verify_history_receipt_against_pis, KoalaBear};
    use crate::canonicity::{HIST_OFF_CLASSED, NET_LIMBS};
    use p3_field::{AbstractField, PrimeField32};
    use specie_prover::header::{Header, HEADER_LEN};
    use specie_prover::history_w24::{Frontier, HIST_PEAKS};
    use specie_prover::poseidon2_w24::Consts24;
    use specie_prover::signing_domain::Network;

    #[test]
    fn receipt_pis_rejects_overflow_short_and_noncanonical_claim_header() {
        let net = Network::Regtest;
        let base_hdr_bytes = [0u8; HEADER_LEN];
        let c24 = Consts24::frozen();
        let base_hdr = Header::deserialize(&base_hdr_bytes);
        let base_id = base_hdr.pow_hash(&c24).unwrap();
        let frontier = Frontier::genesis(&c24, &base_id);

        let mut pis = vec![KoalaBear::zero(); HIST_OFF_CLASSED + 12 + 12 * HIST_PEAKS];
        let net_id = net.network_id();
        pis[HIST_OFF_CLASSED - NET_LIMBS] = KoalaBear::from_canonical_u32(net_id & 0xffff);
        pis[HIST_OFF_CLASSED - NET_LIMBS + 1] = KoalaBear::from_canonical_u32(net_id >> 16);
        for s in 0..HIST_PEAKS {
            for i in 0..12 {
                pis[HIST_OFF_CLASSED + 12 + s * 12 + i] =
                    KoalaBear::from_canonical_u32(frontier.peaks[s][i].as_canonical_u32());
            }
        }

        // Control: valid header at height 0 verifies.
        assert_eq!(
            verify_history_receipt_against_pis(&pis, HIST_OFF_CLASSED, net, 0, &base_hdr_bytes, &[]),
            Ok(base_id)
        );
        // Overflowing hist_off must return Err(5), not panic.
        assert_eq!(
            verify_history_receipt_against_pis(&pis, usize::MAX, net, 0, &base_hdr_bytes, &[]),
            Err(5)
        );
        // Short pis must return Err(5), not panic.
        assert_eq!(
            verify_history_receipt_against_pis(&pis[..HIST_OFF_CLASSED + 12], HIST_OFF_CLASSED, net, 0, &base_hdr_bytes, &[]),
            Err(5)
        );
        // Non-canonical root limb in claim_header must fail explicitly with rc 8, not rc 9 (PeakMismatch).
        let mut bad_hdr = base_hdr.clone();
        bad_hdr.state_root[0..4].copy_from_slice(&specie_prover::tx_wire::P.to_le_bytes());
        let bad_bytes = bad_hdr.serialize();
        assert_eq!(
            verify_history_receipt_against_pis(&pis, HIST_OFF_CLASSED, net, 0, &bad_bytes, &[]),
            Err(8)
        );
    }
}

#[cfg(test)]
mod release_abi_tests {
    use super::specie_accept_batch_release_stateless;

    #[test]
    fn zero_registration_words_return_reject_not_abort_in_debug_profile() {
        let mut rel = vec![0u8; 4 + 156];
        rel[0..4].copy_from_slice(&1u32.to_le_bytes());
        rel[4 + 48..4 + 56].copy_from_slice(&100_000u64.to_le_bytes());
        let proof = [0xABu8; 16];
        let vk = [0xCDu8; 16];
        let params = [0u8; specie_prover::tx_wire::pw::COUNT * 48];
        let mut nonzero = [0u8; 48];
        nonzero[0] = 1;
        let zero = [0u8; 48];

        for (vk_c, burn_c, anc) in [(&zero, &nonzero, &nonzero), (&nonzero, &zero, &nonzero), (&nonzero, &nonzero, &zero)] {
            let rc = unsafe {
                specie_accept_batch_release_stateless(
                    3,
                    specie_prover::state_machine::AGG_LAG + 2,
                    rel.as_ptr(),
                    rel.len(),
                    proof.as_ptr(),
                    proof.len(),
                    vk.as_ptr(),
                    vk.len(),
                    params.as_ptr(),
                    vk_c.as_ptr(),
                    burn_c.as_ptr(),
                    anc.as_ptr(),
                )
            };
            assert!(rc > 0, "zero registration word must yield deterministic positive reject, not abort or {rc}");
        }
    }
}
