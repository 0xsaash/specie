//! Verus verification of the C-ABI verifier boundary in
//! `prover/fold/specie-fold/src/{encoding.rs, abi.rs}`.
//!
//! Proves under `verus --no-cheating`:
//!   1. `decode_aggregate_envelope` (`decode_aggregate` in `encoding.rs`): panic-freedom, exact
//!      rejection precedence (`TooLarge` > `BadMagic` > `BadVersion`), and exact payload
//!      `bytes[5..]`.
//!   2. `parse_release_param_words` (`parse_release_param_words` in `abi.rs`): panic-freedom on
//!      240-byte buffers and strict canonicality (`< P`) across all 5 words / 60 limbs (including
//!      the 5th config word).
//!   3. `parse_release_batch_buffer` (`specie_accept_batch_release_stateless` in `abi.rs`):
//!      panic-freedom, exact count (`1..=32`) and exact buffer length (`4 + n_rel * 156`), zero
//!      integer overflow, and canonical Word checking on every item's `chain_id`, `dest`, and `nf`.
//!   4. `check_aggregate_pi_bindings` (`verify_aggregate_impl` in `abi.rs`): disjoint, in-bounds
//!      PI layout across all 8 consensus fields (`R_initial`, `R_latest`, `id_initial`,
//!      `id_latest`, `cum_work`, `height`, `network_id`, `history_anchor`) and fail-closed iff
//!      verdict (recording the `pis.len() == num_public_inputs` precondition in
//!      `verify_aggregate_impl`).
//!   5. `check_history_receipt_pi_bounds` (`verify_history_receipt_against_pis` in `abi.rs`):
//!      proves all network, height (`72`), and 24-peak (`288` limb) accesses are in-bounds
//!      whenever `2 <= hist_off <= usize::MAX - 300`.
//!
//! Run via `formal/verus/fold_abi/verify.sh`, which mechanically pins constants and layout formulas
//! against `prover/fold/specie-fold/src/{encoding.rs, canonicity.rs, abi.rs}` and kills 5 mutants.

use vstd::prelude::*;

verus! {

pub const P: u32 = 0x7F00_0001;
pub const ROOT_LEN: usize = 48;
pub const PW_COUNT: usize = 5;
pub const MAX_BRIDGE_PROOFS: usize = 32;
pub const REC_LEN: usize = 156; // 48 + 8 + 48 + 48 + 4

// Aggregate envelope constants (`encoding.rs`).
pub const MAX_AGG_SIZE: usize = 524_288;
pub const AGG_HEADER_LEN: usize = 5;
pub const AGG_VERSION: u8 = 1;

// Aggregate public-input layout constants (`abi.rs`, `canonicity.rs`, `history_w24.rs`).
pub const RW: usize = 12;
pub const GW: usize = 16;
pub const MIN_BASE_PIS: usize = 2 * RW + 3 * GW + 1; // 73
pub const NET_OFF_CLASSED: usize = 2 * 12 + 2 * 16 + 16 + 1 + 2 * 12 + 4 * 12 + 4; // 149
pub const NET_LIMBS: usize = 2;
pub const HIST_OFF_CLASSED: usize = NET_OFF_CLASSED + NET_LIMBS; // 151
pub const HIST_PEAKS: usize = 24;
pub const HIST_SLOTS: usize = 12 + 12 * HIST_PEAKS; // 300
pub const DESIGNATED_AGG_PIS: usize = 587;

pub type Word12 = [u32; 12];

pub open spec fn u32_from_le_spec(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24)
}

pub open spec fn word_limb_from_bytes(b: Seq<u8>, off: int, i: int) -> u32
    recommends 0 <= off && off + 48 <= b.len() && 0 <= i < 12,
{
    u32_from_le_spec(b[off + i * 4], b[off + i * 4 + 1], b[off + i * 4 + 2], b[off + i * 4 + 3])
}

pub open spec fn is_canonical_word(w: Word12) -> bool {
    forall|i: int| 0 <= i < 12 ==> w[i] < P
}

pub open spec fn bytes_at_canonical_word(b: Seq<u8>, off: int) -> bool
    recommends 0 <= off && off + 48 <= b.len(),
{
    forall|i: int| 0 <= i < 12 ==> #[trigger] word_limb_from_bytes(b, off, i) < P
}

pub fn read_u32_le(b: &[u8], off: usize) -> (r: u32)
    requires
        off + 4 <= b.len(),
    ensures
        r == u32_from_le_spec(b[off as int], b[off + 1], b[off + 2], b[off + 3]),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

pub fn read_u64_le(b: &[u8], off: usize) -> (r: u64)
    requires
        off + 8 <= b.len(),
{
    (b[off] as u64)
        | ((b[off + 1] as u64) << 8)
        | ((b[off + 2] as u64) << 16)
        | ((b[off + 3] as u64) << 24)
        | ((b[off + 4] as u64) << 32)
        | ((b[off + 5] as u64) << 40)
        | ((b[off + 6] as u64) << 48)
        | ((b[off + 7] as u64) << 56)
}

pub fn parse_word12_at(b: &[u8], off: usize) -> (r: Option<Word12>)
    requires
        off + ROOT_LEN <= b.len(),
    ensures
        match r {
            Some(w) => {
                &&& bytes_at_canonical_word(b@, off as int)
                &&& is_canonical_word(w)
                &&& forall|i: int| 0 <= i < 12 ==> w[i] == #[trigger] word_limb_from_bytes(b@, off as int, i)
            }
            None => !bytes_at_canonical_word(b@, off as int),
        },
{
    let mut w: [u32; 12] = [0u32; 12];
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            off + ROOT_LEN <= b.len(),
            forall|j: int| 0 <= j < i ==> {
                &&& w[j] == #[trigger] word_limb_from_bytes(b@, off as int, j)
                &&& w[j] < P
            },
        decreases 12 - i,
    {
        let v = read_u32_le(b, off + i * 4);
        assert(v == word_limb_from_bytes(b@, off as int, i as int));
        if v >= P {
            return None;
        }
        let ghost prev = w;
        w[i] = v;
        proof {
            assert forall|j: int| 0 <= j < (i + 1) as int implies {
                &&& w[j] == #[trigger] word_limb_from_bytes(b@, off as int, j)
                &&& w[j] < P
            } by {
                if j < i as int {
                    assert(w[j] == prev[j]);
                }
            };
        }
        i = i + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < 12 implies w[j] < P by {
            assert(w[j] == word_limb_from_bytes(b@, off as int, j));
        };
    }
    Some(w)
}

// =========================================================================
// 1. Aggregate envelope pre-parse (`decode_aggregate` in `encoding.rs`)
// =========================================================================

#[derive(PartialEq, Eq)]
pub enum AggDecodeError {
    BadMagic,
    BadVersion,
    TooLarge,
}

pub open spec fn has_agg_magic(bytes: Seq<u8>) -> bool {
    bytes.len() >= AGG_HEADER_LEN
        && bytes[0] == 0x53u8 // 'S'
        && bytes[1] == 0x41u8 // 'A'
        && bytes[2] == 0x47u8 // 'G'
        && bytes[3] == 0x47u8 // 'G'
}

pub fn decode_aggregate_envelope<'a>(bytes: &'a [u8]) -> (res: Result<&'a [u8], AggDecodeError>)
    ensures
        match res {
            Ok(body) => {
                &&& bytes.len() <= MAX_AGG_SIZE
                &&& has_agg_magic(bytes@)
                &&& bytes[AGG_HEADER_LEN - 1] == AGG_VERSION
                &&& body@ == bytes@.subrange(AGG_HEADER_LEN as int, bytes.len() as int)
            }
            Err(AggDecodeError::TooLarge) => bytes.len() > MAX_AGG_SIZE,
            Err(AggDecodeError::BadMagic) => bytes.len() <= MAX_AGG_SIZE && !has_agg_magic(bytes@),
            Err(AggDecodeError::BadVersion) => {
                &&& bytes.len() <= MAX_AGG_SIZE
                &&& has_agg_magic(bytes@)
                &&& bytes[AGG_HEADER_LEN - 1] != AGG_VERSION
            }
        },
{
    if bytes.len() > MAX_AGG_SIZE {
        return Err(AggDecodeError::TooLarge);
    }
    if bytes.len() < AGG_HEADER_LEN
        || bytes[0] != 0x53u8
        || bytes[1] != 0x41u8
        || bytes[2] != 0x47u8
        || bytes[3] != 0x47u8
    {
        return Err(AggDecodeError::BadMagic);
    }
    if bytes[AGG_HEADER_LEN - 1] != AGG_VERSION {
        return Err(AggDecodeError::BadVersion);
    }
    Ok(vstd::slice::slice_subrange(bytes, AGG_HEADER_LEN, bytes.len()))
}

// =========================================================================
// 2. Five-word release parameter parser (`parse_release_param_words` in `abi.rs`)
// =========================================================================

pub open spec fn param_word_canonical(b: Seq<u8>, k: int) -> bool
    recommends 0 <= k < 5 && b.len() >= 240,
{
    bytes_at_canonical_word(b, k * 48)
}

pub open spec fn rel_item_canonical(b: Seq<u8>, k: int) -> bool
    recommends 0 <= k && 4 + (k + 1) * REC_LEN <= b.len(),
{
    &&& bytes_at_canonical_word(b, 4 + k * REC_LEN)
    &&& bytes_at_canonical_word(b, 4 + k * REC_LEN + 56)
    &&& bytes_at_canonical_word(b, 4 + k * REC_LEN + 104)
}

pub fn parse_release_param_words(bytes: &[u8; 240]) -> (res: Option<[Word12; 5]>)
    ensures
        match res {
            Some(params) => {
                &&& forall|k: int| 0 <= k < 5 ==> #[trigger] param_word_canonical(bytes@, k)
                &&& forall|k: int| 0 <= k < 5 ==> is_canonical_word(params[k])
            }
            None => exists|k: int| 0 <= k < 5 && !#[trigger] param_word_canonical(bytes@, k),
        },
{
    let mut params: [Word12; 5] = [[0u32; 12]; 5];
    let mut i: usize = 0;
    while i < PW_COUNT
        invariant
            0 <= i <= PW_COUNT,
            forall|k: int| 0 <= k < i ==> {
                &&& #[trigger] param_word_canonical(bytes@, k)
                &&& is_canonical_word(params[k])
            },
        decreases PW_COUNT - i,
    {
        let w = match parse_word12_at(bytes, i * ROOT_LEN) {
            Some(w) => w,
            None => {
                assert(0 <= i < 5 && !param_word_canonical(bytes@, i as int));
                return None;
            }
        };
        let ghost prev = params;
        params[i] = w;
        proof {
            assert forall|k: int| 0 <= k < (i + 1) as int implies {
                &&& #[trigger] param_word_canonical(bytes@, k)
                &&& is_canonical_word(params[k])
            } by {
                if k < i as int {
                    assert(params[k] == prev[k]);
                }
            };
        }
        i = i + 1;
    }
    proof {
        assert forall|k: int| 0 <= k < 5 implies is_canonical_word(params[k]) by {
            assert(param_word_canonical(bytes@, k));
        };
    }
    Some(params)
}

// =========================================================================
// 3. Stateless batch release buffer parser (`specie_accept_batch_release_stateless` in `abi.rs`)
// =========================================================================

pub struct WireReleaseGross {
    pub chain_id: Word12,
    pub gross: u64,
    pub dest: Word12,
    pub nf: Word12,
    pub idx: u32,
}

#[derive(PartialEq, Eq)]
pub enum ReleaseBufErr {
    Malformed,
    NonCanonical,
}

pub fn parse_release_batch_buffer(rb: &[u8]) -> (res: Result<Vec<WireReleaseGross>, ReleaseBufErr>)
    requires
        rb.len() >= 4,
    ensures
        match res {
            Ok(rels) => {
                &&& 1 <= rels.len() <= MAX_BRIDGE_PROOFS
                &&& rb.len() == 4 + rels.len() * REC_LEN
                &&& forall|k: int| 0 <= k < rels.len() ==> {
                    &&& is_canonical_word(#[trigger] rels[k].chain_id)
                    &&& is_canonical_word(rels[k].dest)
                    &&& is_canonical_word(rels[k].nf)
                }
                &&& forall|k: int| 0 <= k < rels.len() ==> #[trigger] rel_item_canonical(rb@, k)
            }
            Err(ReleaseBufErr::Malformed) => {
                let n = u32_from_le_spec(rb[0], rb[1], rb[2], rb[3]) as usize;
                n == 0 || n > MAX_BRIDGE_PROOFS || rb.len() != 4 + n * REC_LEN
            }
            Err(ReleaseBufErr::NonCanonical) => {
                let n = u32_from_le_spec(rb[0], rb[1], rb[2], rb[3]) as usize;
                1 <= n <= MAX_BRIDGE_PROOFS
                    && rb.len() == 4 + n * REC_LEN
                    && exists|k: int| 0 <= k < n && !#[trigger] rel_item_canonical(rb@, k)
            }
        },
{
    let n_rel = read_u32_le(rb, 0) as usize;
    if n_rel == 0 || n_rel > MAX_BRIDGE_PROOFS {
        return Err(ReleaseBufErr::Malformed);
    }
    if rb.len() != 4 + n_rel * REC_LEN {
        return Err(ReleaseBufErr::Malformed);
    }
    let mut releases: Vec<WireReleaseGross> = Vec::with_capacity(n_rel);
    let mut k: usize = 0;
    while k < n_rel
        invariant
            0 <= k <= n_rel,
            1 <= n_rel <= MAX_BRIDGE_PROOFS,
            n_rel == u32_from_le_spec(rb[0], rb[1], rb[2], rb[3]) as usize,
            rb.len() == 4 + n_rel * REC_LEN,
            releases.len() == k,
            forall|j: int| 0 <= j < k ==> {
                &&& is_canonical_word(#[trigger] releases[j].chain_id)
                &&& is_canonical_word(releases[j].dest)
                &&& is_canonical_word(releases[j].nf)
            },
            forall|j: int| 0 <= j < k ==> #[trigger] rel_item_canonical(rb@, j),
        decreases n_rel - k,
    {
        let off = 4 + k * REC_LEN;
        let chain_id = match parse_word12_at(rb, off) {
            Some(w) => w,
            None => {
                assert(0 <= k < n_rel && !rel_item_canonical(rb@, k as int));
                return Err(ReleaseBufErr::NonCanonical);
            }
        };
        let gross = read_u64_le(rb, off + 48);
        let dest = match parse_word12_at(rb, off + 56) {
            Some(w) => w,
            None => {
                assert(0 <= k < n_rel && !rel_item_canonical(rb@, k as int));
                return Err(ReleaseBufErr::NonCanonical);
            }
        };
        let nf = match parse_word12_at(rb, off + 104) {
            Some(w) => w,
            None => {
                assert(0 <= k < n_rel && !rel_item_canonical(rb@, k as int));
                return Err(ReleaseBufErr::NonCanonical);
            }
        };
        let idx = read_u32_le(rb, off + 152);
        releases.push(WireReleaseGross { chain_id, gross, dest, nf, idx });
        k = k + 1;
    }
    Ok(releases)
}

// =========================================================================
// 4. Aggregate public-input binding checks (`verify_aggregate_impl` in `abi.rs`)
// =========================================================================

pub open spec fn slice_eq_u32(pis: Seq<u32>, off: int, want: Seq<u32>) -> bool
    recommends 0 <= off && off + want.len() <= pis.len(),
{
    forall|i: int| 0 <= i < want.len() ==> pis[off + i] == want[i]
}

pub fn eq_range_u32(pis: &[u32], off: usize, want: &[u32]) -> (ok: bool)
    requires
        off + want.len() <= pis.len(),
    ensures
        ok <==> slice_eq_u32(pis@, off as int, want@),
{
    let mut i: usize = 0;
    while i < want.len()
        invariant
            0 <= i <= want.len(),
            off + want.len() <= pis.len(),
            forall|j: int| 0 <= j < i ==> pis[off + j] == want[j],
        decreases want.len() - i,
    {
        if pis[off + i] != want[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Verified mirror of `verify_aggregate_impl` in `abi.rs`: verifies that every PI binding check is
/// in-bounds and fail-closed (`Ok(())` iff all 8 consensus bindings hold).
/// Precondition `pis.len() == num_public_inputs` makes explicit the plonky2 invariant relied on by
/// `verify_aggregate_impl` (which checks `vk.common.num_public_inputs` before indexing `pis`).
pub fn check_aggregate_pi_bindings(
    pis: &[u32],
    num_public_inputs: usize,
    groot: &[u32; 12],
    hdr_state_root: &[u32; 12],
    gid: &[u32; 16],
    hdr_id: &[u32; 16],
    cum_le: &[u32; 16],
    height: u64,
    network_id: u32,
    hist_anchor: &[u32; 12],
) -> (res: Result<(), i32>)
    requires
        pis.len() == num_public_inputs,
    ensures
        match res {
            Ok(()) => {
                &&& pis.len() >= HIST_OFF_CLASSED + HIST_SLOTS
                &&& slice_eq_u32(pis@, 0, groot@)
                &&& slice_eq_u32(pis@, RW as int, hdr_state_root@)
                &&& slice_eq_u32(pis@, (2 * RW) as int, gid@)
                &&& slice_eq_u32(pis@, (2 * RW + GW) as int, hdr_id@)
                &&& slice_eq_u32(pis@, (2 * RW + 2 * GW) as int, cum_le@)
                &&& pis[(2 * RW + 3 * GW) as int] as u64 == height
                &&& pis[NET_OFF_CLASSED as int] == (network_id & 0xffff)
                &&& pis[(NET_OFF_CLASSED + 1) as int] == (network_id >> 16)
                &&& slice_eq_u32(pis@, HIST_OFF_CLASSED as int, hist_anchor@)
            }
            Err(rc) => {
                &&& rc == 5
                &&& !(
                    pis.len() >= HIST_OFF_CLASSED + HIST_SLOTS
                    && slice_eq_u32(pis@, 0, groot@)
                    && slice_eq_u32(pis@, RW as int, hdr_state_root@)
                    && slice_eq_u32(pis@, (2 * RW) as int, gid@)
                    && slice_eq_u32(pis@, (2 * RW + GW) as int, hdr_id@)
                    && slice_eq_u32(pis@, (2 * RW + 2 * GW) as int, cum_le@)
                    && pis[(2 * RW + 3 * GW) as int] as u64 == height
                    && pis[NET_OFF_CLASSED as int] == (network_id & 0xffff)
                    && pis[(NET_OFF_CLASSED + 1) as int] == (network_id >> 16)
                    && slice_eq_u32(pis@, HIST_OFF_CLASSED as int, hist_anchor@)
                )
            }
        },
{
    if pis.len() < MIN_BASE_PIS {
        return Err(5);
    }
    if !eq_range_u32(pis, 0, groot) {
        return Err(5);
    }
    if !eq_range_u32(pis, RW, hdr_state_root) {
        return Err(5);
    }
    if !eq_range_u32(pis, 2 * RW, gid) {
        return Err(5);
    }
    if !eq_range_u32(pis, 2 * RW + GW, hdr_id) {
        return Err(5);
    }
    if !eq_range_u32(pis, 2 * RW + 2 * GW, cum_le) {
        return Err(5);
    }
    if (pis[2 * RW + 3 * GW] as u64) != height {
        return Err(5);
    }
    if num_public_inputs < NET_OFF_CLASSED + NET_LIMBS {
        return Err(5);
    }
    let want_lo = network_id & 0xffff;
    let want_hi = network_id >> 16;
    if pis[NET_OFF_CLASSED] != want_lo || pis[NET_OFF_CLASSED + 1] != want_hi {
        return Err(5);
    }
    if num_public_inputs < HIST_OFF_CLASSED + HIST_SLOTS {
        return Err(5);
    }
    if !eq_range_u32(pis, HIST_OFF_CLASSED, hist_anchor) {
        return Err(5);
    }
    Ok(())
}

/// Layout sanity theorem: all 8 PI regions are strictly disjoint and fit within
/// the 587-PI designated profile.
pub proof fn lemma_aggregate_pi_layout_disjoint()
    ensures
        MIN_BASE_PIS == 73,
        NET_OFF_CLASSED == 149,
        HIST_OFF_CLASSED == 151,
        HIST_SLOTS == 300,
        HIST_OFF_CLASSED + HIST_SLOTS == 451,
        HIST_OFF_CLASSED + HIST_SLOTS <= DESIGNATED_AGG_PIS,
        2 * RW + 3 * GW + 1 <= NET_OFF_CLASSED,
        NET_OFF_CLASSED + NET_LIMBS == HIST_OFF_CLASSED,
{
}

// =========================================================================
// 5. History-receipt PI bounds (`verify_history_receipt_against_pis` in `abi.rs`)
// =========================================================================

/// Proves that the length and network checks in `verify_history_receipt_against_pis` (`abi.rs`)
/// make all subsequent PI reads (network limbs, tip height at index 72, and all 24 * 12 peak
/// limbs) strictly in-bounds.
/// Explicitly records the overflow bound `hist_off <= usize::MAX - HIST_SLOTS`.
pub fn check_history_receipt_pi_extract(
    pis: &[u32],
    hist_off: usize,
    expect_net_id: u32,
) -> (res: Result<(u64, [[u32; 12]; 24]), i32>)
    requires
        hist_off <= usize::MAX - HIST_SLOTS,
    ensures
        match res {
            Ok((height, peaks)) => {
                &&& hist_off >= NET_LIMBS
                &&& pis.len() >= hist_off + HIST_SLOTS
                &&& pis[(hist_off - NET_LIMBS) as int] == (expect_net_id & 0xffff)
                &&& pis[(hist_off - NET_LIMBS + 1) as int] == (expect_net_id >> 16)
                &&& height == pis[(2 * RW + 3 * GW) as int] as u64
                &&& forall|s: int, i: int| 0 <= s < 24 && 0 <= i < 12 ==>
                    peaks[s][i] == pis[hist_off + 12 + s * 12 + i]
            }
            Err(rc) => rc == 5,
        },
{
    if pis.len() < hist_off + HIST_SLOTS {
        return Err(5);
    }
    if hist_off < NET_LIMBS {
        return Err(5);
    }
    let net_off = hist_off - NET_LIMBS;
    if pis[net_off] != (expect_net_id & 0xffff) || pis[net_off + 1] != (expect_net_id >> 16) {
        return Err(5);
    }
    let height = pis[2 * RW + 3 * GW] as u64;
    let mut peaks: [[u32; 12]; 24] = [[0u32; 12]; 24];
    let mut s: usize = 0;
    while s < HIST_PEAKS
        invariant
            0 <= s <= HIST_PEAKS,
            pis.len() >= hist_off + HIST_SLOTS,
            forall|p: int, j: int| 0 <= p < s && 0 <= j < 12 ==>
                peaks[p][j] == pis[hist_off + 12 + p * 12 + j],
        decreases HIST_PEAKS - s,
    {
        let mut word: [u32; 12] = [0u32; 12];
        let mut i: usize = 0;
        while i < 12
            invariant
                0 <= i <= 12,
                0 <= s < HIST_PEAKS,
                pis.len() >= hist_off + HIST_SLOTS,
                forall|j: int| 0 <= j < i ==> word[j] == pis[hist_off + 12 + s * 12 + j],
            decreases 12 - i,
        {
            let ghost prev_w = word;
            word[i] = pis[hist_off + 12 + s * 12 + i];
            proof {
                assert forall|j: int| 0 <= j < (i + 1) as int implies
                    word[j] == pis[hist_off + 12 + s * 12 + j] by {
                    if j < i as int { assert(word[j] == prev_w[j]); }
                };
            }
            i = i + 1;
        }
        let ghost prev_p = peaks;
        peaks[s] = word;
        proof {
            assert forall|p: int, j: int| 0 <= p < (s + 1) as int && 0 <= j < 12 implies
                peaks[p][j] == pis[hist_off + 12 + p * 12 + j] by {
                if p < s as int { assert(peaks[p] == prev_p[p]); }
            };
        }
        s = s + 1;
    }
    Ok((height, peaks))
}

} // verus!

fn main() {}
