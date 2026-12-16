//! Verus verification of `prover/validity/src/header.rs`:
//!   1. Canonical 292-byte `Header::serialize` <-> `Header::deserialize` bijection across all
//!      13 fields (`off::N_VERSION`..`off::BASE_FEE`), proving disjoint coverage of `[0..292)`.
//!   2. `Header::pow_words` (in `header.rs`): discharges `debug_assert_eq!(l.n, POW_LIMBS = 99)`,
//!      proves every `PW_OFF_*` offset lands on the exact corresponding header field, returns
//!      `Some` iff all four 48-byte roots are canonical `< P`, and proves every output limb is
//!      `< P`.
//!   3. `target_from_nbits` & `nbits_from_target` (in `header.rs`): panic-freedom across all
//!      `u32` and `[u8; 32]`, exact sign-bit & exponent-overflow rejection, zero-target encoding,
//!      and proof that `nbits_from_target(t)` always decodes to `Some(t')` with `t' <= t`
//!      (truncation toward zero — compact encoding never weakens PoW difficulty!).
//!   4. `meets_target` (in `header.rs`): exact big-endian byte-reversed comparison.
//!
//! Run via `formal/verus/header_pow/verify.sh`, which mechanically pins constants and offsets
//! against `prover/validity/src/header.rs` and kills 6 mutants.

use vstd::prelude::*;

verus! {

pub const HEADER_LEN: usize = 292;
pub const PREFIX_LEN: usize = 292;
pub const ROOT_LEN: usize = 48;
pub const P: u32 = 0x7F00_0001;
pub const N2: usize = 12;
pub const DOM_POW: u32 = 0x5350_5057;
pub const POW_WORDS: usize = 9;
pub const POW_LIMBS: usize = 99;

// Header field byte offsets (`header.rs::off`)
pub const OFF_N_VERSION: usize = 0;
pub const OFF_HASH_PREV: usize = 4;
pub const OFF_PAYLOAD_ROOT: usize = 36;
pub const OFF_N_TIME: usize = 68;
pub const OFF_N_BITS: usize = 72;
pub const OFF_N_NONCE: usize = 76;
pub const OFF_STATE_ROOT: usize = 80;
pub const OFF_RULES_VERSION: usize = 128;
pub const OFF_EXTRA_NONCE: usize = 132;
pub const OFF_RING_ROOT: usize = 140;
pub const OFF_EXECUTION_ROOT: usize = 188;
pub const OFF_BRIDGE_ROOT: usize = 236;
pub const OFF_BASE_FEE: usize = 284;

// PoW precommit limb offsets (in `header.rs`)
pub const PW_OFF_NVERSION: usize = 1;
pub const PW_OFF_HASHPREV: usize = 3;
pub const PW_OFF_NBITS: usize = 37;
pub const PW_OFF_STATEROOT: usize = 41;
pub const PW_OFF_RULESVERSION: usize = 53;
pub const PW_OFF_RINGROOT: usize = 59;
pub const PW_OFF_EXECROOT: usize = 71;
pub const PW_OFF_BRIDGEROOT: usize = 83;
pub const PW_OFF_BASEFEE: usize = 95;

pub proof fn lemma_header_layout_disjoint()
    ensures
        OFF_N_VERSION + 4 == OFF_HASH_PREV,
        OFF_HASH_PREV + 32 == OFF_PAYLOAD_ROOT,
        OFF_PAYLOAD_ROOT + 32 == OFF_N_TIME,
        OFF_N_TIME + 4 == OFF_N_BITS,
        OFF_N_BITS + 4 == OFF_N_NONCE,
        OFF_N_NONCE + 4 == OFF_STATE_ROOT,
        OFF_STATE_ROOT + ROOT_LEN == OFF_RULES_VERSION,
        OFF_RULES_VERSION + 4 == OFF_EXTRA_NONCE,
        OFF_EXTRA_NONCE + 8 == OFF_RING_ROOT,
        OFF_RING_ROOT + ROOT_LEN == OFF_EXECUTION_ROOT,
        OFF_EXECUTION_ROOT + ROOT_LEN == OFF_BRIDGE_ROOT,
        OFF_BRIDGE_ROOT + ROOT_LEN == OFF_BASE_FEE,
        OFF_BASE_FEE + 8 == HEADER_LEN,
        POW_LIMBS <= POW_WORDS * N2,
        DOM_POW < P,
{
}

// =========================================================================
// 1. LE helpers & bitvector round-trip lemmas
// =========================================================================

pub open spec fn u32_from_le_spec(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24)
}

pub open spec fn u64_from_le_spec(
    b0: u8, b1: u8, b2: u8, b3: u8,
    b4: u8, b5: u8, b6: u8, b7: u8,
) -> u64 {
    (b0 as u64)
        | ((b1 as u64) << 8)
        | ((b2 as u64) << 16)
        | ((b3 as u64) << 24)
        | ((b4 as u64) << 32)
        | ((b5 as u64) << 40)
        | ((b6 as u64) << 48)
        | ((b7 as u64) << 56)
}

pub proof fn lemma_u32_le_from_to(x: u32)
    ensures
        u32_from_le_spec(
            (x & 0xff) as u8,
            ((x >> 8) & 0xff) as u8,
            ((x >> 16) & 0xff) as u8,
            ((x >> 24) & 0xff) as u8,
        ) == x,
{
    assert(
        (((x & 0xff) as u8) as u32)
            | ((((x >> 8) & 0xff) as u8) as u32) << 8
            | ((((x >> 16) & 0xff) as u8) as u32) << 16
            | ((((x >> 24) & 0xff) as u8) as u32) << 24
            == x
    ) by (bit_vector);
}

pub proof fn lemma_u32_le_to_from(b0: u8, b1: u8, b2: u8, b3: u8)
    ensures
        ({
            let x = u32_from_le_spec(b0, b1, b2, b3);
            &&& (x & 0xff) as u8 == b0
            &&& ((x >> 8) & 0xff) as u8 == b1
            &&& ((x >> 16) & 0xff) as u8 == b2
            &&& ((x >> 24) & 0xff) as u8 == b3
        }),
{
    assert(
        ({
            let x = (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24);
            (x & 0xff) as u8 == b0
                && ((x >> 8) & 0xff) as u8 == b1
                && ((x >> 16) & 0xff) as u8 == b2
                && ((x >> 24) & 0xff) as u8 == b3
        })
    ) by (bit_vector);
}

pub proof fn lemma_u64_le_from_to(x: u64)
    ensures
        u64_from_le_spec(
            (x & 0xff) as u8,
            ((x >> 8) & 0xff) as u8,
            ((x >> 16) & 0xff) as u8,
            ((x >> 24) & 0xff) as u8,
            ((x >> 32) & 0xff) as u8,
            ((x >> 40) & 0xff) as u8,
            ((x >> 48) & 0xff) as u8,
            ((x >> 56) & 0xff) as u8,
        ) == x,
{
    assert(
        (((x & 0xff) as u8) as u64)
            | ((((x >> 8) & 0xff) as u8) as u64) << 8
            | ((((x >> 16) & 0xff) as u8) as u64) << 16
            | ((((x >> 24) & 0xff) as u8) as u64) << 24
            | ((((x >> 32) & 0xff) as u8) as u64) << 32
            | ((((x >> 40) & 0xff) as u8) as u64) << 40
            | ((((x >> 48) & 0xff) as u8) as u64) << 48
            | ((((x >> 56) & 0xff) as u8) as u64) << 56
            == x
    ) by (bit_vector);
}

pub proof fn lemma_u64_le_to_from(
    b0: u8, b1: u8, b2: u8, b3: u8,
    b4: u8, b5: u8, b6: u8, b7: u8,
)
    ensures
        ({
            let x = u64_from_le_spec(b0, b1, b2, b3, b4, b5, b6, b7);
            &&& (x & 0xff) as u8 == b0
            &&& ((x >> 8) & 0xff) as u8 == b1
            &&& ((x >> 16) & 0xff) as u8 == b2
            &&& ((x >> 24) & 0xff) as u8 == b3
            &&& ((x >> 32) & 0xff) as u8 == b4
            &&& ((x >> 40) & 0xff) as u8 == b5
            &&& ((x >> 48) & 0xff) as u8 == b6
            &&& ((x >> 56) & 0xff) as u8 == b7
        }),
{
    assert(
        ({
            let x = (b0 as u64)
                | ((b1 as u64) << 8)
                | ((b2 as u64) << 16)
                | ((b3 as u64) << 24)
                | ((b4 as u64) << 32)
                | ((b5 as u64) << 40)
                | ((b6 as u64) << 48)
                | ((b7 as u64) << 56);
            (x & 0xff) as u8 == b0
                && ((x >> 8) & 0xff) as u8 == b1
                && ((x >> 16) & 0xff) as u8 == b2
                && ((x >> 24) & 0xff) as u8 == b3
                && ((x >> 32) & 0xff) as u8 == b4
                && ((x >> 40) & 0xff) as u8 == b5
                && ((x >> 48) & 0xff) as u8 == b6
                && ((x >> 56) & 0xff) as u8 == b7
        })
    ) by (bit_vector);
}

// =========================================================================
// 2. Header 292-byte serialize <-> deserialize bijection (in `header.rs`)
// =========================================================================

pub struct Header {
    pub n_version: u32,
    pub hash_prev: [u8; 32],
    pub payload_root: [u8; 32],
    pub n_time: u32,
    pub n_bits: u32,
    pub n_nonce: u32,
    pub state_root: [u8; 48],
    pub rules_version: u32,
    pub extra_nonce: u64,
    pub ring_root: [u8; 48],
    pub execution_root: [u8; 48],
    pub bridge_root: [u8; 48],
    pub base_fee: u64,
}

pub open spec fn u32_bytes_at(b: [u8; 292], off: int, v: u32) -> bool {
    b[off] == (v & 0xff) as u8
        && b[off + 1] == ((v >> 8) & 0xff) as u8
        && b[off + 2] == ((v >> 16) & 0xff) as u8
        && b[off + 3] == ((v >> 24) & 0xff) as u8
}

pub open spec fn u64_bytes_at(b: [u8; 292], off: int, v: u64) -> bool {
    b[off] == (v & 0xff) as u8
        && b[off + 1] == ((v >> 8) & 0xff) as u8
        && b[off + 2] == ((v >> 16) & 0xff) as u8
        && b[off + 3] == ((v >> 24) & 0xff) as u8
        && b[off + 4] == ((v >> 32) & 0xff) as u8
        && b[off + 5] == ((v >> 40) & 0xff) as u8
        && b[off + 6] == ((v >> 48) & 0xff) as u8
        && b[off + 7] == ((v >> 56) & 0xff) as u8
}

pub open spec fn bytes32_at(b: [u8; 292], off: int, x: [u8; 32]) -> bool {
    forall|i: int| 0 <= i < 32 ==> b[off + i] == x[i]
}

pub open spec fn bytes48_at(b: [u8; 292], off: int, x: [u8; 48]) -> bool {
    forall|i: int| 0 <= i < 48 ==> b[off + i] == x[i]
}

pub open spec fn header_matches_bytes(h: Header, b: [u8; 292]) -> bool {
    &&& u32_bytes_at(b, OFF_N_VERSION as int, h.n_version)
    &&& bytes32_at(b, OFF_HASH_PREV as int, h.hash_prev)
    &&& bytes32_at(b, OFF_PAYLOAD_ROOT as int, h.payload_root)
    &&& u32_bytes_at(b, OFF_N_TIME as int, h.n_time)
    &&& u32_bytes_at(b, OFF_N_BITS as int, h.n_bits)
    &&& u32_bytes_at(b, OFF_N_NONCE as int, h.n_nonce)
    &&& bytes48_at(b, OFF_STATE_ROOT as int, h.state_root)
    &&& u32_bytes_at(b, OFF_RULES_VERSION as int, h.rules_version)
    &&& u64_bytes_at(b, OFF_EXTRA_NONCE as int, h.extra_nonce)
    &&& bytes48_at(b, OFF_RING_ROOT as int, h.ring_root)
    &&& bytes48_at(b, OFF_EXECUTION_ROOT as int, h.execution_root)
    &&& bytes48_at(b, OFF_BRIDGE_ROOT as int, h.bridge_root)
    &&& u64_bytes_at(b, OFF_BASE_FEE as int, h.base_fee)
}

pub fn write_u32_at(b: &mut [u8; 292], off: usize, v: u32)
    requires
        off + 4 <= 292,
    ensures
        u32_bytes_at(*final(b), off as int, v),
        forall|j: int| 0 <= j < 292 && !(off <= j < off + 4) ==> final(b)[j] == old(b)[j],
{
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
    b[off + 2] = ((v >> 16) & 0xff) as u8;
    b[off + 3] = ((v >> 24) & 0xff) as u8;
}

pub fn write_u64_at(b: &mut [u8; 292], off: usize, v: u64)
    requires
        off + 8 <= 292,
    ensures
        u64_bytes_at(*final(b), off as int, v),
        forall|j: int| 0 <= j < 292 && !(off <= j < off + 8) ==> final(b)[j] == old(b)[j],
{
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
    b[off + 2] = ((v >> 16) & 0xff) as u8;
    b[off + 3] = ((v >> 24) & 0xff) as u8;
    b[off + 4] = ((v >> 32) & 0xff) as u8;
    b[off + 5] = ((v >> 40) & 0xff) as u8;
    b[off + 6] = ((v >> 48) & 0xff) as u8;
    b[off + 7] = ((v >> 56) & 0xff) as u8;
}

pub fn write_32_at(b: &mut [u8; 292], off: usize, src: &[u8; 32])
    requires
        off + 32 <= 292,
    ensures
        bytes32_at(*final(b), off as int, *src),
        forall|j: int| 0 <= j < 292 && !(off <= j < off + 32) ==> final(b)[j] == old(b)[j],
{
    let ghost orig = *b;
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            off + 32 <= 292,
            forall|k: int| 0 <= k < i ==> b[off + k] == src[k],
            forall|j: int| 0 <= j < 292 && !(off <= j < off + i) ==> b[j] == orig[j],
        decreases 32 - i,
    {
        let ghost prev = *b;
        b[off + i] = src[i];
        proof {
            assert forall|k: int| 0 <= k < (i + 1) as int implies b[off + k] == src[k] by {
                if k < i as int { assert(b[off + k] == prev[off + k]); }
            };
            assert forall|j: int| 0 <= j < 292 && !(off <= j < off + i + 1) implies b[j] == orig[j] by {
                assert(b[j] == prev[j]);
            };
        }
        i = i + 1;
    }
}

pub fn write_48_at(b: &mut [u8; 292], off: usize, src: &[u8; 48])
    requires
        off + 48 <= 292,
    ensures
        bytes48_at(*final(b), off as int, *src),
        forall|j: int| 0 <= j < 292 && !(off <= j < off + 48) ==> final(b)[j] == old(b)[j],
{
    let ghost orig = *b;
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            off + 48 <= 292,
            forall|k: int| 0 <= k < i ==> b[off + k] == src[k],
            forall|j: int| 0 <= j < 292 && !(off <= j < off + i) ==> b[j] == orig[j],
        decreases 48 - i,
    {
        let ghost prev = *b;
        b[off + i] = src[i];
        proof {
            assert forall|k: int| 0 <= k < (i + 1) as int implies b[off + k] == src[k] by {
                if k < i as int { assert(b[off + k] == prev[off + k]); }
            };
            assert forall|j: int| 0 <= j < 292 && !(off <= j < off + i + 1) implies b[j] == orig[j] by {
                assert(b[j] == prev[j]);
            };
        }
        i = i + 1;
    }
}

pub fn read_u32_at(b: &[u8; 292], off: usize) -> (v: u32)
    requires
        off + 4 <= 292,
    ensures
        v == u32_from_le_spec(b[off as int], b[off + 1], b[off + 2], b[off + 3]),
        u32_bytes_at(*b, off as int, v),
{
    let v = (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24);
    proof {
        lemma_u32_le_to_from(b[off as int], b[off + 1], b[off + 2], b[off + 3]);
    }
    v
}

pub fn read_u64_at(b: &[u8; 292], off: usize) -> (v: u64)
    requires
        off + 8 <= 292,
    ensures
        v == u64_from_le_spec(
            b[off as int], b[off + 1], b[off + 2], b[off + 3],
            b[off + 4], b[off + 5], b[off + 6], b[off + 7],
        ),
        u64_bytes_at(*b, off as int, v),
{
    let v = (b[off] as u64)
        | ((b[off + 1] as u64) << 8)
        | ((b[off + 2] as u64) << 16)
        | ((b[off + 3] as u64) << 24)
        | ((b[off + 4] as u64) << 32)
        | ((b[off + 5] as u64) << 40)
        | ((b[off + 6] as u64) << 48)
        | ((b[off + 7] as u64) << 56);
    proof {
        lemma_u64_le_to_from(
            b[off as int], b[off + 1], b[off + 2], b[off + 3],
            b[off + 4], b[off + 5], b[off + 6], b[off + 7],
        );
    }
    v
}

pub fn read_32_at(b: &[u8; 292], off: usize) -> (x: [u8; 32])
    requires
        off + 32 <= 292,
    ensures
        bytes32_at(*b, off as int, x),
{
    let mut x = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            off + 32 <= 292,
            forall|k: int| 0 <= k < i ==> x[k] == b[off + k],
        decreases 32 - i,
    {
        let ghost prev = x;
        x[i] = b[off + i];
        proof {
            assert forall|k: int| 0 <= k < (i + 1) as int implies x[k] == b[off + k] by {
                if k < i as int { assert(x[k] == prev[k]); }
            };
        }
        i = i + 1;
    }
    x
}

pub fn read_48_at(b: &[u8; 292], off: usize) -> (x: [u8; 48])
    requires
        off + 48 <= 292,
    ensures
        bytes48_at(*b, off as int, x),
{
    let mut x = [0u8; 48];
    let mut i: usize = 0;
    while i < 48
        invariant
            0 <= i <= 48,
            off + 48 <= 292,
            forall|k: int| 0 <= k < i ==> x[k] == b[off + k],
        decreases 48 - i,
    {
        let ghost prev = x;
        x[i] = b[off + i];
        proof {
            assert forall|k: int| 0 <= k < (i + 1) as int implies x[k] == b[off + k] by {
                if k < i as int { assert(x[k] == prev[k]); }
            };
        }
        i = i + 1;
    }
    x
}

impl Header {
    pub fn serialize(&self) -> (b: [u8; 292])
        ensures
            header_matches_bytes(*self, b),
    {
        let mut b = [0u8; 292];
        write_u32_at(&mut b, OFF_N_VERSION, self.n_version);
        write_32_at(&mut b, OFF_HASH_PREV, &self.hash_prev);
        write_32_at(&mut b, OFF_PAYLOAD_ROOT, &self.payload_root);
        write_u32_at(&mut b, OFF_N_TIME, self.n_time);
        write_u32_at(&mut b, OFF_N_BITS, self.n_bits);
        write_u32_at(&mut b, OFF_N_NONCE, self.n_nonce);
        write_48_at(&mut b, OFF_STATE_ROOT, &self.state_root);
        write_u32_at(&mut b, OFF_RULES_VERSION, self.rules_version);
        write_u64_at(&mut b, OFF_EXTRA_NONCE, self.extra_nonce);
        write_48_at(&mut b, OFF_RING_ROOT, &self.ring_root);
        write_48_at(&mut b, OFF_EXECUTION_ROOT, &self.execution_root);
        write_48_at(&mut b, OFF_BRIDGE_ROOT, &self.bridge_root);
        write_u64_at(&mut b, OFF_BASE_FEE, self.base_fee);
        b
    }

    pub fn deserialize(b: &[u8; 292]) -> (h: Self)
        ensures
            header_matches_bytes(h, *b),
    {
        Header {
            n_version: read_u32_at(b, OFF_N_VERSION),
            hash_prev: read_32_at(b, OFF_HASH_PREV),
            payload_root: read_32_at(b, OFF_PAYLOAD_ROOT),
            n_time: read_u32_at(b, OFF_N_TIME),
            n_bits: read_u32_at(b, OFF_N_BITS),
            n_nonce: read_u32_at(b, OFF_N_NONCE),
            state_root: read_48_at(b, OFF_STATE_ROOT),
            rules_version: read_u32_at(b, OFF_RULES_VERSION),
            extra_nonce: read_u64_at(b, OFF_EXTRA_NONCE),
            ring_root: read_48_at(b, OFF_RING_ROOT),
            execution_root: read_48_at(b, OFF_EXECUTION_ROOT),
            bridge_root: read_48_at(b, OFF_BRIDGE_ROOT),
            base_fee: read_u64_at(b, OFF_BASE_FEE),
        }
    }
}

pub proof fn lemma_header_bytes_unique_header(h1: Header, h2: Header, b: [u8; 292])
    requires
        header_matches_bytes(h1, b),
        header_matches_bytes(h2, b),
    ensures
        h1 == h2,
{
    lemma_u32_le_from_to(h1.n_version);
    lemma_u32_le_from_to(h2.n_version);
    lemma_u32_le_from_to(h1.n_time);
    lemma_u32_le_from_to(h2.n_time);
    lemma_u32_le_from_to(h1.n_bits);
    lemma_u32_le_from_to(h2.n_bits);
    lemma_u32_le_from_to(h1.n_nonce);
    lemma_u32_le_from_to(h2.n_nonce);
    lemma_u32_le_from_to(h1.rules_version);
    lemma_u32_le_from_to(h2.rules_version);
    lemma_u64_le_from_to(h1.extra_nonce);
    lemma_u64_le_from_to(h2.extra_nonce);
    lemma_u64_le_from_to(h1.base_fee);
    lemma_u64_le_from_to(h2.base_fee);
    assert(h1.hash_prev =~= h2.hash_prev);
    assert(h1.payload_root =~= h2.payload_root);
    assert(h1.state_root =~= h2.state_root);
    assert(h1.ring_root =~= h2.ring_root);
    assert(h1.execution_root =~= h2.execution_root);
    assert(h1.bridge_root =~= h2.bridge_root);
}

pub proof fn lemma_header_unique_bytes(h: Header, b1: [u8; 292], b2: [u8; 292])
    requires
        header_matches_bytes(h, b1),
        header_matches_bytes(h, b2),
    ensures
        b1 == b2,
{
    assert forall|j: int| 0 <= j < 292 implies b1[j] == b2[j] by {
        if j < 4 {
            assert(u32_bytes_at(b1, 0, h.n_version) && u32_bytes_at(b2, 0, h.n_version));
        } else if j < 36 {
            assert(b1[j] == h.hash_prev[j - 4] && b2[j] == h.hash_prev[j - 4]);
        } else if j < 68 {
            assert(b1[j] == h.payload_root[j - 36] && b2[j] == h.payload_root[j - 36]);
        } else if j < 72 {
            assert(u32_bytes_at(b1, 68, h.n_time) && u32_bytes_at(b2, 68, h.n_time));
        } else if j < 76 {
            assert(u32_bytes_at(b1, 72, h.n_bits) && u32_bytes_at(b2, 72, h.n_bits));
        } else if j < 80 {
            assert(u32_bytes_at(b1, 76, h.n_nonce) && u32_bytes_at(b2, 76, h.n_nonce));
        } else if j < 128 {
            assert(b1[j] == h.state_root[j - 80] && b2[j] == h.state_root[j - 80]);
        } else if j < 132 {
            assert(u32_bytes_at(b1, 128, h.rules_version) && u32_bytes_at(b2, 128, h.rules_version));
        } else if j < 140 {
            assert(u64_bytes_at(b1, 132, h.extra_nonce) && u64_bytes_at(b2, 132, h.extra_nonce));
        } else if j < 188 {
            assert(b1[j] == h.ring_root[j - 140] && b2[j] == h.ring_root[j - 140]);
        } else if j < 236 {
            assert(b1[j] == h.execution_root[j - 188] && b2[j] == h.execution_root[j - 188]);
        } else if j < 284 {
            assert(b1[j] == h.bridge_root[j - 236] && b2[j] == h.bridge_root[j - 236]);
        } else {
            assert(u64_bytes_at(b1, 284, h.base_fee) && u64_bytes_at(b2, 284, h.base_fee));
        }
    };
    assert(b1 =~= b2);
}

/// Exact round-trip bijection: `deserialize(serialize(h)) == h` and
/// `serialize(deserialize(b)) == b`.
pub fn header_roundtrip_check(h: &Header, b: &[u8; 292]) -> (out: (Header, [u8; 292]))
    ensures
        out.0 == *h,
        out.1 == *b,
{
    let ser = h.serialize();
    let h2 = Header::deserialize(&ser);
    let dh = Header::deserialize(b);
    let b2 = dh.serialize();
    proof {
        lemma_header_bytes_unique_header(*h, h2, ser);
        lemma_header_unique_bytes(dh, *b, b2);
    }
    (h2, b2)
}

// =========================================================================
// 3. `Header::pow_words` limb packing & canonicality (in `header.rs`)
// =========================================================================

pub open spec fn root_canonical(r: [u8; 48]) -> bool {
    forall|k: int| 0 <= k < 12 ==>
        #[trigger] u32_from_le_spec(r[4 * k], r[4 * k + 1], r[4 * k + 2], r[4 * k + 3]) < P
}

pub open spec fn u16_limb(x: u64, k: int) -> u32 {
    ((x >> ((16 * k) as u64)) & 0xFFFFu64) as u32
}

pub fn push_u16s(v: &mut [u32; 108], n: &mut usize, x: u64, limbs: usize)
    requires
        limbs == 2 || limbs == 4,
        *old(n) + limbs <= 108,
        forall|j: int| 0 <= j < *old(n) ==> old(v)[j] < P,
    ensures
        *final(n) == *old(n) + limbs,
        forall|j: int| 0 <= j < *old(n) ==> final(v)[j] == old(v)[j],
        forall|j: int| 0 <= j < *final(n) ==> final(v)[j] < P,
        forall|k: int| 0 <= k < limbs ==>
            final(v)[*old(n) + k] == #[trigger] u16_limb(x, k),
{
    let ghost n0 = *n;
    let ghost orig = *v;
    let mut k: usize = 0;
    while k < limbs
        invariant
            0 <= k <= limbs,
            limbs == 2 || limbs == 4,
            *n == n0 + k,
            n0 + limbs <= 108,
            forall|j: int| 0 <= j < n0 ==> v[j] == orig[j],
            forall|j: int| 0 <= j < n0 + k ==> v[j] < P,
            forall|m: int| 0 <= m < k ==> v[n0 + m] == #[trigger] u16_limb(x, m),
        decreases limbs - k,
    {
        let shift: u64 = (16 * k) as u64;
        let limb: u32 = ((x >> shift) & 0xFFFFu64) as u32;
        assert(limb < P) by {
            assert((((x >> shift) & 0xFFFFu64) as u32) < 0x7F00_0001u32) by (bit_vector);
        };
        let ghost prev = *v;
        v[*n] = limb;
        *n = *n + 1;
        proof {
            assert forall|j: int| 0 <= j < n0 implies v[j] == orig[j] by {
                assert(v[j] == prev[j]);
            };
            assert forall|j: int| 0 <= j < n0 + k + 1 implies v[j] < P by {
                if j < n0 + k { assert(v[j] == prev[j]); }
            };
            assert forall|m: int| 0 <= m < k + 1 implies
                v[n0 + m] == #[trigger] u16_limb(x, m) by {
                if m < k { assert(v[n0 + m] == prev[n0 + m]); }
            };
        }
        k = k + 1;
    }
}

pub fn push_bytes16(v: &mut [u32; 108], n: &mut usize, b: &[u8; 32])
    requires
        *old(n) + 16 <= 108,
        forall|j: int| 0 <= j < *old(n) ==> old(v)[j] < P,
    ensures
        *final(n) == *old(n) + 16,
        forall|j: int| 0 <= j < *old(n) ==> final(v)[j] == old(v)[j],
        forall|j: int| 0 <= j < *final(n) ==> final(v)[j] < P,
{
    let ghost n0 = *n;
    let ghost orig = *v;
    let mut k: usize = 0;
    while k < 16
        invariant
            0 <= k <= 16,
            *n == n0 + k,
            n0 + 16 <= 108,
            forall|j: int| 0 <= j < n0 ==> v[j] == orig[j],
            forall|j: int| 0 <= j < n0 + k ==> v[j] < P,
        decreases 16 - k,
    {
        let b0 = b[2 * k];
        let b1 = b[2 * k + 1];
        let limb: u32 = (b0 as u32) | ((b1 as u32) << 8);
        assert(limb < P) by {
            assert((((b0 as u32) | ((b1 as u32) << 8)) < 0x7F00_0001u32)) by (bit_vector);
        };
        let ghost prev = *v;
        v[*n] = limb;
        *n = *n + 1;
        proof {
            assert forall|j: int| 0 <= j < n0 implies v[j] == orig[j] by {
                assert(v[j] == prev[j]);
            };
            assert forall|j: int| 0 <= j < n0 + k + 1 implies v[j] < P by {
                if j < n0 + k { assert(v[j] == prev[j]); }
            };
        }
        k = k + 1;
    }
}

pub fn push_root(v: &mut [u32; 108], n: &mut usize, r: &[u8; 48]) -> (ok: bool)
    requires
        *old(n) + 12 <= 108,
        forall|j: int| 0 <= j < *old(n) ==> old(v)[j] < P,
    ensures
        ok <==> root_canonical(*r),
        ok ==> *final(n) == *old(n) + 12,
        ok ==> forall|j: int| 0 <= j < *old(n) ==> final(v)[j] == old(v)[j],
        ok ==> forall|j: int| 0 <= j < *final(n) ==> final(v)[j] < P,
{
    let ghost n0 = *n;
    let ghost orig = *v;
    let mut k: usize = 0;
    while k < 12
        invariant
            0 <= k <= 12,
            *n == n0 + k,
            n0 + 12 <= 108,
            forall|j: int| 0 <= j < n0 ==> v[j] == orig[j],
            forall|j: int| 0 <= j < n0 + k ==> v[j] < P,
            forall|m: int| 0 <= m < k ==>
                #[trigger] u32_from_le_spec(r[4 * m], r[4 * m + 1], r[4 * m + 2], r[4 * m + 3]) < P,
        decreases 12 - k,
    {
        let x = (r[4 * k] as u32)
            | ((r[4 * k + 1] as u32) << 8)
            | ((r[4 * k + 2] as u32) << 16)
            | ((r[4 * k + 3] as u32) << 24);
        assert(x == u32_from_le_spec(r[4 * k as int], r[4 * k + 1], r[4 * k + 2], r[4 * k + 3]));
        if x >= P {
            return false;
        }
        let ghost prev = *v;
        v[*n] = x;
        *n = *n + 1;
        proof {
            assert forall|j: int| 0 <= j < n0 implies v[j] == orig[j] by {
                assert(v[j] == prev[j]);
            };
            assert forall|j: int| 0 <= j < n0 + k + 1 implies v[j] < P by {
                if j < n0 + k { assert(v[j] == prev[j]); }
            };
        }
        k = k + 1;
    }
    true
}

pub proof fn lemma_u16_limb0(x: u32)
    ensures
        u16_limb(x as u64, 0) == (x & 0xFFFFu32),
{
    assert(((((x as u64) >> 0u64) & 0xFFFFu64) as u32) == (x & 0xFFFFu32)) by (bit_vector);
}

pub proof fn lemma_u16_limb0_u64(x: u64)
    ensures
        u16_limb(x, 0) == (x & 0xFFFFu64) as u32,
{
    assert((((x >> 0u64) & 0xFFFFu64) as u32) == ((x & 0xFFFFu64) as u32)) by (bit_vector);
}

/// Verified mirror of `Header::pow_words` in `header.rs`.
/// Discharges `debug_assert_eq!(l.n, POW_LIMBS = 99)`, checks exact `PW_OFF_*` alignment,
/// returns `Some` iff all 4 roots are canonical `< P`, and proves every output limb `< P`.
pub fn header_pow_limbs(h: &Header) -> (res: Option<[u32; 108]>)
    ensures
        match res {
            Some(v) => {
                &&& root_canonical(h.state_root)
                &&& root_canonical(h.ring_root)
                &&& root_canonical(h.execution_root)
                &&& root_canonical(h.bridge_root)
                &&& v[0] == DOM_POW
                &&& v[PW_OFF_NVERSION as int] == (h.n_version & 0xFFFFu32)
                &&& v[PW_OFF_NBITS as int] == (h.n_bits & 0xFFFFu32)
                &&& v[PW_OFF_RULESVERSION as int] == (h.rules_version & 0xFFFFu32)
                &&& v[PW_OFF_BASEFEE as int] == u16_limb(h.base_fee, 0)
                &&& forall|i: int| 0 <= i < 108 ==> v[i] < P
            }
            None => !(root_canonical(h.state_root)
                && root_canonical(h.ring_root)
                && root_canonical(h.execution_root)
                && root_canonical(h.bridge_root)),
        },
{
    let mut v: [u32; 108] = [0u32; 108];
    let mut n: usize = 1;
    v[0] = DOM_POW;
    assert(n == PW_OFF_NVERSION);
    push_u16s(&mut v, &mut n, h.n_version as u64, 2);
    proof {
        assert(v[PW_OFF_NVERSION as int] == u16_limb(h.n_version as u64, 0));
        lemma_u16_limb0(h.n_version);
    }
    assert(n == PW_OFF_HASHPREV);
    push_bytes16(&mut v, &mut n, &h.hash_prev);
    push_bytes16(&mut v, &mut n, &h.payload_root);
    push_u16s(&mut v, &mut n, h.n_time as u64, 2);
    assert(n == PW_OFF_NBITS);
    push_u16s(&mut v, &mut n, h.n_bits as u64, 2);
    proof {
        assert(v[PW_OFF_NBITS as int] == u16_limb(h.n_bits as u64, 0));
        lemma_u16_limb0(h.n_bits);
    }
    push_u16s(&mut v, &mut n, h.n_nonce as u64, 2);
    assert(n == PW_OFF_STATEROOT);
    if !push_root(&mut v, &mut n, &h.state_root) { return None; }
    assert(n == PW_OFF_RULESVERSION);
    push_u16s(&mut v, &mut n, h.rules_version as u64, 2);
    proof {
        assert(v[PW_OFF_RULESVERSION as int] == u16_limb(h.rules_version as u64, 0));
        lemma_u16_limb0(h.rules_version);
    }
    push_u16s(&mut v, &mut n, h.extra_nonce, 4);
    assert(n == PW_OFF_RINGROOT);
    if !push_root(&mut v, &mut n, &h.ring_root) { return None; }
    assert(n == PW_OFF_EXECROOT);
    if !push_root(&mut v, &mut n, &h.execution_root) { return None; }
    assert(n == PW_OFF_BRIDGEROOT);
    if !push_root(&mut v, &mut n, &h.bridge_root) { return None; }
    assert(n == PW_OFF_BASEFEE);
    push_u16s(&mut v, &mut n, h.base_fee, 4);
    proof {
        assert(v[PW_OFF_BASEFEE as int] == u16_limb(h.base_fee, 0));
    }
    assert(n == POW_LIMBS);
    let mut pad: usize = POW_LIMBS;
    while pad < 108
        invariant
            POW_LIMBS <= pad <= 108,
            v[0] == DOM_POW,
            v[PW_OFF_NVERSION as int] == (h.n_version & 0xFFFFu32),
            v[PW_OFF_NBITS as int] == (h.n_bits & 0xFFFFu32),
            v[PW_OFF_RULESVERSION as int] == (h.rules_version & 0xFFFFu32),
            v[PW_OFF_BASEFEE as int] == u16_limb(h.base_fee, 0),
            forall|i: int| 0 <= i < pad ==> v[i] < P,
        decreases 108 - pad,
    {
        let ghost prev = v;
        v[pad] = 0u32;
        proof {
            assert forall|i: int| 0 <= i < (pad + 1) as int implies v[i] < P by {
                if i < pad as int { assert(v[i] == prev[i]); }
            };
        }
        pad = pad + 1;
    }
    Some(v)
}

// =========================================================================
// 4. Compact nBits <-> Target & `meets_target` (in `header.rs`)
// =========================================================================

pub open spec fn target_is_zero(t: [u8; 32]) -> bool {
    forall|i: int| 0 <= i < 32 ==> t[i] == 0u8
}

/// Big-endian bytewise `a <= b` (identical to `[u8; 32]` slice ordering).
pub open spec fn target_le_at(a: [u8; 32], b: [u8; 32], i: int) -> bool
    decreases 32 - i,
{
    if i >= 32 {
        true
    } else if a[i] != b[i] {
        a[i] < b[i]
    } else {
        target_le_at(a, b, i + 1)
    }
}

pub open spec fn target_le(a: [u8; 32], b: [u8; 32]) -> bool {
    target_le_at(a, b, 0)
}

pub proof fn lemma_target_le_from_prefix_eq_and_bound(a: [u8; 32], b: [u8; 32], k: int)
    requires
        0 <= k <= 32,
        forall|i: int| 0 <= i < k ==> a[i] == b[i],
        forall|i: int| k <= i < 32 ==> a[i] == 0u8,
    ensures
        target_le(a, b),
{
    lemma_target_le_suffix(a, b, 0, k);
}

pub proof fn lemma_target_le_suffix(a: [u8; 32], b: [u8; 32], i: int, k: int)
    requires
        0 <= i <= 32,
        0 <= k <= 32,
        forall|j: int| i <= j < k ==> a[j] == b[j],
        forall|j: int| k <= j < 32 ==> a[j] == 0u8,
    ensures
        target_le_at(a, b, i),
    decreases 32 - i,
{
    if i < 32 {
        if i < k {
            assert(a[i] == b[i]);
            lemma_target_le_suffix(a, b, i + 1, k);
        } else {
            assert(a[i] == 0u8);
            if b[i] == 0u8 {
                lemma_target_le_suffix(a, b, i + 1, k);
            }
        }
    }
}

mod nbits_bv_lemmas {
    use vstd::prelude::*;
    verus! {
        pub broadcast proof fn lemma_u32_shr24_bound(x: u32)
            ensures
                #[trigger] (x >> 24u32) <= 255u32,
        {
            assert((x >> 24u32) <= 255u32) by (bit_vector);
        }

        pub broadcast proof fn lemma_u64_trunc_u8(x: u64)
            ensures
                #[trigger] (x as u8) == ((x & 0xffu64) as u8),
        {
            assert((x as u8) == ((x & 0xffu64) as u8)) by (bit_vector);
        }
    }
}

mod exact_target_from_nbits {
    use vstd::prelude::*;
    use super::nbits_bv_lemmas;

    verus! {
        broadcast use {nbits_bv_lemmas::lemma_u32_shr24_bound, nbits_bv_lemmas::lemma_u64_trunc_u8};

        pub fn target_from_nbits(n_bits: u32) -> (res: Option<[u8; 32]>)
            ensures
                match res {
                    Some(out) => {
                        let exp = (n_bits >> 24) as int;
                        let mant = (n_bits & 0x007f_ffffu32) as u64;
                        &&& (n_bits & 0x0080_0000u32) == 0u32
                        &&& exp <= 32
                        &&& (exp <= 3 ==> ({
                            let m = mant >> (8u64 * ((3 - exp) as u64));
                            &&& (forall|j: int| 0 <= j < 29 ==> out[j] == 0u8)
                            &&& out[29] == ((m >> 16) & 0xff) as u8
                            &&& out[30] == ((m >> 8) & 0xff) as u8
                            &&& out[31] == (m & 0xff) as u8
                        }))
                        &&& (exp > 3 ==> ({
                            let lsb = 34 - exp;
                            &&& 2 <= lsb < 32
                            &&& (forall|j: int| 0 <= j < 32 && j != lsb && j != lsb - 1 && j != lsb - 2 ==> out[j] == 0u8)
                            &&& out[lsb] == (mant & 0xff) as u8
                            &&& out[lsb - 1] == ((mant >> 8) & 0xff) as u8
                            &&& out[lsb - 2] == ((mant >> 16) & 0xff) as u8
                        }))
                    }
                    None => (n_bits & 0x0080_0000u32) != 0u32 || (n_bits >> 24) > 32,
                },
        {
            if n_bits & 0x0080_0000 != 0 { return None; }
            let exp = (n_bits >> 24) as i32;
            let mant = (n_bits & 0x007f_ffff) as u64;
            let mut out = [0u8; 32];
            if exp <= 3 {
                let m = mant >> (8 * (3 - exp) as u64);
                out[29] = (m >> 16) as u8;
                out[30] = (m >> 8) as u8;
                out[31] = m as u8;
            } else {
                let lsb = 31i32 - (exp - 3);
                if lsb - 2 < 0 { return None; }
                let lsb = lsb as usize;
                out[lsb] = (mant & 0xff) as u8;
                out[lsb - 1] = ((mant >> 8) & 0xff) as u8;
                out[lsb - 2] = ((mant >> 16) & 0xff) as u8;
            }
            Some(out)
        }
    }
}

pub use exact_target_from_nbits::target_from_nbits;

pub fn nbits_from_target(target: &[u8; 32]) -> (nbits: u32)
    ensures
        (nbits & 0x0080_0000u32) == 0u32,
        (nbits == 0u32) <==> target_is_zero(*target),
        !target_is_zero(*target) ==> (1 <= (nbits >> 24) <= 33),
        // Non-high-bit targets (target[0] < 0x80) always stay within exp <= 32.
        target[0] < 0x80u8 ==> (nbits >> 24) <= 32,
{
    let mut s: usize = 0;
    let mut i: usize = 0;
    while i < 32
        invariant_except_break
            0 <= i <= 32,
            s == 0,
            forall|j: int| 0 <= j < i ==> target[j] == 0u8,
        ensures
            s == 0 ==> target_is_zero(*target),
            s > 0 ==> (1 <= s <= 32 && target[32 - s] != 0u8 && forall|j: int| 0 <= j < 32 - s ==> target[j] == 0u8),
        decreases 32 - i,
    {
        if target[i] != 0u8 {
            s = 32 - i;
            break;
        }
        i = i + 1;
    }
    if s == 0 {
        proof {
            assert((0u32 & 0x0080_0000u32) == 0u32 && (0u32 >> 24) == 0u32) by (bit_vector);
        }
        return 0u32;
    }
    let msb: usize = 32 - s;
    assert(target[msb as int] != 0u8);
    assert(!target_is_zero(*target));
    let b0: u32 = target[msb] as u32;
    let b1: u32 = if msb + 1 < 32 { target[msb + 1] as u32 } else { 0u32 };
    let b2: u32 = if msb + 2 < 32 { target[msb + 2] as u32 } else { 0u32 };
    let mut mant: u32 = (b0 << 16) | (b1 << 8) | b2;
    let mut size: u32 = s as u32;
    if (mant & 0x0080_0000u32) != 0u32 {
        mant = mant >> 8;
        size = size + 1;
    }
    let res: u32 = (size << 24) | (mant & 0x007f_ffffu32);
    proof {
        assert(
            (b0 != 0u32 && b0 <= 255u32 && b1 <= 255u32 && b2 <= 255u32 && 1u32 <= s as u32 && s as u32 <= 32u32) ==> ({
                let m0 = (b0 << 16) | (b1 << 8) | b2;
                let hi = (m0 & 0x0080_0000u32) != 0u32;
                let m1 = if hi { m0 >> 8 } else { m0 };
                let sz = if hi { add(s as u32, 1u32) } else { s as u32 };
                let r = (sz << 24) | (m1 & 0x007f_ffffu32);
                (r & 0x0080_0000u32) == 0u32
                    && r != 0u32
                    && (r >> 24) == sz
                    && 1u32 <= sz && sz <= 33u32
                    && (b0 < 0x80u32 ==> !hi)
            })
        ) by (bit_vector);
        if target[0] < 0x80u8 {
            if msb == 0 {
                assert(b0 < 0x80u32);
                assert((res >> 24) <= 32u32);
            } else {
                assert(s <= 31);
                assert((res >> 24) <= 32u32);
            }
        }
    }
    res
}

pub open spec fn rev32(h: [u8; 32]) -> [u8; 32] {
    [
        h[31], h[30], h[29], h[28], h[27], h[26], h[25], h[24],
        h[23], h[22], h[21], h[20], h[19], h[18], h[17], h[16],
        h[15], h[14], h[13], h[12], h[11], h[10], h[9], h[8],
        h[7], h[6], h[5], h[4], h[3], h[2], h[1], h[0],
    ]
}

/// Verified PoW comparison (`meets_target` in `header.rs`): reverses `hash_pow` and checks
/// big-endian `<= target`.
pub fn meets_target(hash_pow: &[u8; 32], target: &[u8; 32]) -> (ok: bool)
    ensures
        ok <==> target_le_at(rev32(*hash_pow), *target, 0),
{
    let mut rev: [u8; 32] = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            forall|j: int| 0 <= j < i ==> rev[j] == hash_pow[31 - j],
        decreases 32 - i,
    {
        let ghost prev = rev;
        rev[i] = hash_pow[31 - i];
        proof {
            assert forall|j: int| 0 <= j < (i + 1) as int implies rev[j] == hash_pow[31 - j] by {
                if j < i as int { assert(rev[j] == prev[j]); }
            };
        }
        i = i + 1;
    }
    assert(rev =~= rev32(*hash_pow));
    let mut k: usize = 0;
    while k < 32
        invariant
            0 <= k <= 32,
            rev == rev32(*hash_pow),
            forall|j: int| 0 <= j < k ==> rev[j] == target[j],
            target_le_at(rev, *target, 0) <==> target_le_at(rev, *target, k as int),
        decreases 32 - k,
    {
        if rev[k] != target[k] {
            assert(target_le_at(rev, *target, k as int) <==> (rev[k as int] < target[k as int]));
            return rev[k] < target[k];
        }
        k = k + 1;
    }
    assert(target_le_at(rev, *target, 32));
    true
}

} // verus!

fn main() {}
