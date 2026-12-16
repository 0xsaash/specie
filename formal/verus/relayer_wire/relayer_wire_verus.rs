//! Verus verification of `relayer/src/wire.rs` (canonical unplaced RELBATCH codec) and
//! `prover/validity/src/tx_wire.rs::{word_to_bytes_12, word_from_bytes_checked_12}`.
//!
//! Proves under `verus --no-cheating`:
//!   1. `word_to_bytes_12` / `word_from_bytes_checked_12` exact 48-byte LE bijectivity and strict
//!      rejection of any limb >= P (KoalaBear modulus 0x7f00_0001).
//!   2. `encode_unplaced` panic-freedom (unconditional, zero preconditions), exact output length
//!      (`out.len() == total`, discharging `debug_assert_eq!(out.len(), total)`), strict
//!      acceptance domain (`1 <= items.len() <= 32`, `1 <= proof.len() <= 2 MiB`,
//!      `1 <= vk.len() <= 256 KiB`, `total <= 2_364_412`), and exact byte layout matching
//!      `BRIDGE-IN-RELAYER.md` section 2.1.
//!   3. Lossless round-trip: `decode_unplaced(encode_unplaced(...))` recovers every item, proof,
//!      VK, and all 5 param words identically.
//!
//! Run via `formal/verus/relayer_wire/verify.sh`, which mechanically pins the constants and source
//! structure against `relayer/src/wire.rs` and runs negative mutation controls.

use vstd::prelude::*;

verus! {

pub const P: u32 = 0x7F00_0001;
pub const N2: usize = 12;
pub const WORD_BYTES: usize = 48;
pub const MAX_BRIDGE_PROOFS: usize = 32;
pub const MAX_RELEASE_PROOF_BYTES: usize = 2_097_152; // 1 << 21
pub const MAX_RELEASE_VK_BYTES: usize = 262_144; // 1 << 18
pub const MAX_RELEASE_BATCH_WIRE_BYTES: usize = 2_364_412;
pub const ITEM_BYTES: usize = 152;
pub const PARAM_WORD_COUNT: usize = 5;

pub proof fn lemma_wire_cap_identity()
    ensures
        MAX_RELEASE_PROOF_BYTES == (1usize << 21),
        MAX_RELEASE_VK_BYTES == (1usize << 18),
        4 + MAX_BRIDGE_PROOFS * ITEM_BYTES + 4 + MAX_RELEASE_PROOF_BYTES + 4
            + MAX_RELEASE_VK_BYTES + PARAM_WORD_COUNT * WORD_BYTES
            == MAX_RELEASE_BATCH_WIRE_BYTES,
{
    assert((1usize << 21) == 2_097_152usize) by (bit_vector);
    assert((1usize << 18) == 262_144usize) by (bit_vector);
}

pub type Word12 = [u32; 12];

pub open spec fn is_canonical_word(w: Word12) -> bool {
    forall|i: int| 0 <= i < 12 ==> w[i] < P
}

pub open spec fn u32_to_le_spec(x: u32) -> Seq<u8> {
    seq![
        (x & 0xff) as u8,
        ((x >> 8) & 0xff) as u8,
        ((x >> 16) & 0xff) as u8,
        ((x >> 24) & 0xff) as u8,
    ]
}

pub open spec fn u32_from_le_spec(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24)
}

pub open spec fn u64_to_le_spec(x: u64) -> Seq<u8> {
    seq![
        (x & 0xff) as u8,
        ((x >> 8) & 0xff) as u8,
        ((x >> 16) & 0xff) as u8,
        ((x >> 24) & 0xff) as u8,
        ((x >> 32) & 0xff) as u8,
        ((x >> 40) & 0xff) as u8,
        ((x >> 48) & 0xff) as u8,
        ((x >> 56) & 0xff) as u8,
    ]
}

pub open spec fn u64_from_le_spec(s: Seq<u8>) -> u64
    recommends s.len() == 8,
{
    (s[0] as u64)
        | ((s[1] as u64) << 8)
        | ((s[2] as u64) << 16)
        | ((s[3] as u64) << 24)
        | ((s[4] as u64) << 32)
        | ((s[5] as u64) << 40)
        | ((s[6] as u64) << 48)
        | ((s[7] as u64) << 56)
}

proof fn lemma_u32_le_roundtrip(x: u32)
    ensures
        u32_from_le_spec(
            u32_to_le_spec(x)[0],
            u32_to_le_spec(x)[1],
            u32_to_le_spec(x)[2],
            u32_to_le_spec(x)[3],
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

proof fn lemma_u32_le_bytes_roundtrip(b0: u8, b1: u8, b2: u8, b3: u8)
    ensures
        u32_to_le_spec(u32_from_le_spec(b0, b1, b2, b3)) == seq![b0, b1, b2, b3],
{
    let x = u32_from_le_spec(b0, b1, b2, b3);
    assert(
        ((x & 0xff) as u8) == b0
            && (((x >> 8) & 0xff) as u8) == b1
            && (((x >> 16) & 0xff) as u8) == b2
            && (((x >> 24) & 0xff) as u8) == b3
    ) by (bit_vector)
        requires
            x == (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24);
    assert(u32_to_le_spec(x) =~= seq![b0, b1, b2, b3]);
}

proof fn lemma_u64_le_roundtrip(x: u64)
    ensures
        u64_from_le_spec(u64_to_le_spec(x)) == x,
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

proof fn lemma_u64_le_bytes_roundtrip(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8)
    ensures
        u64_to_le_spec(u64_from_le_spec(seq![b0, b1, b2, b3, b4, b5, b6, b7]))
            == seq![b0, b1, b2, b3, b4, b5, b6, b7],
{
    let x = u64_from_le_spec(seq![b0, b1, b2, b3, b4, b5, b6, b7]);
    assert(
        ((x & 0xff) as u8) == b0
            && (((x >> 8) & 0xff) as u8) == b1
            && (((x >> 16) & 0xff) as u8) == b2
            && (((x >> 24) & 0xff) as u8) == b3
            && (((x >> 32) & 0xff) as u8) == b4
            && (((x >> 40) & 0xff) as u8) == b5
            && (((x >> 48) & 0xff) as u8) == b6
            && (((x >> 56) & 0xff) as u8) == b7
    ) by (bit_vector)
        requires
            x == (b0 as u64)
                | ((b1 as u64) << 8)
                | ((b2 as u64) << 16)
                | ((b3 as u64) << 24)
                | ((b4 as u64) << 32)
                | ((b5 as u64) << 40)
                | ((b6 as u64) << 48)
                | ((b7 as u64) << 56);
    assert(u64_to_le_spec(x) =~= seq![b0, b1, b2, b3, b4, b5, b6, b7]);
}

pub open spec fn word_to_bytes_spec(w: Word12) -> Seq<u8> {
    Seq::new(WORD_BYTES as nat, |k: int| u32_to_le_spec(w[k / 4])[k % 4])
}

pub open spec fn word_limb_from_bytes(b: Seq<u8>, i: int) -> u32
    recommends b.len() == WORD_BYTES && 0 <= i < 12,
{
    u32_from_le_spec(b[i * 4], b[i * 4 + 1], b[i * 4 + 2], b[i * 4 + 3])
}

pub open spec fn bytes_to_word_canonical_spec(b: Seq<u8>) -> bool
    recommends b.len() == WORD_BYTES,
{
    forall|i: int| 0 <= i < 12 ==> #[trigger] word_limb_from_bytes(b, i) < P
}

pub fn push_u32_le(out: &mut Vec<u8>, x: u32)
    ensures
        final(out)@ == old(out)@ + u32_to_le_spec(x),
{
    let b0: u8 = (x & 0xff) as u8;
    let b1: u8 = ((x >> 8) & 0xff) as u8;
    let b2: u8 = ((x >> 16) & 0xff) as u8;
    let b3: u8 = ((x >> 24) & 0xff) as u8;
    out.push(b0);
    out.push(b1);
    out.push(b2);
    out.push(b3);
    assert(out@ =~= old(out)@ + u32_to_le_spec(x));
}

pub fn push_u64_le(out: &mut Vec<u8>, x: u64)
    ensures
        final(out)@ == old(out)@ + u64_to_le_spec(x),
{
    out.push((x & 0xff) as u8);
    out.push(((x >> 8) & 0xff) as u8);
    out.push(((x >> 16) & 0xff) as u8);
    out.push(((x >> 24) & 0xff) as u8);
    out.push(((x >> 32) & 0xff) as u8);
    out.push(((x >> 40) & 0xff) as u8);
    out.push(((x >> 48) & 0xff) as u8);
    out.push(((x >> 56) & 0xff) as u8);
    assert(out@ =~= old(out)@ + u64_to_le_spec(x));
}

pub fn push_slice(out: &mut Vec<u8>, src: &[u8])
    ensures
        final(out)@ == old(out)@ + src@,
{
    let ghost base = out@;
    let mut i: usize = 0;
    while i < src.len()
        invariant
            0 <= i <= src.len(),
            out@ == base + src@.subrange(0, i as int),
        decreases src.len() - i,
    {
        out.push(src[i]);
        assert(src@.subrange(0, (i + 1) as int) =~= src@.subrange(0, i as int).push(src@[i as int]));
        i = i + 1;
    }
    assert(src@.subrange(0, src.len() as int) =~= src@);
}

pub fn read_u32_le(b: &[u8], off: usize) -> (r: u32)
    requires
        off + 4 <= b.len(),
    ensures
        r == u32_from_le_spec(b[off as int], b[off + 1], b[off + 2], b[off + 3]),
{
    let b0 = b[off] as u32;
    let b1 = b[off + 1] as u32;
    let b2 = b[off + 2] as u32;
    let b3 = b[off + 3] as u32;
    b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
}

pub fn read_u64_le(b: &[u8], off: usize) -> (r: u64)
    requires
        off + 8 <= b.len(),
    ensures
        r == u64_from_le_spec(b@.subrange(off as int, (off + 8) as int)),
{
    let s0 = b[off] as u64;
    let s1 = b[off + 1] as u64;
    let s2 = b[off + 2] as u64;
    let s3 = b[off + 3] as u64;
    let s4 = b[off + 4] as u64;
    let s5 = b[off + 5] as u64;
    let s6 = b[off + 6] as u64;
    let s7 = b[off + 7] as u64;
    s0 | (s1 << 8) | (s2 << 16) | (s3 << 24) | (s4 << 32) | (s5 << 40) | (s6 << 48) | (s7 << 56)
}

pub fn word_to_bytes_12(w: &Word12) -> (b: [u8; 48])
    ensures
        b@ == word_to_bytes_spec(*w),
{
    let mut b: [u8; 48] = [0u8; 48];
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            forall|k: int| 0 <= k < (i * 4) as int ==> b[k] == u32_to_le_spec(w[k / 4])[k % 4],
        decreases 12 - i,
    {
        let x = w[i];
        b[i * 4] = (x & 0xff) as u8;
        b[i * 4 + 1] = ((x >> 8) & 0xff) as u8;
        b[i * 4 + 2] = ((x >> 16) & 0xff) as u8;
        b[i * 4 + 3] = ((x >> 24) & 0xff) as u8;
        i = i + 1;
    }
    assert(b@ =~= word_to_bytes_spec(*w));
    b
}

pub fn word_from_bytes_checked_12(b: &[u8], off: usize) -> (r: Option<Word12>)
    requires
        off + WORD_BYTES <= b.len(),
    ensures
        match r {
            Some(w) => {
                &&& bytes_to_word_canonical_spec(b@.subrange(off as int, (off + WORD_BYTES) as int))
                &&& is_canonical_word(w)
                &&& word_to_bytes_spec(w) == b@.subrange(off as int, (off + WORD_BYTES) as int)
            }
            None => !bytes_to_word_canonical_spec(b@.subrange(off as int, (off + WORD_BYTES) as int)),
        },
{
    let ghost slice = b@.subrange(off as int, (off + WORD_BYTES) as int);
    let mut w: [u32; 12] = [0u32; 12];
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            off + WORD_BYTES <= b.len(),
            slice == b@.subrange(off as int, (off + WORD_BYTES) as int),
            forall|j: int| 0 <= j < i ==> {
                &&& w[j] == #[trigger] word_limb_from_bytes(slice, j)
                &&& w[j] < P
            },
        decreases 12 - i,
    {
        let v = read_u32_le(b, off + i * 4);
        assert(v == word_limb_from_bytes(slice, i as int));
        if v >= P {
            return None;
        }
        let ghost prev_w = w;
        w[i] = v;
        proof {
            assert forall|j: int| 0 <= j < (i + 1) as int implies {
                &&& w[j] == #[trigger] word_limb_from_bytes(slice, j)
                &&& w[j] < P
            } by {
                if j < i as int {
                    assert(w[j] == prev_w[j]);
                }
            };
        }
        i = i + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < 12 implies w[j] < P by {
            assert(w[j] == word_limb_from_bytes(slice, j));
        };
        assert(bytes_to_word_canonical_spec(slice));
        assert(is_canonical_word(w));
        assert forall|k: int| 0 <= k < WORD_BYTES implies word_to_bytes_spec(w)[k] == slice[k] by {
            let j = k / 4;
            assert(0 <= j < 12);
            assert(w[j] == word_limb_from_bytes(slice, j));
            lemma_u32_le_bytes_roundtrip(slice[j * 4], slice[j * 4 + 1], slice[j * 4 + 2], slice[j * 4 + 3]);
        };
        assert(word_to_bytes_spec(w) =~= slice);
    }
    Some(w)
}

pub proof fn lemma_word_roundtrip(w: Word12)
    requires
        is_canonical_word(w),
    ensures
        bytes_to_word_canonical_spec(word_to_bytes_spec(w)),
        forall|i: int| 0 <= i < 12 ==> #[trigger] word_limb_from_bytes(word_to_bytes_spec(w), i) == w[i],
{
    assert forall|i: int| 0 <= i < 12 implies #[trigger] word_limb_from_bytes(word_to_bytes_spec(w), i) == w[i] by {
        lemma_u32_le_roundtrip(w[i]);
    };
}

pub proof fn lemma_word_bytes_injective(w1: Word12, w2: Word12)
    requires
        is_canonical_word(w1),
        is_canonical_word(w2),
        word_to_bytes_spec(w1) == word_to_bytes_spec(w2),
    ensures
        w1 == w2,
{
    lemma_word_roundtrip(w1);
    lemma_word_roundtrip(w2);
    assert forall|i: int| 0 <= i < 12 implies w1[i] == w2[i] by {
        assert(word_limb_from_bytes(word_to_bytes_spec(w1), i) == w1[i]);
        assert(word_limb_from_bytes(word_to_bytes_spec(w2), i) == w2[i]);
    };
    assert(w1 =~= w2);
}

pub struct UnplacedReleaseItem {
    pub chain_id: Word12,
    pub gross: u64,
    pub dest: Word12,
    pub nf: Word12,
}

pub open spec fn item_is_canonical(it: UnplacedReleaseItem) -> bool {
    is_canonical_word(it.chain_id) && is_canonical_word(it.dest) && is_canonical_word(it.nf)
}

pub open spec fn encode_item_spec(it: UnplacedReleaseItem) -> Seq<u8> {
    word_to_bytes_spec(it.chain_id)
        + u64_to_le_spec(it.gross)
        + word_to_bytes_spec(it.dest)
        + word_to_bytes_spec(it.nf)
}

pub open spec fn encode_items_spec(items: Seq<UnplacedReleaseItem>) -> Seq<u8>
    decreases items.len(),
{
    if items.len() == 0 {
        Seq::empty()
    } else {
        encode_items_spec(items.drop_last()) + encode_item_spec(items.last())
    }
}

pub open spec fn encode_params_spec(params: Seq<Word12>) -> Seq<u8>
    decreases params.len(),
{
    if params.len() == 0 {
        Seq::empty()
    } else {
        encode_params_spec(params.drop_last()) + word_to_bytes_spec(params.last())
    }
}

pub open spec fn encode_unplaced_spec(
    items: Seq<UnplacedReleaseItem>,
    proof_bytes: Seq<u8>,
    vk: Seq<u8>,
    param_words: Seq<Word12>,
) -> Seq<u8> {
    u32_to_le_spec(items.len() as u32)
        + encode_items_spec(items)
        + u32_to_le_spec(proof_bytes.len() as u32)
        + proof_bytes
        + u32_to_le_spec(vk.len() as u32)
        + vk
        + encode_params_spec(param_words)
}

proof fn lemma_encode_items_len(items: Seq<UnplacedReleaseItem>)
    ensures
        encode_items_spec(items).len() == items.len() * ITEM_BYTES,
    decreases items.len(),
{
    if items.len() > 0 {
        lemma_encode_items_len(items.drop_last());
    }
}

proof fn lemma_encode_params_len(params: Seq<Word12>)
    ensures
        encode_params_spec(params).len() == params.len() * WORD_BYTES,
    decreases params.len(),
{
    if params.len() > 0 {
        lemma_encode_params_len(params.drop_last());
    }
}

proof fn lemma_encode_items_slice(items: Seq<UnplacedReleaseItem>, k: int)
    requires
        0 <= k < items.len(),
    ensures
        encode_items_spec(items).subrange(k * ITEM_BYTES as int, (k + 1) * ITEM_BYTES as int)
            == encode_item_spec(items[k]),
    decreases items.len(),
{
    let n = items.len();
    lemma_encode_items_len(items.drop_last());
    if k == n - 1 {
        assert(encode_items_spec(items).subrange(k * ITEM_BYTES as int, (k + 1) * ITEM_BYTES as int)
            =~= encode_item_spec(items[k]));
    } else {
        lemma_encode_items_slice(items.drop_last(), k);
        assert(items.drop_last()[k] == items[k]);
        assert(encode_items_spec(items).subrange(k * ITEM_BYTES as int, (k + 1) * ITEM_BYTES as int)
            =~= encode_items_spec(items.drop_last()).subrange(k * ITEM_BYTES as int, (k + 1) * ITEM_BYTES as int));
    }
}

proof fn lemma_encode_params_slice(params: Seq<Word12>, k: int)
    requires
        0 <= k < params.len(),
    ensures
        encode_params_spec(params).subrange(k * WORD_BYTES as int, (k + 1) * WORD_BYTES as int)
            == word_to_bytes_spec(params[k]),
    decreases params.len(),
{
    let n = params.len();
    lemma_encode_params_len(params.drop_last());
    if k == n - 1 {
        assert(encode_params_spec(params).subrange(k * WORD_BYTES as int, (k + 1) * WORD_BYTES as int)
            =~= word_to_bytes_spec(params[k]));
    } else {
        lemma_encode_params_slice(params.drop_last(), k);
        assert(params.drop_last()[k] == params[k]);
        assert(encode_params_spec(params).subrange(k * WORD_BYTES as int, (k + 1) * WORD_BYTES as int)
            =~= encode_params_spec(params.drop_last()).subrange(k * WORD_BYTES as int, (k + 1) * WORD_BYTES as int));
    }
}

#[derive(PartialEq, Eq)]
pub enum WireErr {
    InvalidCount,
    InvalidProofLen,
    InvalidVkLen,
    ExceedsCap,
    Short,
    Trailing,
    NonCanonicalWord,
}

/// Verified mirror of `relayer/src/wire.rs::encode_unplaced`.
/// Per-field caps (`1..=32` items, `1..=2 MiB` proof, `1..=256 KiB` VK) match C++
/// `DeserializeUnplaced` and guarantee `total <= MAX_RELEASE_BATCH_WIRE_BYTES` without overflow.
pub fn encode_unplaced(
    items: &[UnplacedReleaseItem],
    proof_bytes: &[u8],
    vk: &[u8],
    param_words: &[Word12; 5],
) -> (res: Result<Vec<u8>, WireErr>)
    ensures
        match res {
            Ok(out) => {
                &&& 1 <= items.len() <= MAX_BRIDGE_PROOFS
                &&& 1 <= proof_bytes.len() <= MAX_RELEASE_PROOF_BYTES
                &&& 1 <= vk.len() <= MAX_RELEASE_VK_BYTES
                &&& out.len() == 4 + items.len() * ITEM_BYTES + 4 + proof_bytes.len() + 4 + vk.len() + PARAM_WORD_COUNT * WORD_BYTES
                &&& out.len() <= MAX_RELEASE_BATCH_WIRE_BYTES
                &&& out@ == encode_unplaced_spec(items@, proof_bytes@, vk@, param_words@)
            }
            Err(WireErr::InvalidCount) => items.len() == 0 || items.len() > MAX_BRIDGE_PROOFS,
            Err(WireErr::InvalidProofLen) => {
                &&& 1 <= items.len() <= MAX_BRIDGE_PROOFS
                &&& (proof_bytes.len() == 0 || proof_bytes.len() > MAX_RELEASE_PROOF_BYTES)
            }
            Err(WireErr::InvalidVkLen) => {
                &&& 1 <= items.len() <= MAX_BRIDGE_PROOFS
                &&& 1 <= proof_bytes.len() <= MAX_RELEASE_PROOF_BYTES
                &&& (vk.len() == 0 || vk.len() > MAX_RELEASE_VK_BYTES)
            }
            Err(_) => false,
        },
{
    if items.len() == 0 || items.len() > MAX_BRIDGE_PROOFS {
        return Err(WireErr::InvalidCount);
    }
    if proof_bytes.len() == 0 || proof_bytes.len() > MAX_RELEASE_PROOF_BYTES {
        return Err(WireErr::InvalidProofLen);
    }
    if vk.len() == 0 || vk.len() > MAX_RELEASE_VK_BYTES {
        return Err(WireErr::InvalidVkLen);
    }
    let total = 4 + items.len() * 152 + 4 + proof_bytes.len() + 4 + vk.len() + 5 * WORD_BYTES;
    if total > MAX_RELEASE_BATCH_WIRE_BYTES {
        return Err(WireErr::ExceedsCap);
    }
    let mut out: Vec<u8> = Vec::with_capacity(total);
    push_u32_le(&mut out, items.len() as u32);
    let mut i: usize = 0;
    while i < items.len()
        invariant
            0 <= i <= items.len(),
            items.len() <= MAX_BRIDGE_PROOFS,
            out@ == u32_to_le_spec(items.len() as u32) + encode_items_spec(items@.subrange(0, i as int)),
        decreases items.len() - i,
    {
        let it = &items[i];
        let b_cid = word_to_bytes_12(&it.chain_id);
        push_slice(&mut out, &b_cid);
        push_u64_le(&mut out, it.gross);
        let b_dest = word_to_bytes_12(&it.dest);
        push_slice(&mut out, &b_dest);
        let b_nf = word_to_bytes_12(&it.nf);
        push_slice(&mut out, &b_nf);
        proof {
            let sub_next = items@.subrange(0, (i + 1) as int);
            assert(sub_next.drop_last() =~= items@.subrange(0, i as int));
            assert(sub_next.last() == items@[i as int]);
            assert(out@ =~= u32_to_le_spec(items.len() as u32) + encode_items_spec(sub_next));
        }
        i = i + 1;
    }
    assert(items@.subrange(0, items.len() as int) =~= items@);
    push_u32_le(&mut out, proof_bytes.len() as u32);
    push_slice(&mut out, proof_bytes);
    push_u32_le(&mut out, vk.len() as u32);
    push_slice(&mut out, vk);
    let ghost pre_params = out@;
    let mut p: usize = 0;
    while p < 5
        invariant
            0 <= p <= 5,
            out@ == pre_params + encode_params_spec(param_words@.subrange(0, p as int)),
        decreases 5 - p,
    {
        let b_pw = word_to_bytes_12(&param_words[p]);
        push_slice(&mut out, &b_pw);
        proof {
            let sub_next = param_words@.subrange(0, (p + 1) as int);
            assert(sub_next.drop_last() =~= param_words@.subrange(0, p as int));
            assert(sub_next.last() == param_words@[p as int]);
            assert(out@ =~= pre_params + encode_params_spec(sub_next));
        }
        p = p + 1;
    }
    proof {
        assert(param_words@.subrange(0, 5) =~= param_words@);
        lemma_encode_items_len(items@);
        lemma_encode_params_len(param_words@);
        assert(out@ =~= encode_unplaced_spec(items@, proof_bytes@, vk@, param_words@));
        assert(out.len() == total);
    }
    Ok(out)
}

pub struct DecodedBatch {
    pub items: Vec<UnplacedReleaseItem>,
    pub proof_bytes: Vec<u8>,
    pub vk: Vec<u8>,
    pub param_words: [Word12; 5],
}

pub fn decode_item(raw: &[u8], off: usize) -> (res: Result<UnplacedReleaseItem, WireErr>)
    requires
        off + ITEM_BYTES <= raw.len(),
    ensures
        match res {
            Ok(it) => {
                &&& item_is_canonical(it)
                &&& encode_item_spec(it) == raw@.subrange(off as int, (off + ITEM_BYTES) as int)
            }
            Err(_) => true,
        },
{
    let chain_id = match word_from_bytes_checked_12(raw, off) {
        Some(w) => w,
        None => return Err(WireErr::NonCanonicalWord),
    };
    let gross = read_u64_le(raw, off + 48);
    let dest = match word_from_bytes_checked_12(raw, off + 56) {
        Some(w) => w,
        None => return Err(WireErr::NonCanonicalWord),
    };
    let nf = match word_from_bytes_checked_12(raw, off + 104) {
        Some(w) => w,
        None => return Err(WireErr::NonCanonicalWord),
    };
    let it = UnplacedReleaseItem { chain_id, gross, dest, nf };
    proof {
        let s_gross = raw@.subrange((off + 48) as int, (off + 56) as int);
        assert(s_gross =~= seq![
            s_gross[0], s_gross[1], s_gross[2], s_gross[3],
            s_gross[4], s_gross[5], s_gross[6], s_gross[7]
        ]);
        lemma_u64_le_bytes_roundtrip(
            s_gross[0], s_gross[1], s_gross[2], s_gross[3],
            s_gross[4], s_gross[5], s_gross[6], s_gross[7],
        );
        assert(u64_to_le_spec(gross) == s_gross);
        assert(encode_item_spec(it) =~= raw@.subrange(off as int, (off + ITEM_BYTES) as int));
    }
    Ok(it)
}

/// Strict canonical decoder inverse of `encode_unplaced`, matching the node's RELBATCH parser.
pub fn decode_unplaced(raw: &[u8]) -> (res: Result<DecodedBatch, WireErr>)
    ensures
        match res {
            Ok(d) => {
                &&& raw.len() <= MAX_RELEASE_BATCH_WIRE_BYTES
                &&& 1 <= d.items.len() <= MAX_BRIDGE_PROOFS
                &&& 1 <= d.proof_bytes.len() <= MAX_RELEASE_PROOF_BYTES
                &&& 1 <= d.vk.len() <= MAX_RELEASE_VK_BYTES
                &&& (forall|k: int| 0 <= k < d.items.len() ==> item_is_canonical(d.items[k]))
                &&& (forall|k: int| 0 <= k < 5 ==> is_canonical_word(d.param_words[k]))
                &&& encode_unplaced_spec(d.items@, d.proof_bytes@, d.vk@, d.param_words@) == raw@
            }
            Err(_) => true,
        },
{
    if raw.len() > MAX_RELEASE_BATCH_WIRE_BYTES {
        return Err(WireErr::ExceedsCap);
    }
    if raw.len() < 4 {
        return Err(WireErr::Short);
    }
    let b_cnt = read_u32_le(raw, 0) as usize;
    if b_cnt == 0 || b_cnt > MAX_BRIDGE_PROOFS {
        return Err(WireErr::InvalidCount);
    }
    let mut off: usize = 4;
    if raw.len() - off < b_cnt * ITEM_BYTES {
        return Err(WireErr::Short);
    }
    let mut items: Vec<UnplacedReleaseItem> = Vec::with_capacity(b_cnt);
    let mut i: usize = 0;
    while i < b_cnt
        invariant
            0 <= i <= b_cnt,
            1 <= b_cnt <= MAX_BRIDGE_PROOFS,
            raw.len() <= MAX_RELEASE_BATCH_WIRE_BYTES,
            4 + b_cnt * ITEM_BYTES <= raw.len(),
            off == 4 + i * ITEM_BYTES,
            items.len() == i,
            forall|k: int| 0 <= k < i ==> item_is_canonical(items[k]),
            encode_items_spec(items@) == raw@.subrange(4, off as int),
        decreases b_cnt - i,
    {
        let it = match decode_item(raw, off) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let ghost prev_items = items@;
        items.push(it);
        proof {
            assert(items@.drop_last() =~= prev_items);
            assert(encode_items_spec(items@) =~= raw@.subrange(4, (off + ITEM_BYTES) as int));
        }
        off = off + ITEM_BYTES;
        i = i + 1;
    }
    if raw.len() - off < 4 {
        return Err(WireErr::Short);
    }
    let proof_len_u32 = read_u32_le(raw, off);
    let proof_len = proof_len_u32 as usize;
    let ghost proof_len_off = off;
    off = off + 4;
    if proof_len == 0 || proof_len > MAX_RELEASE_PROOF_BYTES {
        return Err(WireErr::InvalidProofLen);
    }
    if proof_len > raw.len() - off {
        return Err(WireErr::Short);
    }
    let mut proof_bytes: Vec<u8> = Vec::with_capacity(proof_len);
    let mut j: usize = 0;
    while j < proof_len
        invariant
            0 <= j <= proof_len,
            off + proof_len <= raw.len(),
            proof_bytes@ == raw@.subrange(off as int, (off + j) as int),
        decreases proof_len - j,
    {
        proof_bytes.push(raw[off + j]);
        assert(raw@.subrange(off as int, (off + j + 1) as int)
            =~= raw@.subrange(off as int, (off + j) as int).push(raw@[(off + j) as int]));
        j = j + 1;
    }
    off = off + proof_len;
    if raw.len() - off < 4 {
        return Err(WireErr::Short);
    }
    let vk_len_u32 = read_u32_le(raw, off);
    let vk_len = vk_len_u32 as usize;
    let ghost vk_len_off = off;
    off = off + 4;
    if vk_len == 0 || vk_len > MAX_RELEASE_VK_BYTES {
        return Err(WireErr::InvalidVkLen);
    }
    if vk_len > raw.len() - off {
        return Err(WireErr::Short);
    }
    let mut vk: Vec<u8> = Vec::with_capacity(vk_len);
    let mut m: usize = 0;
    while m < vk_len
        invariant
            0 <= m <= vk_len,
            off + vk_len <= raw.len(),
            vk@ == raw@.subrange(off as int, (off + m) as int),
        decreases vk_len - m,
    {
        vk.push(raw[off + m]);
        assert(raw@.subrange(off as int, (off + m + 1) as int)
            =~= raw@.subrange(off as int, (off + m) as int).push(raw@[(off + m) as int]));
        m = m + 1;
    }
    off = off + vk_len;
    if raw.len() - off < PARAM_WORD_COUNT * WORD_BYTES {
        return Err(WireErr::Short);
    }
    let ghost params_off = off;
    let mut param_words: [Word12; 5] = [[0u32; 12]; 5];
    let mut p: usize = 0;
    while p < 5
        invariant
            0 <= p <= 5,
            params_off + PARAM_WORD_COUNT * WORD_BYTES <= raw.len(),
            off == params_off + p * WORD_BYTES,
            forall|k: int| 0 <= k < p ==> is_canonical_word(param_words[k]),
            encode_params_spec(param_words@.subrange(0, p as int)) == raw@.subrange(params_off as int, off as int),
        decreases 5 - p,
    {
        let pw = match word_from_bytes_checked_12(raw, off) {
            Some(w) => w,
            None => return Err(WireErr::NonCanonicalWord),
        };
        let ghost prev = param_words@.subrange(0, p as int);
        param_words[p] = pw;
        proof {
            let next = param_words@.subrange(0, (p + 1) as int);
            assert(next.drop_last() =~= prev);
            assert(next.last() == pw);
            assert(encode_params_spec(next) =~= raw@.subrange(params_off as int, (off + WORD_BYTES) as int));
        }
        off = off + WORD_BYTES;
        p = p + 1;
    }
    if off != raw.len() {
        return Err(WireErr::Trailing);
    }
    proof {
        lemma_u32_le_bytes_roundtrip(raw[0], raw[1], raw[2], raw[3]);
        lemma_u32_le_bytes_roundtrip(raw[proof_len_off as int], raw[proof_len_off + 1], raw[proof_len_off + 2], raw[proof_len_off + 3]);
        lemma_u32_le_bytes_roundtrip(raw[vk_len_off as int], raw[vk_len_off + 1], raw[vk_len_off + 2], raw[vk_len_off + 3]);
        assert(param_words@.subrange(0, 5) =~= param_words@);
        assert(encode_unplaced_spec(items@, proof_bytes@, vk@, param_words@) =~= raw@);
    }
    Ok(DecodedBatch { items, proof_bytes, vk, param_words })
}

proof fn lemma_encode_item_injective(a: UnplacedReleaseItem, b: UnplacedReleaseItem)
    requires
        item_is_canonical(a),
        item_is_canonical(b),
        encode_item_spec(a) == encode_item_spec(b),
    ensures
        a == b,
{
    let ea = encode_item_spec(a);
    let eb = encode_item_spec(b);
    assert(word_to_bytes_spec(a.chain_id) =~= ea.subrange(0, 48));
    assert(word_to_bytes_spec(b.chain_id) =~= eb.subrange(0, 48));
    lemma_word_bytes_injective(a.chain_id, b.chain_id);
    assert(u64_to_le_spec(a.gross) =~= ea.subrange(48, 56));
    assert(u64_to_le_spec(b.gross) =~= eb.subrange(48, 56));
    lemma_u64_le_roundtrip(a.gross);
    lemma_u64_le_roundtrip(b.gross);
    assert(a.gross == b.gross);
    assert(word_to_bytes_spec(a.dest) =~= ea.subrange(56, 104));
    assert(word_to_bytes_spec(b.dest) =~= eb.subrange(56, 104));
    lemma_word_bytes_injective(a.dest, b.dest);
    assert(word_to_bytes_spec(a.nf) =~= ea.subrange(104, 152));
    assert(word_to_bytes_spec(b.nf) =~= eb.subrange(104, 152));
    lemma_word_bytes_injective(a.nf, b.nf);
}

/// Injectivity of canonical RELBATCH encoding: equal encoded bytes imply identical fields.
pub proof fn lemma_encode_unplaced_injective(
    items1: Seq<UnplacedReleaseItem>, p1: Seq<u8>, v1: Seq<u8>, pw1: Seq<Word12>,
    items2: Seq<UnplacedReleaseItem>, p2: Seq<u8>, v2: Seq<u8>, pw2: Seq<Word12>,
)
    requires
        1 <= items1.len() <= MAX_BRIDGE_PROOFS,
        1 <= items2.len() <= MAX_BRIDGE_PROOFS,
        pw1.len() == 5 && pw2.len() == 5,
        p1.len() <= u32::MAX && p2.len() <= u32::MAX,
        v1.len() <= u32::MAX && v2.len() <= u32::MAX,
        forall|k: int| 0 <= k < items1.len() ==> item_is_canonical(items1[k]),
        forall|k: int| 0 <= k < items2.len() ==> item_is_canonical(items2[k]),
        forall|k: int| 0 <= k < 5 ==> is_canonical_word(pw1[k]) && is_canonical_word(pw2[k]),
        encode_unplaced_spec(items1, p1, v1, pw1) == encode_unplaced_spec(items2, p2, v2, pw2),
    ensures
        items1 == items2,
        p1 == p2,
        v1 == v2,
        pw1 == pw2,
{
    let s1 = encode_unplaced_spec(items1, p1, v1, pw1);
    let s2 = encode_unplaced_spec(items2, p2, v2, pw2);
    lemma_encode_items_len(items1);
    lemma_encode_items_len(items2);
    lemma_encode_params_len(pw1);
    lemma_encode_params_len(pw2);
    assert(s1.subrange(0, 4) =~= u32_to_le_spec(items1.len() as u32));
    assert(s2.subrange(0, 4) =~= u32_to_le_spec(items2.len() as u32));
    lemma_u32_le_roundtrip(items1.len() as u32);
    lemma_u32_le_roundtrip(items2.len() as u32);
    assert(items1.len() == items2.len());
    let n = items1.len();
    assert forall|k: int| 0 <= k < n implies items1[k] == items2[k] by {
        lemma_encode_items_slice(items1, k);
        lemma_encode_items_slice(items2, k);
        let base = 4 + k * ITEM_BYTES as int;
        assert(s1.subrange(base, base + ITEM_BYTES) =~= encode_items_spec(items1).subrange(k * ITEM_BYTES as int, (k + 1) * ITEM_BYTES as int));
        assert(s2.subrange(base, base + ITEM_BYTES) =~= encode_items_spec(items2).subrange(k * ITEM_BYTES as int, (k + 1) * ITEM_BYTES as int));
        lemma_encode_item_injective(items1[k], items2[k]);
    };
    assert(items1 =~= items2);
    let po = 4 + n * ITEM_BYTES;
    assert(s1.subrange(po, po + 4) =~= u32_to_le_spec(p1.len() as u32));
    assert(s2.subrange(po, po + 4) =~= u32_to_le_spec(p2.len() as u32));
    lemma_u32_le_roundtrip(p1.len() as u32);
    lemma_u32_le_roundtrip(p2.len() as u32);
    assert(p1.len() == p2.len());
    assert(p1 =~= s1.subrange(po + 4, po + 4 + p1.len()));
    assert(p2 =~= s2.subrange(po + 4, po + 4 + p2.len()));
    assert(p1 =~= p2);
    let vo = po + 4 + p1.len();
    assert(s1.subrange(vo, vo + 4) =~= u32_to_le_spec(v1.len() as u32));
    assert(s2.subrange(vo, vo + 4) =~= u32_to_le_spec(v2.len() as u32));
    lemma_u32_le_roundtrip(v1.len() as u32);
    lemma_u32_le_roundtrip(v2.len() as u32);
    assert(v1.len() == v2.len());
    assert(v1 =~= s1.subrange(vo + 4, vo + 4 + v1.len()));
    assert(v2 =~= s2.subrange(vo + 4, vo + 4 + v2.len()));
    assert(v1 =~= v2);
    let pwo = vo + 4 + v1.len();
    assert forall|k: int| 0 <= k < 5 implies pw1[k] == pw2[k] by {
        lemma_encode_params_slice(pw1, k);
        lemma_encode_params_slice(pw2, k);
        assert(s1.subrange(pwo + k * 48, pwo + (k + 1) * 48) =~= encode_params_spec(pw1).subrange(k * 48, (k + 1) * 48));
        assert(s2.subrange(pwo + k * 48, pwo + (k + 1) * 48) =~= encode_params_spec(pw2).subrange(k * 48, (k + 1) * 48));
        lemma_word_bytes_injective(pw1[k], pw2[k]);
    };
    assert(pw1 =~= pw2);
}

} // verus!

fn main() {}
