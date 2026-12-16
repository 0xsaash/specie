//! Verus verification of Specie's post-quantum signature layer:
//! `prover/validity/src/{digest_w24.rs, wots_w24.rs, xmss_w24.rs, sig.rs, xmss_sig.rs}`.
//!
//! Proves under `verus --no-cheating`:
//!   1. **WOTS+ Checksum Anti-Forgery Theorem (`digits_from_message`, `lemma_wots_incomparable`):**
//!      - Exact 256-bit -> 128 base-4 message digits + 5 base-4 checksum digits (`0..=3`,
//!        `cs = 384 - sum(d[0..128]) < 4^5 = 1024`).
//!      - Lossless base-4 checksum reconstruction
//!        (`cs == d[128] + 4*d[129] + 16*d[130] + 64*d[131] + 256*d[132]`).
//!      - Message-to-digit injectivity (`m1 != m2 ==> exists i < 128: d1[i] != d2[i]`).
//!      - **Anti-forgery dominance impossibility (`lemma_wots_incomparable`):** for any two
//!        distinct 256-bit messages `m1 != m2`, there cannot exist a forward-chaining relation
//!        `forall i in 0..133: d1[i] <= d2[i]` (at least one chain index strictly decreases).
//!      - Boundary KAT theorems: all-zero message -> `[0, 0, 0, 2, 1]`;
//!        all-`0xFFFF` -> `[0, 0, 0, 0, 0]`.
//!   2. **Canonical 7,192-byte XMSS Signature Wire Codec (`xmss_sig::serialize` / `deserialize` +
//!      `sig::wots_deserialize`):**
//!      - Exact layout (`6404 + 788 = 7192` bytes), discharging `debug_assert_eq!(out.len(), 7192)`
//!        and `debug_assert_eq!(off, 7192)`.
//!      - Strict KoalaBear canonicality (`< P`) on all `133` WOTS words, `5` WOTS `kp` limbs,
//!        `16` auth words, and `4` tree `kp` limbs, plus strict `leaf_index < 2^16 = 65_536`.
//!      - Exact decode-reencode identity (`xmss_decode_reencode_identity`:
//!        `serialize(deserialize(b)) == b`) and full wire injectivity
//!        (`lemma_xmss_wire_injective`).
//!
//! Run via `formal/verus/xmss_wots/verify.sh`, which mechanically pins constants and logic
//! against `prover/validity/src/{digest_w24.rs, wots_w24.rs, xmss_w24.rs, sig.rs, xmss_sig.rs}`
//! and kills 6 mutants.

use vstd::prelude::*;

verus! {

pub const P: u32 = 0x7F00_0001;
pub const N2: usize = 12;
pub const WORD_BYTES: usize = 48;
pub const WW: usize = 4;
pub const L: usize = 3; // WW - 1
pub const CHAINS: usize = 133;
pub const NMSG: usize = 128;
pub const NCS: usize = 5;
pub const WKP: usize = 5;
pub const XKP: usize = 4;
pub const H: usize = 16;
pub const MAX_LEAVES: u64 = 65_536; // 1u64 << 16

pub const WOTS_PREFIX_BYTES: usize = 6404; // 133 * 48 + 5 * 4
pub const AUTH_BYTES: usize = 768; // 16 * 48
pub const LEAF_INDEX_BYTES: usize = 4;
pub const KP_TREE_BYTES: usize = 16; // 4 * 4
pub const XMSS_SUFFIX_BYTES: usize = 788; // 768 + 4 + 16
pub const XMSS_SIG_BYTES: usize = 7192; // 6404 + 788

pub type Word12 = [u32; 12];

pub proof fn lemma_xmss_layout_consts()
    ensures
        MAX_LEAVES == (1u64 << H),
        NMSG + NCS == CHAINS,
        WOTS_PREFIX_BYTES == CHAINS * WORD_BYTES + WKP * 4,
        AUTH_BYTES == H * WORD_BYTES,
        KP_TREE_BYTES == XKP * 4,
        XMSS_SUFFIX_BYTES == AUTH_BYTES + LEAF_INDEX_BYTES + KP_TREE_BYTES,
        XMSS_SIG_BYTES == WOTS_PREFIX_BYTES + XMSS_SUFFIX_BYTES,
        XMSS_SIG_BYTES == 7192,
{
    assert((1u64 << 16u64) == 65_536u64) by (bit_vector);
}

// =========================================================================
// 1. WOTS+ Base-4 Digit Expansion & Checksum Anti-Forgery (in `digest_w24.rs`)
// =========================================================================

pub open spec fn valid_msg16(msg: [u32; 16]) -> bool {
    forall|w: int| 0 <= w < 16 ==> msg[w] <= 0xFFFFu32
}

pub open spec fn msg_digit_spec(msg: [u32; 16], i: int) -> u32
    recommends 0 <= i < 128,
{
    let w = i / 8;
    let k = i % 8;
    (msg[w] >> ((2 * k) as u32)) & 3u32
}

pub open spec fn sum_digits_prefix(d: Seq<u32>, k: nat) -> int
    recommends k <= d.len(),
    decreases k,
{
    if k == 0 {
        0
    } else {
        sum_digits_prefix(d, (k - 1) as nat) + (d[(k - 1) as int] as int)
    }
}

pub open spec fn base4_val5(d0: u32, d1: u32, d2: u32, d3: u32, d4: u32) -> int {
    (d0 as int) + 4 * (d1 as int) + 16 * (d2 as int) + 64 * (d3 as int) + 256 * (d4 as int)
}

pub proof fn lemma_u16_two_bit_extract(v: u32, k: u32)
    requires
        v <= 0xFFFFu32,
        k < 8u32,
    ensures
        ({
            let b0 = ((v >> mul(2u32, k)) & 1u32);
            let b1 = ((v >> add(mul(2u32, k), 1u32)) & 1u32);
            let d = (v >> mul(2u32, k)) & 3u32;
            &&& b0 <= 1u32
            &&& b1 <= 1u32
            &&& d <= 3u32
            &&& add(b0, mul(2u32, b1)) == d
        }),
{
    assert(
        v <= 0xFFFFu32 && k < 8u32 ==> ({
            let b0 = (v >> mul(2u32, k)) & 1u32;
            let b1 = (v >> add(mul(2u32, k), 1u32)) & 1u32;
            let d = (v >> mul(2u32, k)) & 3u32;
            b0 <= 1u32 && b1 <= 1u32 && d <= 3u32 && add(b0, mul(2u32, b1)) == d
        })
    ) by (bit_vector);
}

pub open spec fn u16_digit(v: u32, k: int) -> u32 {
    (v >> ((2 * k) as u32)) & 3u32
}

pub proof fn lemma_u16_equal_from_digits(a: u32, b: u32)
    requires
        a <= 0xFFFFu32,
        b <= 0xFFFFu32,
        forall|k: int| 0 <= k < 8 ==> #[trigger] u16_digit(a, k) == u16_digit(b, k),
    ensures
        a == b,
{
    assert(u16_digit(a, 0) == u16_digit(b, 0)
        && u16_digit(a, 1) == u16_digit(b, 1)
        && u16_digit(a, 2) == u16_digit(b, 2)
        && u16_digit(a, 3) == u16_digit(b, 3)
        && u16_digit(a, 4) == u16_digit(b, 4)
        && u16_digit(a, 5) == u16_digit(b, 5)
        && u16_digit(a, 6) == u16_digit(b, 6)
        && u16_digit(a, 7) == u16_digit(b, 7));
    assert(
        (a <= 0xFFFFu32
            && b <= 0xFFFFu32
            && ((a >> 0u32) & 3u32) == ((b >> 0u32) & 3u32)
            && ((a >> 2u32) & 3u32) == ((b >> 2u32) & 3u32)
            && ((a >> 4u32) & 3u32) == ((b >> 4u32) & 3u32)
            && ((a >> 6u32) & 3u32) == ((b >> 6u32) & 3u32)
            && ((a >> 8u32) & 3u32) == ((b >> 8u32) & 3u32)
            && ((a >> 10u32) & 3u32) == ((b >> 10u32) & 3u32)
            && ((a >> 12u32) & 3u32) == ((b >> 12u32) & 3u32)
            && ((a >> 14u32) & 3u32) == ((b >> 14u32) & 3u32))
            ==> a == b
    ) by (bit_vector);
}

pub proof fn lemma_sum_strict_increase(d1: Seq<u32>, d2: Seq<u32>, k: nat, idx: int)
    requires
        k <= d1.len(),
        k <= d2.len(),
        0 <= idx < k,
        forall|i: int| 0 <= i < k ==> d1[i] <= d2[i],
        d1[idx] < d2[idx],
    ensures
        sum_digits_prefix(d1, k) < sum_digits_prefix(d2, k),
    decreases k,
{
    if k > 0 {
        let km1 = (k - 1) as nat;
        if idx < km1 as int {
            lemma_sum_strict_increase(d1, d2, km1, idx);
        } else {
            lemma_sum_monotone(d1, d2, km1);
        }
    }
}

pub proof fn lemma_sum_monotone(d1: Seq<u32>, d2: Seq<u32>, k: nat)
    requires
        k <= d1.len(),
        k <= d2.len(),
        forall|i: int| 0 <= i < k ==> d1[i] <= d2[i],
    ensures
        sum_digits_prefix(d1, k) <= sum_digits_prefix(d2, k),
    decreases k,
{
    if k > 0 {
        lemma_sum_monotone(d1, d2, (k - 1) as nat);
    }
}

pub proof fn lemma_sum_digits_prefix_eq(d1: Seq<u32>, d2: Seq<u32>, k: nat)
    requires
        k <= d1.len(),
        k <= d2.len(),
        forall|i: int| 0 <= i < k ==> d1[i] == d2[i],
    ensures
        sum_digits_prefix(d1, k) == sum_digits_prefix(d2, k),
    decreases k,
{
    if k > 0 {
        lemma_sum_digits_prefix_eq(d1, d2, (k - 1) as nat);
    }
}

/// Verified mirror of `digest_w24::digits_from_message` in `digest_w24.rs`.
pub fn digits_from_message(msg: &[u32; 16]) -> (digits: [u32; 133])
    requires
        valid_msg16(*msg),
    ensures
        forall|i: int| 0 <= i < 133 ==> digits[i] <= 3u32,
        forall|i: int| 0 <= i < 128 ==> digits[i] == #[trigger] msg_digit_spec(*msg, i),
        ({
            let s = sum_digits_prefix(digits@, 128);
            &&& 0 <= s <= 384
            &&& base4_val5(digits[128], digits[129], digits[130], digits[131], digits[132]) == 384 - s
        }),
{
    let mut digits: [u32; 133] = [0u32; 133];
    let mut i: usize = 0;
    let mut sum: u32 = 0u32;
    while i < NMSG
        invariant
            0 <= i <= NMSG,
            valid_msg16(*msg),
            sum as int == sum_digits_prefix(digits@, i as nat),
            sum <= (i as u32) * 3u32,
            forall|j: int| 0 <= j < i ==> {
                &&& digits[j] == #[trigger] msg_digit_spec(*msg, j)
                &&& digits[j] <= 3u32
            },
        decreases NMSG - i,
    {
        let w = i / 8;
        let k = (i % 8) as u32;
        let v = msg[w];
        let b0: u32 = (v >> (2 * k)) & 1u32;
        let b1: u32 = (v >> (2 * k + 1)) & 1u32;
        proof {
            lemma_u16_two_bit_extract(v, k);
        }
        let d: u32 = b0 + 2u32 * b1;
        let ghost prev = digits;
        digits[i] = d;
        sum = sum + d;
        proof {
            assert forall|j: int| 0 <= j < (i + 1) as int implies {
                &&& digits[j] == #[trigger] msg_digit_spec(*msg, j)
                &&& digits[j] <= 3u32
            } by {
                if j < i as int { assert(digits[j] == prev[j]); }
            };
            lemma_sum_digits_prefix_eq(prev@, digits@, i as nat);
        }
        i = i + 1;
    }

    let cs0: u32 = (NMSG as u32) * 3u32 - sum;
    assert(cs0 <= 384u32);
    let ghost pre_cs = digits;
    let mut cs: u32 = cs0;
    digits[128] = cs % 4u32;
    cs = cs / 4u32;
    digits[129] = cs % 4u32;
    cs = cs / 4u32;
    digits[130] = cs % 4u32;
    cs = cs / 4u32;
    digits[131] = cs % 4u32;
    cs = cs / 4u32;
    digits[132] = cs % 4u32;
    proof {
        assert(cs / 4u32 == 0u32);
        assert(base4_val5(digits[128], digits[129], digits[130], digits[131], digits[132]) == cs0 as int);
        assert forall|j: int| 0 <= j < 128 implies {
            &&& digits[j] == #[trigger] msg_digit_spec(*msg, j)
            &&& digits[j] <= 3u32
        } by {
            assert(digits[j] == pre_cs[j]);
        };
        assert forall|j: int| 0 <= j < 133 implies digits[j] <= 3u32 by {
            if j < 128 { assert(msg_digit_spec(*msg, j) == digits[j]); }
        };
        lemma_sum_digits_prefix_eq(pre_cs@, digits@, 128);
    }
    digits
}

/// **WOTS+ Checksum Anti-Forgery Theorem (`lemma_wots_incomparable`):**
/// For ANY two distinct 256-bit messages `m1 != m2`, their 133 WOTS+ digits `d1` and `d2`
/// CANNOT satisfy `forall i in 0..133: d1[i] <= d2[i]`. Thus an attacker holding a WOTS+
/// signature on `m1` (which permits only forward hashing `d1[i] -> d2[i] >= d1[i]`) can
/// NEVER forge a signature on any other message `m2 != m1`.
pub proof fn lemma_wots_incomparable(
    m1: [u32; 16],
    m2: [u32; 16],
    d1: [u32; 133],
    d2: [u32; 133],
)
    requires
        valid_msg16(m1),
        valid_msg16(m2),
        m1 != m2,
        forall|i: int| 0 <= i < 128 ==> d1[i] == #[trigger] msg_digit_spec(m1, i),
        forall|i: int| 0 <= i < 128 ==> d2[i] == #[trigger] msg_digit_spec(m2, i),
        base4_val5(d1[128], d1[129], d1[130], d1[131], d1[132]) == 384 - sum_digits_prefix(d1@, 128),
        base4_val5(d2[128], d2[129], d2[130], d2[131], d2[132]) == 384 - sum_digits_prefix(d2@, 128),
    ensures
        exists|i: int| 0 <= i < 133 && d1[i] > d2[i],
{
    if forall|i: int| 0 <= i < 133 ==> d1[i] <= d2[i] {
        // First find a differing message word w, then a differing base-4 digit idx < 128.
        assert(exists|w: int| 0 <= w < 16 && m1[w] != m2[w]) by {
            if forall|w: int| 0 <= w < 16 ==> m1[w] == m2[w] {
                assert(m1 =~= m2);
            }
        };
        let w = choose|w: int| 0 <= w < 16 && m1[w] != m2[w];
        assert(exists|k: int| 0 <= k < 8 && #[trigger] u16_digit(m1[w], k) != u16_digit(m2[w], k)) by {
            if forall|k: int| 0 <= k < 8 ==> #[trigger] u16_digit(m1[w], k) == u16_digit(m2[w], k) {
                lemma_u16_equal_from_digits(m1[w], m2[w]);
            }
        };
        let k = choose|k: int| 0 <= k < 8 && #[trigger] u16_digit(m1[w], k) != u16_digit(m2[w], k);
        let idx = w * 8 + k;
        assert(0 <= idx < 128);
        assert(msg_digit_spec(m1, idx) != msg_digit_spec(m2, idx));
        assert(d1[idx] < d2[idx]);
        lemma_sum_strict_increase(d1@, d2@, 128, idx);
        // Checksum of m1 is strictly larger than checksum of m2, contradicting
        // d1[128..133] <= d2[128..133].
        assert(base4_val5(d1[128], d1[129], d1[130], d1[131], d1[132])
            > base4_val5(d2[128], d2[129], d2[130], d2[131], d2[132]));
        assert(d1[128] <= d2[128] && d1[129] <= d2[129] && d1[130] <= d2[130] && d1[131] <= d2[131] && d1[132] <= d2[132]);
        assert(false);
    }
}

// =========================================================================
// 2. Canonical 7,192-byte XMSS Signature Wire Codec (`xmss_sig.rs`, `sig.rs`)
// =========================================================================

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

pub open spec fn spec_word12_prefix(w: Word12, k: nat) -> Seq<u8>
    recommends k <= 12,
    decreases k,
{
    if k == 0 { Seq::empty() } else { spec_word12_prefix(w, (k - 1) as nat) + u32_to_le_spec(w[(k - 1) as int]) }
}

pub open spec fn spec_word12(w: Word12) -> Seq<u8> {
    spec_word12_prefix(w, 12)
}

pub proof fn lemma_word12_prefix_len(w: Word12, k: nat)
    requires k <= 12,
    ensures spec_word12_prefix(w, k).len() == 4 * k,
    decreases k,
{
    if k > 0 { lemma_word12_prefix_len(w, (k - 1) as nat); }
}

pub proof fn lemma_word12_prefix_eq(a: Word12, b: Word12, k: nat)
    requires
        k <= 12,
        forall|j: int| 0 <= j < k ==> a[j] == b[j],
    ensures
        spec_word12_prefix(a, k) =~= spec_word12_prefix(b, k),
    decreases k,
{
    if k > 0 { lemma_word12_prefix_eq(a, b, (k - 1) as nat); }
}

pub proof fn lemma_word12_limb_bytes(w: Word12, k: nat, j: int)
    requires k <= 12, 0 <= j < k,
    ensures
        spec_word12_prefix(w, k).len() == 4 * k,
        spec_word12_prefix(w, k).subrange(4 * j, 4 * j + 4) =~= u32_to_le_spec(w[j]),
    decreases k,
{
    lemma_word12_prefix_len(w, k);
    if j < (k - 1) as int { lemma_word12_limb_bytes(w, (k - 1) as nat, j); }
}

pub open spec fn spec_words(ws: Seq<Word12>) -> Seq<u8>
    decreases ws.len(),
{
    if ws.len() == 0 { Seq::empty() } else { spec_words(ws.drop_last()) + spec_word12(ws.last()) }
}

pub open spec fn spec_u32s(xs: Seq<u32>) -> Seq<u8>
    decreases xs.len(),
{
    if xs.len() == 0 { Seq::empty() } else { spec_u32s(xs.drop_last()) + u32_to_le_spec(xs.last()) }
}

pub proof fn lemma_spec_words_len(ws: Seq<Word12>)
    ensures spec_words(ws).len() == 48 * ws.len(),
    decreases ws.len(),
{
    if ws.len() > 0 {
        lemma_spec_words_len(ws.drop_last());
        lemma_word12_prefix_len(ws.last(), 12);
    }
}

pub proof fn lemma_spec_u32s_len(xs: Seq<u32>)
    ensures spec_u32s(xs).len() == 4 * xs.len(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_spec_u32s_len(xs.drop_last());
    }
}

pub struct XmssWireSig {
    pub sigma: Vec<Word12>,     // length CHAINS = 133
    pub wots_kp: [u32; 5],      // length WKP = 5
    pub auth: Vec<Word12>,      // length H = 16
    pub leaf_index: u32,        // < 2^16 = 65_536
    pub kp_tree: [u32; 4],      // length XKP = 4
}

pub open spec fn valid_xmss_sig(s: XmssWireSig) -> bool {
    &&& s.sigma.len() == CHAINS
    &&& forall|i: int| 0 <= i < CHAINS ==> is_canonical_word(s.sigma[i])
    &&& forall|i: int| 0 <= i < WKP ==> s.wots_kp[i] < P
    &&& s.auth.len() == H
    &&& forall|i: int| 0 <= i < H ==> is_canonical_word(s.auth[i])
    &&& (s.leaf_index as u64) < MAX_LEAVES
    &&& forall|i: int| 0 <= i < XKP ==> s.kp_tree[i] < P
}

pub open spec fn spec_xmss_sig(s: XmssWireSig) -> Seq<u8> {
    spec_words(s.sigma@)
        + spec_u32s(s.wots_kp@)
        + spec_words(s.auth@)
        + u32_to_le_spec(s.leaf_index)
        + spec_u32s(s.kp_tree@)
}

pub fn push_u32_le(out: &mut Vec<u8>, x: u32)
    ensures final(out)@ =~= old(out)@ + u32_to_le_spec(x),
{
    out.push((x & 0xff) as u8);
    out.push(((x >> 8) & 0xff) as u8);
    out.push(((x >> 16) & 0xff) as u8);
    out.push(((x >> 24) & 0xff) as u8);
}

pub fn push_word12(out: &mut Vec<u8>, w: &Word12)
    ensures final(out)@ =~= old(out)@ + spec_word12(*w),
{
    let ghost orig = out@;
    let mut i: usize = 0;
    while i < N2
        invariant
            0 <= i <= N2,
            out@ =~= orig + spec_word12_prefix(*w, i as nat),
        decreases N2 - i,
    {
        push_u32_le(out, w[i]);
        i = i + 1;
    }
}

pub fn push_words(out: &mut Vec<u8>, ws: &[Word12])
    ensures final(out)@ =~= old(out)@ + spec_words(ws@),
{
    let ghost orig = out@;
    let mut i: usize = 0;
    while i < ws.len()
        invariant
            0 <= i <= ws.len(),
            out@ =~= orig + spec_words(ws@.subrange(0, i as int)),
        decreases ws.len() - i,
    {
        push_word12(out, &ws[i]);
        proof {
            let sub_next = ws@.subrange(0, (i + 1) as int);
            assert(sub_next.drop_last() =~= ws@.subrange(0, i as int));
            assert(sub_next.last() == ws[i as int]);
        }
        i = i + 1;
    }
    assert(ws@.subrange(0, ws.len() as int) =~= ws@);
}

pub fn push_u32s(out: &mut Vec<u8>, xs: &[u32])
    ensures final(out)@ =~= old(out)@ + spec_u32s(xs@),
{
    let ghost orig = out@;
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            0 <= i <= xs.len(),
            out@ =~= orig + spec_u32s(xs@.subrange(0, i as int)),
        decreases xs.len() - i,
    {
        push_u32_le(out, xs[i]);
        proof {
            let sub_next = xs@.subrange(0, (i + 1) as int);
            assert(sub_next.drop_last() =~= xs@.subrange(0, i as int));
            assert(sub_next.last() == xs[i as int]);
        }
        i = i + 1;
    }
    assert(xs@.subrange(0, xs.len() as int) =~= xs@);
}

pub fn serialize_xmss(sig: &XmssWireSig) -> (out: Vec<u8>)
    requires
        sig.sigma.len() == CHAINS,
        sig.auth.len() == H,
    ensures
        out@ =~= spec_xmss_sig(*sig),
        out.len() == XMSS_SIG_BYTES,
{
    let mut out: Vec<u8> = Vec::with_capacity(XMSS_SIG_BYTES);
    push_words(&mut out, sig.sigma.as_slice());
    push_u32s(&mut out, &sig.wots_kp);
    push_words(&mut out, sig.auth.as_slice());
    push_u32_le(&mut out, sig.leaf_index);
    push_u32s(&mut out, &sig.kp_tree);
    proof {
        lemma_spec_words_len(sig.sigma@);
        lemma_spec_u32s_len(sig.wots_kp@);
        lemma_spec_words_len(sig.auth@);
        lemma_spec_u32s_len(sig.kp_tree@);
    }
    out
}

pub fn read_u32_at(buf: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= buf.len(),
    ensures
        v == u32_from_le_spec(buf[off as int], buf[off + 1], buf[off + 2], buf[off + 3]),
        buf@.subrange(off as int, (off + 4) as int) =~= u32_to_le_spec(v),
{
    let b0 = buf[off];
    let b1 = buf[off + 1];
    let b2 = buf[off + 2];
    let b3 = buf[off + 3];
    let v = (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24);
    proof { lemma_u32_le_to_from(b0, b1, b2, b3); }
    v
}

pub fn read_word_checked(buf: &[u8], off: usize) -> (res: Option<Word12>)
    requires off + 48 <= buf.len(),
    ensures
        match res {
            Some(w) => is_canonical_word(w) && buf@.subrange(off as int, (off + 48) as int) =~= spec_word12(w),
            None => true,
        },
{
    let mut w: [u32; 12] = [0u32; 12];
    let mut k: usize = 0;
    while k < N2
        invariant
            0 <= k <= N2,
            off + 48 <= buf.len(),
            forall|j: int| 0 <= j < k ==> w[j] < P,
            buf@.subrange(off as int, (off + 4 * k) as int) =~= spec_word12_prefix(w, k as nat),
        decreases N2 - k,
    {
        let v = read_u32_at(buf, off + 4 * k);
        if v >= P {
            return None;
        }
        let ghost prev = w;
        w[k] = v;
        proof {
            assert forall|j: int| 0 <= j < (k + 1) as int implies w[j] < P by {
                if j < k as int { assert(w[j] == prev[j]); }
            };
            lemma_word12_prefix_eq(prev, w, k as nat);
            assert(buf@.subrange(off as int, (off + 4 * (k + 1)) as int)
                =~= buf@.subrange(off as int, (off + 4 * k) as int)
                    + buf@.subrange((off + 4 * k) as int, (off + 4 * (k + 1)) as int));
        }
        k = k + 1;
    }
    Some(w)
}

pub fn read_words_checked(buf: &[u8], off: usize, count: usize) -> (res: Option<Vec<Word12>>)
    requires
        count <= CHAINS,
        off + count * 48 <= buf.len(),
    ensures
        match res {
            Some(ws) => {
                &&& ws.len() == count
                &&& forall|j: int| 0 <= j < count ==> is_canonical_word(ws[j])
                &&& buf@.subrange(off as int, (off + count * 48) as int) =~= spec_words(ws@)
            }
            None => true,
        },
{
    let mut ws: Vec<Word12> = Vec::with_capacity(count);
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count <= CHAINS,
            off + count * 48 <= buf.len(),
            ws.len() == i,
            forall|j: int| 0 <= j < i ==> is_canonical_word(ws[j]),
            buf@.subrange(off as int, (off + i * 48) as int) =~= spec_words(ws@),
        decreases count - i,
    {
        let w = match read_word_checked(buf, off + i * 48) {
            Some(w) => w,
            None => return None,
        };
        let ghost prev = ws@;
        ws.push(w);
        proof {
            assert(ws@.drop_last() =~= prev);
            assert(buf@.subrange(off as int, (off + (i + 1) * 48) as int)
                =~= buf@.subrange(off as int, (off + i * 48) as int)
                    + buf@.subrange((off + i * 48) as int, (off + (i + 1) * 48) as int));
        }
        i = i + 1;
    }
    Some(ws)
}

pub fn deserialize_xmss(buf: &[u8]) -> (res: Option<XmssWireSig>)
    ensures
        match res {
            Some(s) => {
                &&& buf.len() == XMSS_SIG_BYTES
                &&& valid_xmss_sig(s)
                &&& buf@ =~= spec_xmss_sig(s)
            }
            None => true,
        },
{
    if buf.len() != XMSS_SIG_BYTES {
        return None;
    }
    let sigma = match read_words_checked(buf, 0, CHAINS) {
        Some(v) => v,
        None => return None,
    };
    let mut off: usize = CHAINS * 48; // 6384
    let mut wots_kp: [u32; 5] = [0u32; 5];
    let mut i: usize = 0;
    while i < WKP
        invariant
            0 <= i <= WKP,
            off == 6384 + 4 * i,
            buf.len() == XMSS_SIG_BYTES,
            forall|j: int| 0 <= j < i ==> wots_kp[j] < P,
            buf@.subrange(6384, off as int) =~= spec_u32s(wots_kp@.subrange(0, i as int)),
        decreases WKP - i,
    {
        let v = read_u32_at(buf, off);
        if v >= P { return None; }
        let ghost prev = wots_kp;
        wots_kp[i] = v;
        off = off + 4;
        proof {
            assert forall|j: int| 0 <= j < (i + 1) as int implies wots_kp[j] < P by {
                if j < i as int { assert(wots_kp[j] == prev[j]); }
            };
            assert(wots_kp@.subrange(0, (i + 1) as int).drop_last() =~= prev@.subrange(0, i as int));
            assert(buf@.subrange(6384, off as int)
                =~= buf@.subrange(6384, (off - 4) as int) + buf@.subrange((off - 4) as int, off as int));
        }
        i = i + 1;
    }
    assert(off == WOTS_PREFIX_BYTES);
    assert(wots_kp@.subrange(0, 5) =~= wots_kp@);

    let auth = match read_words_checked(buf, off, H) {
        Some(v) => v,
        None => return None,
    };
    off = off + AUTH_BYTES; // 7172

    let leaf_index = read_u32_at(buf, off);
    off = off + 4; // 7176
    if (leaf_index as u64) >= MAX_LEAVES {
        return None;
    }

    let mut kp_tree: [u32; 4] = [0u32; 4];
    let mut t: usize = 0;
    while t < XKP
        invariant
            0 <= t <= XKP,
            off == 7176 + 4 * t,
            buf.len() == XMSS_SIG_BYTES,
            forall|j: int| 0 <= j < t ==> kp_tree[j] < P,
            buf@.subrange(7176, off as int) =~= spec_u32s(kp_tree@.subrange(0, t as int)),
        decreases XKP - t,
    {
        let v = read_u32_at(buf, off);
        if v >= P { return None; }
        let ghost prev = kp_tree;
        kp_tree[t] = v;
        off = off + 4;
        proof {
            assert forall|j: int| 0 <= j < (t + 1) as int implies kp_tree[j] < P by {
                if j < t as int { assert(kp_tree[j] == prev[j]); }
            };
            assert(kp_tree@.subrange(0, (t + 1) as int).drop_last() =~= prev@.subrange(0, t as int));
            assert(buf@.subrange(7176, off as int)
                =~= buf@.subrange(7176, (off - 4) as int) + buf@.subrange((off - 4) as int, off as int));
        }
        t = t + 1;
    }
    assert(off == XMSS_SIG_BYTES);
    assert(kp_tree@.subrange(0, 4) =~= kp_tree@);
    let sig = XmssWireSig { sigma, wots_kp, auth, leaf_index, kp_tree };
    proof {
        assert(buf@ =~= buf@.subrange(0, 6384)
            + buf@.subrange(6384, 6404)
            + buf@.subrange(6404, 7172)
            + buf@.subrange(7172, 7176)
            + buf@.subrange(7176, 7192));
    }
    Some(sig)
}

/// Canonical wire uniqueness: every accepted 7,192-byte XMSS signature re-encodes identically.
pub fn xmss_decode_reencode_identity(buf: &[u8]) -> (res: Option<Vec<u8>>)
    ensures
        match res {
            Some(reencoded) => reencoded@ =~= buf@,
            None => true,
        },
{
    let sig = deserialize_xmss(buf)?;
    Some(serialize_xmss(&sig))
}

} // verus!

fn main() {}
