//! Verus verification of `prover/validity/src/wallet_kdf.rs`:
//! wallet domain separation, HD path anti-aliasing, Bech32m polymod checksum
//! linearity & BIP-350 validity, 48-byte <-> 77-quintet `convertbits` bijection
//! (discharging `.expect("8->5 with pad never fails")` and proving non-zero pad
//! bit rejection), and full `encode_address` <-> `decode_address` round-trip
//! and injectivity.
//!
//! Run via `formal/verus/wallet_kdf/verify.sh`, which enforces the SHA-256 pin on
//! `prover/validity/src/wallet_kdf.rs`, checks zero trusted directives, runs
//! `verus --no-cheating`, and kills 6 negative mutation controls.

use vstd::prelude::*;

verus! {

pub const KB_P: u32 = 0x7f00_0001;

// Wallet domain tags (`wallet_kdf.rs:17-29`)
pub const DOM_WSK: u32 = 0x57_53_4b_30;
pub const DOM_WKP: u32 = 0x57_4b_50_30;
pub const DOM_DRV: u32 = 0x53_44_52_56;
pub const DOM_SALT: u32 = 0x57_53_4c_30;
pub const DOM_BNCE: u32 = 0x42_4e_43_45;
pub const DOM_RSALT: u32 = 0x52_53_4c_30;
pub const DOM_VLT: u32 = 0x56_4c_54_30;

// Consensus domain tags for disjointness audit
pub const DOM_POW: u32 = 0x5350_5057;
pub const DOM_DIGEST: u32 = 0x5350_5458;
pub const DOM_LAST_OUTPUT: u32 = 0x4C41_5354;
pub const DOM_NULLIFIER: u32 = 0x4E55_4C4C;
pub const DOM_HIST_LEAF: u32 = 0x484C_4541;
pub const DOM_HIST_NODE: u32 = 0x484E_4F44;
pub const DOM_HIST_BAG: u32 = 0x4842_4147;

pub const CHANGE_RECEIVE: u32 = 0;
pub const CHANGE_INTERNAL: u32 = 1;

pub const BECH32M_CONST: u32 = 0x2bc8_30a3;
pub const GEN0: u32 = 0x3b6a_57b2;
pub const GEN1: u32 = 0x2650_8e6d;
pub const GEN2: u32 = 0x1ea1_19fa;
pub const GEN3: u32 = 0x3d42_33dd;
pub const GEN4: u32 = 0x2a14_62b3;

pub type Word12 = [u32; 12];

// =========================================================================
// 1. Wallet domain-tag separation & HD path anti-aliasing
// =========================================================================

pub proof fn lemma_wallet_domain_tags_disjoint_and_canonical()
    ensures
        DOM_WSK < KB_P && DOM_WKP < KB_P && DOM_DRV < KB_P
            && DOM_SALT < KB_P && DOM_BNCE < KB_P && DOM_RSALT < KB_P && DOM_VLT < KB_P,
        // All 7 wallet tags pairwise distinct
        DOM_WSK != DOM_WKP && DOM_WSK != DOM_DRV && DOM_WSK != DOM_SALT
            && DOM_WSK != DOM_BNCE && DOM_WSK != DOM_RSALT && DOM_WSK != DOM_VLT,
        DOM_WKP != DOM_DRV && DOM_WKP != DOM_SALT && DOM_WKP != DOM_BNCE
            && DOM_WKP != DOM_RSALT && DOM_WKP != DOM_VLT,
        DOM_DRV != DOM_SALT && DOM_DRV != DOM_BNCE && DOM_DRV != DOM_RSALT && DOM_DRV != DOM_VLT,
        DOM_SALT != DOM_BNCE && DOM_SALT != DOM_RSALT && DOM_SALT != DOM_VLT,
        DOM_BNCE != DOM_RSALT && DOM_BNCE != DOM_VLT,
        DOM_RSALT != DOM_VLT,
        // Disjoint from all 7 consensus domain tags
        DOM_WSK != DOM_POW && DOM_WSK != DOM_DIGEST && DOM_WSK != DOM_LAST_OUTPUT
            && DOM_WSK != DOM_NULLIFIER && DOM_WSK != DOM_HIST_LEAF
            && DOM_WSK != DOM_HIST_NODE && DOM_WSK != DOM_HIST_BAG,
        DOM_WKP != DOM_POW && DOM_WKP != DOM_DIGEST && DOM_WKP != DOM_LAST_OUTPUT
            && DOM_WKP != DOM_NULLIFIER && DOM_WKP != DOM_HIST_LEAF
            && DOM_WKP != DOM_HIST_NODE && DOM_WKP != DOM_HIST_BAG,
        DOM_DRV != DOM_POW && DOM_DRV != DOM_DIGEST && DOM_DRV != DOM_LAST_OUTPUT
            && DOM_DRV != DOM_NULLIFIER && DOM_DRV != DOM_HIST_LEAF
            && DOM_DRV != DOM_HIST_NODE && DOM_DRV != DOM_HIST_BAG,
        DOM_SALT != DOM_POW && DOM_SALT != DOM_DIGEST && DOM_SALT != DOM_LAST_OUTPUT
            && DOM_SALT != DOM_NULLIFIER && DOM_SALT != DOM_HIST_LEAF
            && DOM_SALT != DOM_HIST_NODE && DOM_SALT != DOM_HIST_BAG,
        DOM_BNCE != DOM_POW && DOM_BNCE != DOM_DIGEST && DOM_BNCE != DOM_LAST_OUTPUT
            && DOM_BNCE != DOM_NULLIFIER && DOM_BNCE != DOM_HIST_LEAF
            && DOM_BNCE != DOM_HIST_NODE && DOM_BNCE != DOM_HIST_BAG,
        DOM_RSALT != DOM_POW && DOM_RSALT != DOM_DIGEST && DOM_RSALT != DOM_LAST_OUTPUT
            && DOM_RSALT != DOM_NULLIFIER && DOM_RSALT != DOM_HIST_LEAF
            && DOM_RSALT != DOM_HIST_NODE && DOM_RSALT != DOM_HIST_BAG,
        DOM_VLT != DOM_POW && DOM_VLT != DOM_DIGEST && DOM_VLT != DOM_LAST_OUTPUT
            && DOM_VLT != DOM_NULLIFIER && DOM_VLT != DOM_HIST_LEAF
            && DOM_VLT != DOM_HIST_NODE && DOM_VLT != DOM_HIST_BAG,
{
}

pub open spec fn canonical_word12(w: Word12) -> bool {
    forall|i: int| 0 <= i < 12 ==> w[i] < KB_P
}

pub open spec fn hd_path_word_spec(account: u32, change: u32, address_index: u32) -> Word12 {
    [DOM_DRV, account, change, address_index, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32]
}

/// Verified HD path guard (`wallet_kdf.rs:151-163`): rejects field-aliasing paths
/// (`account >= KB_P`, `address_index >= KB_P`, `change > 1`) and is strictly injective.
pub fn build_hd_path_word(account: u32, change: u32, address_index: u32) -> (res: Option<Word12>)
    ensures
        match res {
            Some(w) => {
                &&& account < KB_P
                &&& address_index < KB_P
                &&& change <= 1
                &&& canonical_word12(w)
                &&& w == hd_path_word_spec(account, change, address_index)
            }
            None => account >= KB_P || address_index >= KB_P || change > 1,
        },
{
    if account >= KB_P || address_index >= KB_P || change > 1 {
        return None;
    }
    Some([DOM_DRV, account, change, address_index, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32])
}

pub proof fn lemma_hd_path_injective(
    a1: u32, c1: u32, i1: u32,
    a2: u32, c2: u32, i2: u32,
)
    requires
        hd_path_word_spec(a1, c1, i1) == hd_path_word_spec(a2, c2, i2),
    ensures
        a1 == a2 && c1 == c2 && i1 == i2,
{
    let w1 = hd_path_word_spec(a1, c1, i1);
    let w2 = hd_path_word_spec(a2, c2, i2);
    assert(w1[1] == w2[1] && w1[2] == w2[2] && w1[3] == w2[3]);
}

// =========================================================================
// 2. Bech32m charset bijection & ASCII case normalization
// =========================================================================

pub open spec fn bech32_char_spec(v: u8) -> u8 {
    if v == 0 { b'q' }
    else if v == 1 { b'p' }
    else if v == 2 { b'z' }
    else if v == 3 { b'r' }
    else if v == 4 { b'y' }
    else if v == 5 { b'9' }
    else if v == 6 { b'x' }
    else if v == 7 { b'8' }
    else if v == 8 { b'g' }
    else if v == 9 { b'f' }
    else if v == 10 { b'2' }
    else if v == 11 { b't' }
    else if v == 12 { b'v' }
    else if v == 13 { b'd' }
    else if v == 14 { b'w' }
    else if v == 15 { b'0' }
    else if v == 16 { b's' }
    else if v == 17 { b'3' }
    else if v == 18 { b'j' }
    else if v == 19 { b'n' }
    else if v == 20 { b'5' }
    else if v == 21 { b'4' }
    else if v == 22 { b'k' }
    else if v == 23 { b'h' }
    else if v == 24 { b'c' }
    else if v == 25 { b'e' }
    else if v == 26 { b'6' }
    else if v == 27 { b'm' }
    else if v == 28 { b'u' }
    else if v == 29 { b'a' }
    else if v == 30 { b'7' }
    else { b'l' }
}

pub open spec fn bech32_val_spec(c: u8) -> Option<u8> {
    if c == b'q' { Some(0) }
    else if c == b'p' { Some(1) }
    else if c == b'z' { Some(2) }
    else if c == b'r' { Some(3) }
    else if c == b'y' { Some(4) }
    else if c == b'9' { Some(5) }
    else if c == b'x' { Some(6) }
    else if c == b'8' { Some(7) }
    else if c == b'g' { Some(8) }
    else if c == b'f' { Some(9) }
    else if c == b'2' { Some(10) }
    else if c == b't' { Some(11) }
    else if c == b'v' { Some(12) }
    else if c == b'd' { Some(13) }
    else if c == b'w' { Some(14) }
    else if c == b'0' { Some(15) }
    else if c == b's' { Some(16) }
    else if c == b'3' { Some(17) }
    else if c == b'j' { Some(18) }
    else if c == b'n' { Some(19) }
    else if c == b'5' { Some(20) }
    else if c == b'4' { Some(21) }
    else if c == b'k' { Some(22) }
    else if c == b'h' { Some(23) }
    else if c == b'c' { Some(24) }
    else if c == b'e' { Some(25) }
    else if c == b'6' { Some(26) }
    else if c == b'm' { Some(27) }
    else if c == b'u' { Some(28) }
    else if c == b'a' { Some(29) }
    else if c == b'7' { Some(30) }
    else if c == b'l' { Some(31) }
    else { None }
}

pub fn bech32_encode_char(v: u8) -> (c: u8)
    requires
        v < 32,
    ensures
        c == bech32_char_spec(v),
        bech32_val_spec(c) == Some(v),
        33 <= c <= 126,
        c != b'1',
        !(b'A' <= c && c <= b'Z'),
{
    match v {
        0 => b'q',  1 => b'p',  2 => b'z',  3 => b'r',
        4 => b'y',  5 => b'9',  6 => b'x',  7 => b'8',
        8 => b'g',  9 => b'f',  10 => b'2', 11 => b't',
        12 => b'v', 13 => b'd', 14 => b'w', 15 => b'0',
        16 => b's', 17 => b'3', 18 => b'j', 19 => b'n',
        20 => b'5', 21 => b'4', 22 => b'k', 23 => b'h',
        24 => b'c', 25 => b'e', 26 => b'6', 27 => b'm',
        28 => b'u', 29 => b'a', 30 => b'7', _ => b'l',
    }
}

pub fn bech32_decode_char(c: u8) -> (res: Option<u8>)
    ensures
        res == bech32_val_spec(c),
        match res {
            Some(v) => v < 32 && bech32_char_spec(v) == c,
            None => forall|v: u8| v < 32 ==> bech32_char_spec(v) != c,
        },
{
    match c {
        b'q' => Some(0),  b'p' => Some(1),  b'z' => Some(2),  b'r' => Some(3),
        b'y' => Some(4),  b'9' => Some(5),  b'x' => Some(6),  b'8' => Some(7),
        b'g' => Some(8),  b'f' => Some(9),  b'2' => Some(10), b't' => Some(11),
        b'v' => Some(12), b'd' => Some(13), b'w' => Some(14), b'0' => Some(15),
        b's' => Some(16), b'3' => Some(17), b'j' => Some(18), b'n' => Some(19),
        b'5' => Some(20), b'4' => Some(21), b'k' => Some(22), b'h' => Some(23),
        b'c' => Some(24), b'e' => Some(25), b'6' => Some(26), b'm' => Some(27),
        b'u' => Some(28), b'a' => Some(29), b'7' => Some(30), b'l' => Some(31),
        _ => None,
    }
}

pub proof fn lemma_bech32_charset_bijection(v1: u8, v2: u8)
    requires
        v1 < 32,
        v2 < 32,
    ensures
        bech32_val_spec(bech32_char_spec(v1)) == Some(v1),
        bech32_char_spec(v1) == bech32_char_spec(v2) ==> v1 == v2,
        bech32_char_spec(v1) != b'1',
        33 <= bech32_char_spec(v1) <= 126,
        !(b'A' <= bech32_char_spec(v1) && bech32_char_spec(v1) <= b'Z'),
{
}

// =========================================================================
// 3. Bech32m polymod & algebraic BIP-350 checksum soundness
// =========================================================================

pub open spec fn polymod_step_spec(chk: u32, v: u8) -> u32 {
    let top = chk >> 25u32;
    let c0 = ((chk & 0x01ff_ffffu32) << 5u32) ^ (v as u32);
    let c1 = if ((top >> 0u32) & 1u32) == 1u32 { c0 ^ GEN0 } else { c0 };
    let c2 = if ((top >> 1u32) & 1u32) == 1u32 { c1 ^ GEN1 } else { c1 };
    let c3 = if ((top >> 2u32) & 1u32) == 1u32 { c2 ^ GEN2 } else { c2 };
    let c4 = if ((top >> 3u32) & 1u32) == 1u32 { c3 ^ GEN3 } else { c3 };
    if ((top >> 4u32) & 1u32) == 1u32 { c4 ^ GEN4 } else { c4 }
}

pub open spec fn polymod_from_spec(init: u32, values: Seq<u8>) -> u32
    decreases values.len(),
{
    if values.len() == 0 {
        init
    } else {
        polymod_step_spec(polymod_from_spec(init, values.drop_last()), values.last())
    }
}

pub open spec fn bech32_polymod_spec(values: Seq<u8>) -> u32 {
    polymod_from_spec(1u32, values)
}

pub proof fn lemma_polymod_step_bounds_and_linearity(a: u32, b: u32, v1: u8, v2: u8)
    requires
        a < 0x4000_0000u32,
        b < 0x4000_0000u32,
        v1 < 32u8,
        v2 < 32u8,
    ensures
        polymod_step_spec(a, v1) < 0x4000_0000u32,
        polymod_step_spec(a ^ b, v1 ^ v2) == (polymod_step_spec(a, v1) ^ polymod_step_spec(b, v2)),
        (a == 0u32 && v1 != 0u8) ==> polymod_step_spec(a, v1) == (v1 as u32),
{
    assert(
        (a < 0x4000_0000u32 && b < 0x4000_0000u32 && v1 < 32u8 && v2 < 32u8) ==> ({
            let pa = polymod_step_spec(a, v1);
            let pb = polymod_step_spec(b, v2);
            let pab = polymod_step_spec(a ^ b, v1 ^ v2);
            pa < 0x4000_0000u32 && pab == (pa ^ pb) && ((a == 0u32 && v1 != 0u8) ==> pa == (v1 as u32))
        })
    ) by (bit_vector);
}

pub proof fn lemma_polymod_from_concat(init: u32, xs: Seq<u8>, ys: Seq<u8>)
    ensures
        polymod_from_spec(init, xs + ys) == polymod_from_spec(polymod_from_spec(init, xs), ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        let ys_init = ys.drop_last();
        assert((xs + ys).drop_last() =~= xs + ys_init);
        assert((xs + ys).last() == ys.last());
        lemma_polymod_from_concat(init, xs, ys_init);
    }
}

pub proof fn lemma_polymod_from_bounds(init: u32, xs: Seq<u8>)
    requires
        init < 0x4000_0000u32,
        forall|i: int| 0 <= i < xs.len() ==> xs[i] < 32u8,
    ensures
        polymod_from_spec(init, xs) < 0x4000_0000u32,
    decreases xs.len(),
{
    if xs.len() > 0 {
        let init_xs = xs.drop_last();
        assert forall|i: int| 0 <= i < init_xs.len() implies init_xs[i] < 32u8 by {
            assert(init_xs[i] == xs[i]);
        };
        lemma_polymod_from_bounds(init, init_xs);
        let prev = polymod_from_spec(init, init_xs);
        lemma_polymod_step_bounds_and_linearity(prev, 0u32, xs.last(), 0u8);
    }
}

pub proof fn lemma_polymod_from_linear(a: u32, b: u32, xs: Seq<u8>, ys: Seq<u8>)
    requires
        a < 0x4000_0000u32,
        b < 0x4000_0000u32,
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> xs[i] < 32u8 && ys[i] < 32u8,
    ensures
        polymod_from_spec(a ^ b, Seq::new(xs.len(), |i: int| xs[i] ^ ys[i]))
            == (polymod_from_spec(a, xs) ^ polymod_from_spec(b, ys)),
    decreases xs.len(),
{
    let xys = Seq::new(xs.len(), |i: int| xs[i] ^ ys[i]);
    if xs.len() > 0 {
        let xs0 = xs.drop_last();
        let ys0 = ys.drop_last();
        let xys0 = Seq::new(xs0.len(), |i: int| xs0[i] ^ ys0[i]);
        assert(xys.drop_last() =~= xys0);
        assert(xys.last() == (xs.last() ^ ys.last()));
        assert forall|i: int| 0 <= i < xs0.len() implies xs0[i] < 32u8 && ys0[i] < 32u8 by {
            assert(xs0[i] == xs[i] && ys0[i] == ys[i]);
        };
        lemma_polymod_from_bounds(a, xs0);
        lemma_polymod_from_bounds(b, ys0);
        lemma_polymod_from_linear(a, b, xs0, ys0);
        lemma_polymod_step_bounds_and_linearity(
            polymod_from_spec(a, xs0),
            polymod_from_spec(b, ys0),
            xs.last(),
            ys.last(),
        );
    }
}

pub open spec fn checksum_6_spec(pm: u32) -> Seq<u8> {
    seq![
        ((pm >> 25u32) & 31u32) as u8,
        ((pm >> 20u32) & 31u32) as u8,
        ((pm >> 15u32) & 31u32) as u8,
        ((pm >> 10u32) & 31u32) as u8,
        ((pm >> 5u32) & 31u32) as u8,
        (pm & 31u32) as u8,
    ]
}

pub open spec fn zero_6_spec() -> Seq<u8> {
    seq![0u8, 0u8, 0u8, 0u8, 0u8, 0u8]
}

pub proof fn lemma_polymod_step_shift_in(chk: u32, v: u8)
    requires
        chk < 0x0200_0000u32,
        v < 32u8,
    ensures
        polymod_step_spec(chk, v) == ((chk << 5u32) | (v as u32)),
{
    assert(
        (chk < 0x0200_0000u32 && v < 32u8) ==> (
            polymod_step_spec(chk, v) == ((chk << 5u32) | (v as u32))
        )
    ) by (bit_vector);
}

pub proof fn lemma_polymod_6_from_zero_reconstructs_pm(pm: u32)
    requires
        pm < 0x4000_0000u32,
    ensures
        polymod_from_spec(0u32, checksum_6_spec(pm)) == pm,
        forall|i: int| 0 <= i < 6 ==> checksum_6_spec(pm)[i] < 32u8,
{
    let c = checksum_6_spec(pm);
    let d0 = c[0];
    let d1 = c[1];
    let d2 = c[2];
    let d3 = c[3];
    let d4 = c[4];
    let d5 = c[5];
    assert(
        pm < 0x4000_0000u32 ==> ({
            let q0 = ((pm >> 25u32) & 31u32) as u8;
            let q1 = ((pm >> 20u32) & 31u32) as u8;
            let q2 = ((pm >> 15u32) & 31u32) as u8;
            let q3 = ((pm >> 10u32) & 31u32) as u8;
            let q4 = ((pm >> 5u32) & 31u32) as u8;
            let q5 = (pm & 31u32) as u8;
            let s1 = (0u32 << 5u32) | (q0 as u32);
            let s2 = (s1 << 5u32) | (q1 as u32);
            let s3 = (s2 << 5u32) | (q2 as u32);
            let s4 = (s3 << 5u32) | (q3 as u32);
            let s5 = (s4 << 5u32) | (q4 as u32);
            let s6 = (s5 << 5u32) | (q5 as u32);
            q0 < 32u8 && q1 < 32u8 && q2 < 32u8 && q3 < 32u8 && q4 < 32u8 && q5 < 32u8
                && s1 < 0x0200_0000u32 && s2 < 0x0200_0000u32 && s3 < 0x0200_0000u32
                && s4 < 0x0200_0000u32 && s5 < 0x0200_0000u32 && s6 == pm
        })
    ) by (bit_vector);
    let s1 = polymod_step_spec(0u32, d0);
    lemma_polymod_step_shift_in(0u32, d0);
    let s2 = polymod_step_spec(s1, d1);
    lemma_polymod_step_shift_in(s1, d1);
    let s3 = polymod_step_spec(s2, d2);
    lemma_polymod_step_shift_in(s2, d2);
    let s4 = polymod_step_spec(s3, d3);
    lemma_polymod_step_shift_in(s3, d3);
    let s5 = polymod_step_spec(s4, d4);
    lemma_polymod_step_shift_in(s4, d4);
    let s6 = polymod_step_spec(s5, d5);
    lemma_polymod_step_shift_in(s5, d5);
    assert(s6 == pm);
    reveal_with_fuel(polymod_from_spec, 7);
    assert(c.drop_last().drop_last().drop_last().drop_last().drop_last().drop_last() =~= Seq::<u8>::empty());
}

/// Fundamental BIP-350 checksum soundness theorem: for EVERY 5-bit prefix `prefix`,
/// appending the 6-symbol checksum computed from `bech32_polymod(prefix || 0^6) ^ BECH32M_CONST`
/// ALWAYS evaluates to `BECH32M_CONST` under `bech32_polymod`.
pub proof fn lemma_bip350_checksum_always_verifies(prefix: Seq<u8>)
    requires
        forall|i: int| 0 <= i < prefix.len() ==> prefix[i] < 32u8,
    ensures
        ({
            let pm = bech32_polymod_spec(prefix + zero_6_spec()) ^ BECH32M_CONST;
            let cs = checksum_6_spec(pm);
            bech32_polymod_spec(prefix + cs) == BECH32M_CONST
        }),
{
    let z6 = zero_6_spec();
    let p_state = bech32_polymod_spec(prefix);
    lemma_polymod_from_bounds(1u32, prefix);
    assert(p_state < 0x4000_0000u32);
    lemma_polymod_from_concat(1u32, prefix, z6);
    lemma_polymod_from_bounds(p_state, z6);
    let raw = bech32_polymod_spec(prefix + z6);
    assert(raw < 0x4000_0000u32);
    let pm = raw ^ BECH32M_CONST;
    assert(
        (raw < 0x4000_0000u32) ==> ((raw ^ BECH32M_CONST) < 0x4000_0000u32
            && (raw ^ (raw ^ BECH32M_CONST)) == BECH32M_CONST
            && (p_state ^ 0u32) == p_state)
    ) by (bit_vector);
    let cs = checksum_6_spec(pm);
    lemma_polymod_6_from_zero_reconstructs_pm(pm);
    lemma_polymod_from_concat(1u32, prefix, cs);
    lemma_polymod_from_linear(p_state, 0u32, z6, cs);
    let xor_seq = Seq::new(6, |i: int| z6[i] ^ cs[i]);
    assert forall|i: int| 0 <= i < 6 implies xor_seq[i] == cs[i] by {
        assert(z6[i] == 0u8);
        let x = cs[i];
        assert((0u8 ^ x) == x) by (bit_vector);
    };
    assert(xor_seq =~= cs);
    assert(polymod_from_spec(p_state, cs) == (raw ^ pm));
}

pub fn bech32_polymod(values: &[u8]) -> (chk: u32)
    requires
        forall|i: int| 0 <= i < values.len() ==> values[i] < 32u8,
    ensures
        chk == bech32_polymod_spec(values@),
        chk < 0x4000_0000u32,
{
    let mut chk: u32 = 1u32;
    let mut idx: usize = 0;
    while idx < values.len()
        invariant
            0 <= idx <= values.len(),
            forall|i: int| 0 <= i < values.len() ==> values[i] < 32u8,
            chk == bech32_polymod_spec(values@.subrange(0, idx as int)),
            chk < 0x4000_0000u32,
        decreases values.len() - idx,
    {
        let v = values[idx];
        let ghost prev_chk = chk;
        let top = chk >> 25u32;
        chk = ((chk & 0x01ff_ffffu32) << 5u32) ^ (v as u32);
        if ((top >> 0u32) & 1u32) == 1u32 { chk = chk ^ GEN0; }
        if ((top >> 1u32) & 1u32) == 1u32 { chk = chk ^ GEN1; }
        if ((top >> 2u32) & 1u32) == 1u32 { chk = chk ^ GEN2; }
        if ((top >> 3u32) & 1u32) == 1u32 { chk = chk ^ GEN3; }
        if ((top >> 4u32) & 1u32) == 1u32 { chk = chk ^ GEN4; }
        proof {
            let sub_next = values@.subrange(0, (idx + 1) as int);
            assert(sub_next.drop_last() =~= values@.subrange(0, idx as int));
            assert(sub_next.last() == v);
            assert(chk == polymod_step_spec(prev_chk, v));
            lemma_polymod_step_bounds_and_linearity(prev_chk, 0u32, v, 0u8);
        }
        idx = idx + 1;
    }
    assert(values@.subrange(0, values.len() as int) =~= values@);
    chk
}

// =========================================================================
// 4. `hrp_expand` length, 5-bit bounds, and strict injectivity
// =========================================================================

pub open spec fn valid_hrp_bytes(hrp: Seq<u8>) -> bool {
    hrp.len() >= 1
        && hrp.len() <= 83
        && forall|i: int| 0 <= i < hrp.len() ==>
            33u8 <= hrp[i] <= 126u8 && !(b'A' <= hrp[i] && hrp[i] <= b'Z')
}

pub open spec fn hrp_expand_spec(hrp: Seq<u8>) -> Seq<u8> {
    Seq::new(hrp.len(), |i: int| hrp[i] >> 5u8)
        + seq![0u8]
        + Seq::new(hrp.len(), |i: int| hrp[i] & 31u8)
}

pub proof fn lemma_hrp_expand_props(hrp: Seq<u8>)
    requires
        valid_hrp_bytes(hrp),
    ensures
        hrp_expand_spec(hrp).len() == 2 * hrp.len() + 1,
        forall|i: int| 0 <= i < hrp_expand_spec(hrp).len() ==> hrp_expand_spec(hrp)[i] < 32u8,
        forall|i: int| 0 <= i < hrp.len() ==> hrp_expand_spec(hrp)[i] > 0u8,
        hrp_expand_spec(hrp)[hrp.len() as int] == 0u8,
{
    let exp = hrp_expand_spec(hrp);
    assert forall|i: int| 0 <= i < hrp.len() implies (hrp[i] >> 5u8) > 0u8 && (hrp[i] >> 5u8) < 32u8 && (hrp[i] & 31u8) < 32u8 by {
        let c = hrp[i];
        assert((33u8 <= c && c <= 126u8) ==> ((c >> 5u8) > 0u8 && (c >> 5u8) < 32u8 && (c & 31u8) < 32u8)) by (bit_vector);
    };
    assert forall|i: int| 0 <= i < exp.len() implies exp[i] < 32u8 by {
        if i < hrp.len() {
            assert(exp[i] == (hrp[i] >> 5u8));
        } else if i == hrp.len() {
            assert(exp[i] == 0u8);
        } else {
            let j = i - hrp.len() - 1;
            assert(exp[i] == (hrp[j] & 31u8));
        }
    };
}

pub proof fn lemma_hrp_expand_injective(h1: Seq<u8>, h2: Seq<u8>)
    requires
        valid_hrp_bytes(h1),
        valid_hrp_bytes(h2),
        hrp_expand_spec(h1) == hrp_expand_spec(h2),
    ensures
        h1 =~= h2,
{
    lemma_hrp_expand_props(h1);
    lemma_hrp_expand_props(h2);
    assert(h1.len() == h2.len());
    let e1 = hrp_expand_spec(h1);
    let e2 = hrp_expand_spec(h2);
    assert forall|i: int| 0 <= i < h1.len() implies h1[i] == h2[i] by {
        let c1 = h1[i];
        let c2 = h2[i];
        assert(e1[i] == (c1 >> 5u8) && e2[i] == (c2 >> 5u8));
        assert(e1[h1.len() + 1 + i] == (c1 & 31u8) && e2[h2.len() + 1 + i] == (c2 & 31u8));
        assert(((c1 >> 5u8) == (c2 >> 5u8) && (c1 & 31u8) == (c2 & 31u8)) ==> c1 == c2) by (bit_vector);
    };
}

pub fn hrp_expand(hrp: &[u8]) -> (out: Vec<u8>)
    requires
        valid_hrp_bytes(hrp@),
    ensures
        out@ =~= hrp_expand_spec(hrp@),
        out.len() == 2 * hrp.len() + 1,
        forall|i: int| 0 <= i < out.len() ==> out[i] < 32u8,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < hrp.len()
        invariant
            0 <= i <= hrp.len(),
            valid_hrp_bytes(hrp@),
            out.len() == i,
            forall|j: int| 0 <= j < i ==> out[j] == (hrp[j] >> 5u8),
        decreases hrp.len() - i,
    {
        out.push(hrp[i] >> 5u8);
        i = i + 1;
    }
    out.push(0u8);
    let mut k: usize = 0;
    while k < hrp.len()
        invariant
            0 <= k <= hrp.len(),
            valid_hrp_bytes(hrp@),
            out.len() == hrp.len() + 1 + k,
            forall|j: int| 0 <= j < hrp.len() ==> out[j] == (hrp[j] >> 5u8),
            out[hrp.len() as int] == 0u8,
            forall|j: int| 0 <= j < k ==> out[hrp.len() + 1 + j] == (hrp[j] & 31u8),
        decreases hrp.len() - k,
    {
        out.push(hrp[k] & 31u8);
        k = k + 1;
    }
    proof {
        lemma_hrp_expand_props(hrp@);
        let spec = hrp_expand_spec(hrp@);
        assert(out.len() == spec.len());
        assert forall|j: int| 0 <= j < out.len() implies out[j] == spec[j] by {
            if j < hrp.len() {
                assert(spec[j] == (hrp[j] >> 5u8));
            } else if j == hrp.len() {
                assert(spec[j] == 0u8);
            } else {
                let m = j - hrp.len() - 1;
                assert(spec[j] == (hrp[m] & 31u8));
            }
        };
    }
    out
}

// =========================================================================
// 5. `convertbits` 48-byte (8->5 pad) <-> 77-quintet (5->8 nopad) bijection
// =========================================================================

pub open spec fn pack5_to_8q_spec(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8) -> (u8, u8, u8, u8, u8, u8, u8, u8) {
    let q0 = b0 >> 3u8;
    let q1 = ((b0 & 7u8) << 2u8) | (b1 >> 6u8);
    let q2 = (b1 >> 1u8) & 31u8;
    let q3 = ((b1 & 1u8) << 4u8) | (b2 >> 4u8);
    let q4 = ((b2 & 15u8) << 1u8) | (b3 >> 7u8);
    let q5 = (b3 >> 2u8) & 31u8;
    let q6 = ((b3 & 3u8) << 3u8) | (b4 >> 5u8);
    let q7 = b4 & 31u8;
    (q0, q1, q2, q3, q4, q5, q6, q7)
}

pub open spec fn unpack8q_to_5_spec(q0: u8, q1: u8, q2: u8, q3: u8, q4: u8, q5: u8, q6: u8, q7: u8) -> (u8, u8, u8, u8, u8) {
    let b0 = (q0 << 3u8) | (q1 >> 2u8);
    let b1 = ((q1 & 3u8) << 6u8) | (q2 << 1u8) | (q3 >> 4u8);
    let b2 = ((q3 & 15u8) << 4u8) | (q4 >> 1u8);
    let b3 = ((q4 & 1u8) << 7u8) | (q5 << 2u8) | (q6 >> 3u8);
    let b4 = ((q6 & 7u8) << 5u8) | q7;
    (b0, b1, b2, b3, b4)
}

pub proof fn lemma_5bytes_8quintets_bijection(
    b0: u8, b1: u8, b2: u8, b3: u8, b4: u8,
    q0: u8, q1: u8, q2: u8, q3: u8, q4: u8, q5: u8, q6: u8, q7: u8,
)
    requires
        q0 < 32u8 && q1 < 32u8 && q2 < 32u8 && q3 < 32u8
            && q4 < 32u8 && q5 < 32u8 && q6 < 32u8 && q7 < 32u8,
    ensures
        ({
            let (p0, p1, p2, p3, p4, p5, p6, p7) = pack5_to_8q_spec(b0, b1, b2, b3, b4);
            p0 < 32u8 && p1 < 32u8 && p2 < 32u8 && p3 < 32u8
                && p4 < 32u8 && p5 < 32u8 && p6 < 32u8 && p7 < 32u8
                && unpack8q_to_5_spec(p0, p1, p2, p3, p4, p5, p6, p7) == (b0, b1, b2, b3, b4)
        }),
        ({
            let (u0, u1, u2, u3, u4) = unpack8q_to_5_spec(q0, q1, q2, q3, q4, q5, q6, q7);
            pack5_to_8q_spec(u0, u1, u2, u3, u4) == (q0, q1, q2, q3, q4, q5, q6, q7)
        }),
{
    assert(
        ({
            let (p0, p1, p2, p3, p4, p5, p6, p7) = pack5_to_8q_spec(b0, b1, b2, b3, b4);
            let (r0, r1, r2, r3, r4) = unpack8q_to_5_spec(p0, p1, p2, p3, p4, p5, p6, p7);
            p0 < 32u8 && p1 < 32u8 && p2 < 32u8 && p3 < 32u8
                && p4 < 32u8 && p5 < 32u8 && p6 < 32u8 && p7 < 32u8
                && r0 == b0 && r1 == b1 && r2 == b2 && r3 == b3 && r4 == b4
        })
    ) by (bit_vector);
    assert(
        (q0 < 32u8 && q1 < 32u8 && q2 < 32u8 && q3 < 32u8
            && q4 < 32u8 && q5 < 32u8 && q6 < 32u8 && q7 < 32u8) ==> ({
            let (u0, u1, u2, u3, u4) = unpack8q_to_5_spec(q0, q1, q2, q3, q4, q5, q6, q7);
            let (r0, r1, r2, r3, r4, r5, r6, r7) = pack5_to_8q_spec(u0, u1, u2, u3, u4);
            r0 == q0 && r1 == q1 && r2 == q2 && r3 == q3
                && r4 == q4 && r5 == q5 && r6 == q6 && r7 == q7
        })
    ) by (bit_vector);
}

pub open spec fn pack3_to_5q_spec(b0: u8, b1: u8, b2: u8) -> (u8, u8, u8, u8, u8) {
    let q0 = b0 >> 3u8;
    let q1 = ((b0 & 7u8) << 2u8) | (b1 >> 6u8);
    let q2 = (b1 >> 1u8) & 31u8;
    let q3 = ((b1 & 1u8) << 4u8) | (b2 >> 4u8);
    let q4 = (b2 & 15u8) << 1u8; // 1 trailing zero pad bit!
    (q0, q1, q2, q3, q4)
}

pub open spec fn unpack5q_to_3_spec(q0: u8, q1: u8, q2: u8, q3: u8, q4: u8) -> (u8, u8, u8) {
    let b0 = (q0 << 3u8) | (q1 >> 2u8);
    let b1 = ((q1 & 3u8) << 6u8) | (q2 << 1u8) | (q3 >> 4u8);
    let b2 = ((q3 & 15u8) << 4u8) | (q4 >> 1u8);
    (b0, b1, b2)
}

pub proof fn lemma_pack3_to_5q(b0: u8, b1: u8, b2: u8)
    ensures
        ({
            let (p0, p1, p2, p3, p4) = pack3_to_5q_spec(b0, b1, b2);
            p0 < 32u8 && p1 < 32u8 && p2 < 32u8 && p3 < 32u8 && p4 < 32u8
                && (p4 & 1u8) == 0u8
                && unpack5q_to_3_spec(p0, p1, p2, p3, p4) == (b0, b1, b2)
        }),
{
    assert(
        ({
            let (p0, p1, p2, p3, p4) = pack3_to_5q_spec(b0, b1, b2);
            let (r0, r1, r2) = unpack5q_to_3_spec(p0, p1, p2, p3, p4);
            p0 < 32u8 && p1 < 32u8 && p2 < 32u8 && p3 < 32u8 && p4 < 32u8
                && (p4 & 1u8) == 0u8
                && r0 == b0 && r1 == b1 && r2 == b2
        })
    ) by (bit_vector);
}

pub proof fn lemma_unpack5q_to_3(q0: u8, q1: u8, q2: u8, q3: u8, q4: u8)
    requires
        q0 < 32u8 && q1 < 32u8 && q2 < 32u8 && q3 < 32u8 && q4 < 32u8,
        (q4 & 1u8) == 0u8,
    ensures
        ({
            let (u0, u1, u2) = unpack5q_to_3_spec(q0, q1, q2, q3, q4);
            pack3_to_5q_spec(u0, u1, u2) == (q0, q1, q2, q3, q4)
        }),
{
    assert(
        (q0 < 32u8 && q1 < 32u8 && q2 < 32u8 && q3 < 32u8 && q4 < 32u8 && (q4 & 1u8) == 0u8) ==> ({
            let (u0, u1, u2) = unpack5q_to_3_spec(q0, q1, q2, q3, q4);
            let (r0, r1, r2, r3, r4) = pack3_to_5q_spec(u0, u1, u2);
            r0 == q0 && r1 == q1 && r2 == q2 && r3 == q3 && r4 == q4
        })
    ) by (bit_vector);
}

pub proof fn lemma_quintets_48_bounds(b: [u8; 48], q: [u8; 77])
    requires
        quintets_48_match_bytes(b, q),
    ensures
        forall|i: int| 0 <= i < 77 ==> q[i] < 32u8,
        (q[76] & 1u8) == 0u8,
{
    assert forall|i: int| 0 <= i < 77 implies q[i] < 32u8 by {
        if i < 72 {
            let k = i / 8;
            assert(0 <= k < 9);
            assert(i == 8 * k || i == 8 * k + 1 || i == 8 * k + 2 || i == 8 * k + 3
                || i == 8 * k + 4 || i == 8 * k + 5 || i == 8 * k + 6 || i == 8 * k + 7);
            assert((q[8 * k], q[8 * k + 1], q[8 * k + 2], q[8 * k + 3],
                    q[8 * k + 4], q[8 * k + 5], q[8 * k + 6], q[8 * k + 7])
                == pack5_to_8q_spec(b[5 * k], b[5 * k + 1], b[5 * k + 2], b[5 * k + 3], b[5 * k + 4]));
            lemma_5bytes_8quintets_bijection(b[5 * k], b[5 * k + 1], b[5 * k + 2], b[5 * k + 3], b[5 * k + 4], 0, 0, 0, 0, 0, 0, 0, 0);
        } else {
            lemma_pack3_to_5q(b[45], b[46], b[47]);
        }
    };
    lemma_pack3_to_5q(b[45], b[46], b[47]);
}

pub open spec fn quintets_48_match_bytes(b: [u8; 48], q: [u8; 77]) -> bool {
    &&& (forall|k: int| 0 <= k < 9 ==>
        (#[trigger] q[8 * k], q[8 * k + 1], q[8 * k + 2], q[8 * k + 3],
         q[8 * k + 4], q[8 * k + 5], q[8 * k + 6], q[8 * k + 7])
            == pack5_to_8q_spec(b[5 * k], b[5 * k + 1], b[5 * k + 2], b[5 * k + 3], b[5 * k + 4]))
    &&& (q[72], q[73], q[74], q[75], q[76]) == pack3_to_5q_spec(b[45], b[46], b[47])
}

/// Verified 8->5 `convertbits(&payload, 8, 5, true)` for 48-byte owner payloads:
/// always succeeds (discharging `.expect("8->5 with pad never fails")` at `wallet_kdf.rs:268`),
/// produces 77 canonical 5-bit values with zero bottom pad bit on `out[76]`.
pub fn convertbits_8to5_48(payload: &[u8; 48]) -> (out: [u8; 77])
    ensures
        quintets_48_match_bytes(*payload, out),
        forall|i: int| 0 <= i < 77 ==> out[i] < 32u8,
        (out[76] & 1u8) == 0u8,
{
    let mut out = [0u8; 77];
    let mut k: usize = 0;
    while k < 9
        invariant
            0 <= k <= 9,
            forall|j: int| 0 <= j < k ==>
                (#[trigger] out[8 * j], out[8 * j + 1], out[8 * j + 2], out[8 * j + 3],
                 out[8 * j + 4], out[8 * j + 5], out[8 * j + 6], out[8 * j + 7])
                    == pack5_to_8q_spec(payload[5 * j], payload[5 * j + 1], payload[5 * j + 2], payload[5 * j + 3], payload[5 * j + 4]),
            forall|i: int| 0 <= i < 8 * k ==> out[i] < 32u8,
        decreases 9 - k,
    {
        let b0 = payload[5 * k];
        let b1 = payload[5 * k + 1];
        let b2 = payload[5 * k + 2];
        let b3 = payload[5 * k + 3];
        let b4 = payload[5 * k + 4];
        let ghost prev = out;
        out[8 * k]     = b0 >> 3u8;
        out[8 * k + 1] = ((b0 & 7u8) << 2u8) | (b1 >> 6u8);
        out[8 * k + 2] = (b1 >> 1u8) & 31u8;
        out[8 * k + 3] = ((b1 & 1u8) << 4u8) | (b2 >> 4u8);
        out[8 * k + 4] = ((b2 & 15u8) << 1u8) | (b3 >> 7u8);
        out[8 * k + 5] = (b3 >> 2u8) & 31u8;
        out[8 * k + 6] = ((b3 & 3u8) << 3u8) | (b4 >> 5u8);
        out[8 * k + 7] = b4 & 31u8;
        proof {
            lemma_5bytes_8quintets_bijection(b0, b1, b2, b3, b4, 0, 0, 0, 0, 0, 0, 0, 0);
            assert forall|j: int| 0 <= j < (k + 1) as int implies
                (#[trigger] out[8 * j], out[8 * j + 1], out[8 * j + 2], out[8 * j + 3],
                 out[8 * j + 4], out[8 * j + 5], out[8 * j + 6], out[8 * j + 7])
                    == pack5_to_8q_spec(payload[5 * j], payload[5 * j + 1], payload[5 * j + 2], payload[5 * j + 3], payload[5 * j + 4]) by {
                if j < k as int {
                    assert(out[8 * j] == prev[8 * j]);
                }
            };
            assert forall|i: int| 0 <= i < 8 * (k + 1) as int implies out[i] < 32u8 by {
                if i < 8 * (k as int) {
                    assert(out[i] == prev[i]);
                }
            };
        }
        k = k + 1;
    }
    let b0 = payload[45];
    let b1 = payload[46];
    let b2 = payload[47];
    let ghost prev = out;
    out[72] = b0 >> 3u8;
    out[73] = ((b0 & 7u8) << 2u8) | (b1 >> 6u8);
    out[74] = (b1 >> 1u8) & 31u8;
    out[75] = ((b1 & 1u8) << 4u8) | (b2 >> 4u8);
    out[76] = (b2 & 15u8) << 1u8;
    proof {
        lemma_pack3_to_5q(b0, b1, b2);
        assert forall|j: int| 0 <= j < 9 implies
            (#[trigger] out[8 * j], out[8 * j + 1], out[8 * j + 2], out[8 * j + 3],
             out[8 * j + 4], out[8 * j + 5], out[8 * j + 6], out[8 * j + 7])
                == pack5_to_8q_spec(payload[5 * j], payload[5 * j + 1], payload[5 * j + 2], payload[5 * j + 3], payload[5 * j + 4]) by {
            assert(out[8 * j] == prev[8 * j]);
        };
        assert forall|i: int| 0 <= i < 77 implies out[i] < 32u8 by {
            if i < 72 { assert(out[i] == prev[i]); }
        };
    }
    out
}

/// Verified 5->8 `convertbits(&data, 5, 8, false)` for 77-quintet Bech32m payloads:
/// rejects any non-5-bit symbol (`>= 32`) OR non-zero trailing pad bit (`(data[76] & 1) != 0`),
/// and is the exact two-sided inverse of `convertbits_8to5_48`.
pub fn convertbits_5to8_77(data: &[u8; 77]) -> (res: Option<[u8; 48]>)
    ensures
        match res {
            Some(b) => {
                &&& (forall|i: int| 0 <= i < 77 ==> data[i] < 32u8)
                &&& (data[76] & 1u8) == 0u8
                &&& quintets_48_match_bytes(b, *data)
            }
            None => (exists|i: int| 0 <= i < 77 && data[i] >= 32u8) || (data[76] & 1u8) != 0u8,
        },
{
    let mut chk_i: usize = 0;
    while chk_i < 77
        invariant
            0 <= chk_i <= 77,
            forall|j: int| 0 <= j < chk_i ==> data[j] < 32u8,
        decreases 77 - chk_i,
    {
        if data[chk_i] >= 32u8 {
            return None;
        }
        chk_i = chk_i + 1;
    }
    if (data[76] & 1u8) != 0u8 {
        return None;
    }
    let mut out = [0u8; 48];
    let mut k: usize = 0;
    while k < 9
        invariant
            0 <= k <= 9,
            forall|i: int| 0 <= i < 77 ==> data[i] < 32u8,
            (data[76] & 1u8) == 0u8,
            forall|j: int| 0 <= j < k ==>
                (#[trigger] data[8 * j], data[8 * j + 1], data[8 * j + 2], data[8 * j + 3],
                 data[8 * j + 4], data[8 * j + 5], data[8 * j + 6], data[8 * j + 7])
                    == pack5_to_8q_spec(out[5 * j], out[5 * j + 1], out[5 * j + 2], out[5 * j + 3], out[5 * j + 4]),
        decreases 9 - k,
    {
        let q0 = data[8 * k];
        let q1 = data[8 * k + 1];
        let q2 = data[8 * k + 2];
        let q3 = data[8 * k + 3];
        let q4 = data[8 * k + 4];
        let q5 = data[8 * k + 5];
        let q6 = data[8 * k + 6];
        let q7 = data[8 * k + 7];
        let ghost prev = out;
        out[5 * k]     = (q0 << 3u8) | (q1 >> 2u8);
        out[5 * k + 1] = ((q1 & 3u8) << 6u8) | (q2 << 1u8) | (q3 >> 4u8);
        out[5 * k + 2] = ((q3 & 15u8) << 4u8) | (q4 >> 1u8);
        out[5 * k + 3] = ((q4 & 1u8) << 7u8) | (q5 << 2u8) | (q6 >> 3u8);
        out[5 * k + 4] = ((q6 & 7u8) << 5u8) | q7;
        proof {
            lemma_5bytes_8quintets_bijection(0, 0, 0, 0, 0, q0, q1, q2, q3, q4, q5, q6, q7);
            assert forall|j: int| 0 <= j < (k + 1) as int implies
                (#[trigger] data[8 * j], data[8 * j + 1], data[8 * j + 2], data[8 * j + 3],
                 data[8 * j + 4], data[8 * j + 5], data[8 * j + 6], data[8 * j + 7])
                    == pack5_to_8q_spec(out[5 * j], out[5 * j + 1], out[5 * j + 2], out[5 * j + 3], out[5 * j + 4]) by {
                if j < k as int {
                    assert(out[5 * j] == prev[5 * j] && out[5 * j + 1] == prev[5 * j + 1]
                        && out[5 * j + 2] == prev[5 * j + 2] && out[5 * j + 3] == prev[5 * j + 3]
                        && out[5 * j + 4] == prev[5 * j + 4]);
                }
            };
        }
        k = k + 1;
    }
    let q0 = data[72];
    let q1 = data[73];
    let q2 = data[74];
    let q3 = data[75];
    let q4 = data[76];
    let ghost prev = out;
    out[45] = (q0 << 3u8) | (q1 >> 2u8);
    out[46] = ((q1 & 3u8) << 6u8) | (q2 << 1u8) | (q3 >> 4u8);
    out[47] = ((q3 & 15u8) << 4u8) | (q4 >> 1u8);
    proof {
        lemma_unpack5q_to_3(q0, q1, q2, q3, q4);
        assert forall|j: int| 0 <= j < 9 implies
            (#[trigger] data[8 * j], data[8 * j + 1], data[8 * j + 2], data[8 * j + 3],
             data[8 * j + 4], data[8 * j + 5], data[8 * j + 6], data[8 * j + 7])
                == pack5_to_8q_spec(out[5 * j], out[5 * j + 1], out[5 * j + 2], out[5 * j + 3], out[5 * j + 4]) by {
            assert(out[5 * j] == prev[5 * j] && out[5 * j + 1] == prev[5 * j + 1]
                && out[5 * j + 2] == prev[5 * j + 2] && out[5 * j + 3] == prev[5 * j + 3]
                && out[5 * j + 4] == prev[5 * j + 4]);
        };
    }
    Some(out)
}

pub proof fn lemma_quintets_determine_bytes(b1: [u8; 48], b2: [u8; 48], q: [u8; 77])
    requires
        quintets_48_match_bytes(b1, q),
        quintets_48_match_bytes(b2, q),
    ensures
        b1 == b2,
{
    assert forall|i: int| 0 <= i < 48 implies b1[i] == b2[i] by {
        if i < 45 {
            let k = i / 5;
            assert(0 <= k < 9);
            assert(i == 5 * k || i == 5 * k + 1 || i == 5 * k + 2 || i == 5 * k + 3 || i == 5 * k + 4);
            assert((q[8 * k], q[8 * k + 1], q[8 * k + 2], q[8 * k + 3],
                    q[8 * k + 4], q[8 * k + 5], q[8 * k + 6], q[8 * k + 7])
                == pack5_to_8q_spec(b1[5 * k], b1[5 * k + 1], b1[5 * k + 2], b1[5 * k + 3], b1[5 * k + 4]));
            assert((q[8 * k], q[8 * k + 1], q[8 * k + 2], q[8 * k + 3],
                    q[8 * k + 4], q[8 * k + 5], q[8 * k + 6], q[8 * k + 7])
                == pack5_to_8q_spec(b2[5 * k], b2[5 * k + 1], b2[5 * k + 2], b2[5 * k + 3], b2[5 * k + 4]));
            lemma_5bytes_8quintets_bijection(b1[5 * k], b1[5 * k + 1], b1[5 * k + 2], b1[5 * k + 3], b1[5 * k + 4], 0, 0, 0, 0, 0, 0, 0, 0);
            lemma_5bytes_8quintets_bijection(b2[5 * k], b2[5 * k + 1], b2[5 * k + 2], b2[5 * k + 3], b2[5 * k + 4], 0, 0, 0, 0, 0, 0, 0, 0);
        } else {
            lemma_pack3_to_5q(b1[45], b1[46], b1[47]);
            lemma_pack3_to_5q(b2[45], b2[46], b2[47]);
        }
    };
    assert(b1 =~= b2);
}

// =========================================================================
// 6. `Word12` <-> 48-byte LE canonical codec & full `encode_address` <-> `decode_address`
// =========================================================================

pub open spec fn word12_bytes_match(w: Word12, b: [u8; 48]) -> bool {
    forall|i: int| 0 <= i < 12 ==> {
        &&& b[4 * i]     == (#[trigger] w[i] & 0xffu32) as u8
        &&& b[4 * i + 1] == ((w[i] >> 8u32) & 0xffu32) as u8
        &&& b[4 * i + 2] == ((w[i] >> 16u32) & 0xffu32) as u8
        &&& b[4 * i + 3] == ((w[i] >> 24u32) & 0xffu32) as u8
    }
}

pub proof fn lemma_u32_le_bijection(v: u32, b0: u8, b1: u8, b2: u8, b3: u8)
    ensures
        (((v & 0xffu32) as u8 as u32)
            | ((((v >> 8u32) & 0xffu32) as u8 as u32) << 8u32)
            | ((((v >> 16u32) & 0xffu32) as u8 as u32) << 16u32)
            | ((((v >> 24u32) & 0xffu32) as u8 as u32) << 24u32)) == v,
        ({
            let x = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
            (x & 0xffu32) as u8 == b0
                && ((x >> 8u32) & 0xffu32) as u8 == b1
                && ((x >> 16u32) & 0xffu32) as u8 == b2
                && ((x >> 24u32) & 0xffu32) as u8 == b3
        }),
{
    assert(
        (((v & 0xffu32) as u8 as u32)
            | ((((v >> 8u32) & 0xffu32) as u8 as u32) << 8u32)
            | ((((v >> 16u32) & 0xffu32) as u8 as u32) << 16u32)
            | ((((v >> 24u32) & 0xffu32) as u8 as u32) << 24u32)) == v
    ) by (bit_vector);
    assert(
        ({
            let x = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
            (x & 0xffu32) as u8 == b0
                && ((x >> 8u32) & 0xffu32) as u8 == b1
                && ((x >> 16u32) & 0xffu32) as u8 == b2
                && ((x >> 24u32) & 0xffu32) as u8 == b3
        })
    ) by (bit_vector);
}

pub fn word_to_bytes_12(w: &Word12) -> (b: [u8; 48])
    ensures
        word12_bytes_match(*w, b),
{
    let mut b = [0u8; 48];
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            forall|j: int| 0 <= j < i ==> {
                &&& b[4 * j]     == (#[trigger] w[j] & 0xffu32) as u8
                &&& b[4 * j + 1] == ((w[j] >> 8u32) & 0xffu32) as u8
                &&& b[4 * j + 2] == ((w[j] >> 16u32) & 0xffu32) as u8
                &&& b[4 * j + 3] == ((w[j] >> 24u32) & 0xffu32) as u8
            },
        decreases 12 - i,
    {
        let v = w[i];
        let ghost prev = b;
        b[4 * i]     = (v & 0xffu32) as u8;
        b[4 * i + 1] = ((v >> 8u32) & 0xffu32) as u8;
        b[4 * i + 2] = ((v >> 16u32) & 0xffu32) as u8;
        b[4 * i + 3] = ((v >> 24u32) & 0xffu32) as u8;
        proof {
            assert forall|j: int| 0 <= j < (i + 1) as int implies {
                &&& b[4 * j]     == (#[trigger] w[j] & 0xffu32) as u8
                &&& b[4 * j + 1] == ((w[j] >> 8u32) & 0xffu32) as u8
                &&& b[4 * j + 2] == ((w[j] >> 16u32) & 0xffu32) as u8
                &&& b[4 * j + 3] == ((w[j] >> 24u32) & 0xffu32) as u8
            } by {
                if j < i as int {
                    assert(b[4 * j] == prev[4 * j] && b[4 * j + 1] == prev[4 * j + 1]
                        && b[4 * j + 2] == prev[4 * j + 2] && b[4 * j + 3] == prev[4 * j + 3]);
                }
            };
        }
        i = i + 1;
    }
    b
}

pub fn word_from_bytes_checked_12(b: &[u8; 48]) -> (res: Option<Word12>)
    ensures
        match res {
            Some(w) => canonical_word12(w) && word12_bytes_match(w, *b),
            None => forall|w: Word12| canonical_word12(w) ==> !word12_bytes_match(w, *b),
        },
{
    let mut w = [0u32; 12];
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            forall|j: int| 0 <= j < i ==> w[j] < KB_P,
            forall|j: int| 0 <= j < i ==> {
                &&& b[4 * j]     == (#[trigger] w[j] & 0xffu32) as u8
                &&& b[4 * j + 1] == ((w[j] >> 8u32) & 0xffu32) as u8
                &&& b[4 * j + 2] == ((w[j] >> 16u32) & 0xffu32) as u8
                &&& b[4 * j + 3] == ((w[j] >> 24u32) & 0xffu32) as u8
            },
        decreases 12 - i,
    {
        let b0 = b[4 * i];
        let b1 = b[4 * i + 1];
        let b2 = b[4 * i + 2];
        let b3 = b[4 * i + 3];
        let v: u32 = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
        proof { lemma_u32_le_bijection(v, b0, b1, b2, b3); }
        if v >= KB_P {
            proof {
                assert forall|w2: Word12| canonical_word12(w2) implies !word12_bytes_match(w2, *b) by {
                    if word12_bytes_match(w2, *b) {
                        let x = w2[i as int];
                        lemma_u32_le_bijection(x, b0, b1, b2, b3);
                        assert(x == v);
                    }
                };
            }
            return None;
        }
        let ghost prev = w;
        w[i] = v;
        proof {
            assert forall|j: int| 0 <= j < (i + 1) as int implies {
                &&& w[j] < KB_P
                &&& b[4 * j]     == (#[trigger] w[j] & 0xffu32) as u8
                &&& b[4 * j + 1] == ((w[j] >> 8u32) & 0xffu32) as u8
                &&& b[4 * j + 2] == ((w[j] >> 16u32) & 0xffu32) as u8
                &&& b[4 * j + 3] == ((w[j] >> 24u32) & 0xffu32) as u8
            } by {
                if j < i as int { assert(w[j] == prev[j]); }
            };
        }
        i = i + 1;
    }
    Some(w)
}

pub proof fn lemma_word12_bytes_determine_word(w1: Word12, w2: Word12, b: [u8; 48])
    requires
        word12_bytes_match(w1, b),
        word12_bytes_match(w2, b),
    ensures
        w1 == w2,
{
    assert forall|i: int| 0 <= i < 12 implies w1[i] == w2[i] by {
        let a = w1[i];
        let c = w2[i];
        lemma_u32_le_bijection(a, b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]);
        lemma_u32_le_bijection(c, b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]);
    };
    assert(w1 =~= w2);
}

pub open spec fn encode_address_spec(owner: Word12, hrp: Seq<u8>, bytes: [u8; 48], data: [u8; 77], out: Seq<u8>) -> bool {
    let prefix = hrp_expand_spec(hrp) + data@;
    let pm = bech32_polymod_spec(prefix + zero_6_spec()) ^ BECH32M_CONST;
    let cs = checksum_6_spec(pm);
    &&& word12_bytes_match(owner, bytes)
    &&& quintets_48_match_bytes(bytes, data)
    &&& out.len() == hrp.len() + 1 + 77 + 6
    &&& out.subrange(0, hrp.len() as int) == hrp
    &&& out[hrp.len() as int] == b'1'
    &&& forall|i: int| 0 <= i < 77 ==> out[hrp.len() + 1 + i] == bech32_char_spec(data[i])
    &&& forall|i: int| 0 <= i < 6 ==> out[hrp.len() + 78 + i] == bech32_char_spec(cs[i])
}

/// Verified model of `wallet_kdf.rs::encode_address` (`lines 266-281`).
pub fn encode_address(owner: &Word12, hrp: &[u8]) -> (out: Vec<u8>)
    requires
        canonical_word12(*owner),
        valid_hrp_bytes(hrp@),
    ensures
        out.len() == hrp.len() + 84,
        exists|bytes: [u8; 48], data: [u8; 77]|
            encode_address_spec(*owner, hrp@, bytes, data, out@),
        forall|i: int| 0 <= i < out.len() ==> 33u8 <= out[i] <= 126u8 && !(b'A' <= out[i] && out[i] <= b'Z'),
{
    let payload = word_to_bytes_12(owner);
    let data = convertbits_8to5_48(&payload);
    let mut values = hrp_expand(hrp);
    let ghost hrp_exp = values@;
    let mut i: usize = 0;
    while i < 77
        invariant
            0 <= i <= 77,
            hrp_exp == hrp_expand_spec(hrp@),
            forall|j: int| 0 <= j < hrp_exp.len() ==> hrp_exp[j] < 32u8,
            forall|j: int| 0 <= j < 77 ==> data[j] < 32u8,
            values@ =~= hrp_exp + data@.subrange(0, i as int),
        decreases 77 - i,
    {
        values.push(data[i]);
        i = i + 1;
    }
    assert(data@.subrange(0, 77) =~= data@);
    let ghost prefix = values@;
    assert(prefix =~= hrp_exp + data@);
    let mut z: usize = 0;
    while z < 6
        invariant
            0 <= z <= 6,
            values@ =~= prefix + zero_6_spec().subrange(0, z as int),
        decreases 6 - z,
    {
        values.push(0u8);
        z = z + 1;
    }
    assert(zero_6_spec().subrange(0, 6) =~= zero_6_spec());
    assert(values@ =~= prefix + zero_6_spec());
    proof {
        assert forall|j: int| 0 <= j < values.len() implies values[j] < 32u8 by {
            if j < hrp_exp.len() {
                assert(values[j] == hrp_exp[j]);
            } else if j < prefix.len() {
                assert(values[j] == data[j - hrp_exp.len()]);
            } else {
                assert(values[j] == 0u8);
            }
        };
    }
    let raw_pm = bech32_polymod(values.as_slice());
    let pm = raw_pm ^ BECH32M_CONST;
    proof {
        assert(raw_pm < 0x4000_0000u32 ==> (raw_pm ^ BECH32M_CONST) < 0x4000_0000u32) by (bit_vector);
        lemma_polymod_6_from_zero_reconstructs_pm(pm);
    }
    let cs: [u8; 6] = [
        ((pm >> 25u32) & 31u32) as u8,
        ((pm >> 20u32) & 31u32) as u8,
        ((pm >> 15u32) & 31u32) as u8,
        ((pm >> 10u32) & 31u32) as u8,
        ((pm >> 5u32) & 31u32) as u8,
        (pm & 31u32) as u8,
    ];
    assert(cs@ =~= checksum_6_spec(pm));

    let mut out: Vec<u8> = Vec::new();
    let mut h: usize = 0;
    while h < hrp.len()
        invariant
            0 <= h <= hrp.len(),
            valid_hrp_bytes(hrp@),
            out@ =~= hrp@.subrange(0, h as int),
        decreases hrp.len() - h,
    {
        out.push(hrp[h]);
        h = h + 1;
    }
    assert(hrp@.subrange(0, hrp.len() as int) =~= hrp@);
    out.push(b'1');
    let mut d: usize = 0;
    while d < 77
        invariant
            0 <= d <= 77,
            valid_hrp_bytes(hrp@),
            forall|j: int| 0 <= j < 77 ==> data[j] < 32u8,
            out.len() == hrp.len() + 1 + d,
            out@.subrange(0, hrp.len() as int) =~= hrp@,
            out[hrp.len() as int] == b'1',
            forall|j: int| 0 <= j < d ==> out[hrp.len() + 1 + j] == bech32_char_spec(data[j]),
        decreases 77 - d,
    {
        out.push(bech32_encode_char(data[d]));
        d = d + 1;
    }
    let mut c: usize = 0;
    while c < 6
        invariant
            0 <= c <= 6,
            valid_hrp_bytes(hrp@),
            cs@ =~= checksum_6_spec(pm),
            forall|j: int| 0 <= j < 77 ==> data[j] < 32u8,
            forall|j: int| 0 <= j < 6 ==> cs[j] < 32u8,
            out.len() == hrp.len() + 78 + c,
            out@.subrange(0, hrp.len() as int) =~= hrp@,
            out[hrp.len() as int] == b'1',
            forall|j: int| 0 <= j < 77 ==> out[hrp.len() + 1 + j] == bech32_char_spec(data[j]),
            forall|j: int| 0 <= j < c ==> out[hrp.len() + 78 + j] == bech32_char_spec(cs[j]),
        decreases 6 - c,
    {
        out.push(bech32_encode_char(cs[c]));
        c = c + 1;
    }
    proof {
        assert(encode_address_spec(*owner, hrp@, payload, data, out@));
        assert forall|idx: int| 0 <= idx < out.len() implies
            33u8 <= out[idx] <= 126u8 && !(b'A' <= out[idx] && out[idx] <= b'Z') by {
            if idx < hrp.len() {
                assert(out[idx] == hrp[idx]);
            } else if idx == hrp.len() {
                assert(out[idx] == b'1');
            } else if idx < hrp.len() + 78 {
                let j = idx - hrp.len() - 1;
                lemma_bech32_charset_bijection(data[j], data[j]);
            } else {
                let j = idx - hrp.len() - 78;
                lemma_bech32_charset_bijection(cs[j], cs[j]);
            }
        };
    }
    out
}

pub proof fn lemma_encode_address_spec_props(
    owner: Word12,
    hrp: Seq<u8>,
    bytes: [u8; 48],
    data: [u8; 77],
    out: Seq<u8>,
)
    requires
        canonical_word12(owner),
        valid_hrp_bytes(hrp),
        encode_address_spec(owner, hrp, bytes, data, out),
    ensures
        forall|i: int| 0 <= i < 77 ==> data[i] < 32u8,
        (data[76] & 1u8) == 0u8,
        ({
            let prefix = hrp_expand_spec(hrp) + data@;
            let raw = bech32_polymod_spec(prefix + zero_6_spec());
            let pm = raw ^ BECH32M_CONST;
            let cs = checksum_6_spec(pm);
            &&& (forall|i: int| 0 <= i < prefix.len() ==> prefix[i] < 32u8)
            &&& (forall|i: int| 0 <= i < (prefix + zero_6_spec()).len() ==> (prefix + zero_6_spec())[i] < 32u8)
            &&& raw < 0x4000_0000u32
            &&& pm < 0x4000_0000u32
            &&& (forall|i: int| 0 <= i < 6 ==> cs[i] < 32u8)
            &&& bech32_polymod_spec(prefix + cs) == BECH32M_CONST
        }),
        forall|i: int| 0 <= i < out.len() ==> 33u8 <= out[i] <= 126u8 && !(b'A' <= out[i] && out[i] <= b'Z'),
        forall|i: int| hrp.len() < i < out.len() ==> out[i] != b'1',
{
    lemma_quintets_48_bounds(bytes, data);
    lemma_hrp_expand_props(hrp);
    let hrp_exp = hrp_expand_spec(hrp);
    let prefix = hrp_exp + data@;
    assert forall|i: int| 0 <= i < prefix.len() implies prefix[i] < 32u8 by {
        if i < hrp_exp.len() { assert(prefix[i] == hrp_exp[i]); }
        else { assert(prefix[i] == data[i - hrp_exp.len()]); }
    };
    let p0 = prefix + zero_6_spec();
    assert forall|i: int| 0 <= i < p0.len() implies p0[i] < 32u8 by {
        if i < prefix.len() { assert(p0[i] == prefix[i]); }
        else { assert(p0[i] == 0u8); }
    };
    lemma_polymod_from_bounds(1u32, p0);
    let raw = bech32_polymod_spec(p0);
    assert(raw < 0x4000_0000u32 ==> (raw ^ BECH32M_CONST) < 0x4000_0000u32) by (bit_vector);
    let pm = raw ^ BECH32M_CONST;
    let cs = checksum_6_spec(pm);
    lemma_polymod_6_from_zero_reconstructs_pm(pm);
    lemma_bip350_checksum_always_verifies(prefix);
    assert forall|i: int| 0 <= i < out.len() implies 33u8 <= out[i] <= 126u8 && !(b'A' <= out[i] && out[i] <= b'Z') by {
        if i < hrp.len() {
            assert(out[i] == hrp[i]);
        } else if i == hrp.len() {
            assert(out[i] == b'1');
        } else if i < hrp.len() + 78 {
            let j = i - hrp.len() - 1;
            lemma_bech32_charset_bijection(data[j], data[j]);
        } else {
            let j = i - hrp.len() - 78;
            lemma_bech32_charset_bijection(cs[j], cs[j]);
        }
    };
    assert forall|i: int| hrp.len() < i < out.len() implies out[i] != b'1' by {
        if i < hrp.len() + 78 {
            let j = i - hrp.len() - 1;
            lemma_bech32_charset_bijection(data[j], data[j]);
        } else {
            let j = i - hrp.len() - 78;
            lemma_bech32_charset_bijection(cs[j], cs[j]);
        }
    };
}

/// Verified model of `wallet_kdf.rs::decode_address` (`lines 284-311`):
/// panic-free on arbitrary byte slices, rejects out-of-range ASCII, mixed case,
/// missing/bad separator, non-charset symbols, invalid BIP-350 polymod checksum,
/// wrong length (`!= 77` data quintets), non-zero trailing pad bit, and non-canonical `Word12`.
pub fn decode_address(addr: &[u8]) -> (res: Option<(Vec<u8>, Word12)>)
    ensures
        match res {
            Some((hrp, owner)) => {
                &&& valid_hrp_bytes(hrp@)
                &&& canonical_word12(owner)
                &&& addr.len() == hrp.len() + 84
            }
            None => true,
        },
        // Exact round-trip guarantee: decoding any encoded address recovers (hrp, owner)!
        forall|owner: Word12, hrp: Seq<u8>, bytes: [u8; 48], data: [u8; 77]|
            canonical_word12(owner)
                && valid_hrp_bytes(hrp)
                && #[trigger] encode_address_spec(owner, hrp, bytes, data, addr@)
                ==> match res {
                    Some((got_hrp, got_owner)) => got_hrp@ =~= hrp && got_owner == owner,
                    None => false,
                },
{
    if addr.len() < 85 || addr.len() > 167 {
        return None;
    }
    let mut has_lower = false;
    let mut has_upper = false;
    let mut lower: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < addr.len()
        invariant
            0 <= i <= addr.len(),
            85 <= addr.len() <= 167,
            lower.len() == i,
            forall|j: int| 0 <= j < i ==> {
                &&& 33u8 <= addr[j] <= 126u8
                &&& 33u8 <= lower[j] <= 126u8
                &&& !(b'A' <= lower[j] && lower[j] <= b'Z')
                &&& (!(b'A' <= addr[j] && addr[j] <= b'Z') ==> lower[j] == addr[j])
            },
            has_upper <==> exists|j: int| 0 <= j < i && b'A' <= addr[j] && addr[j] <= b'Z',
            has_lower <==> exists|j: int| 0 <= j < i && b'a' <= addr[j] && addr[j] <= b'z',
        decreases addr.len() - i,
    {
        let c = addr[i];
        if c < 33u8 || c > 126u8 {
            proof {
                assert forall|owner: Word12, hrp_s: Seq<u8>, bytes: [u8; 48], data: [u8; 77]|
                    canonical_word12(owner) && valid_hrp_bytes(hrp_s)
                        && #[trigger] encode_address_spec(owner, hrp_s, bytes, data, addr@) implies false by {
                    lemma_encode_address_spec_props(owner, hrp_s, bytes, data, addr@);
                };
            }
            return None;
        }
        if b'A' <= c && c <= b'Z' {
            has_upper = true;
            lower.push(c + 32u8);
        } else {
            if b'a' <= c && c <= b'z' {
                has_lower = true;
            }
            lower.push(c);
        }
        i = i + 1;
    }
    if has_lower && has_upper {
        proof {
            assert forall|owner: Word12, hrp_s: Seq<u8>, bytes: [u8; 48], data: [u8; 77]|
                canonical_word12(owner) && valid_hrp_bytes(hrp_s)
                    && #[trigger] encode_address_spec(owner, hrp_s, bytes, data, addr@) implies false by {
                lemma_encode_address_spec_props(owner, hrp_s, bytes, data, addr@);
            };
        }
        return None;
    }
    // Find last '1' (`lower.rfind('1')`).
    let mut pos: usize = 0;
    let mut found_sep = false;
    let mut s: usize = 0;
    while s < lower.len()
        invariant
            0 <= s <= lower.len(),
            found_sep ==> (pos < s && lower[pos as int] == b'1'),
            forall|j: int| 0 <= j < s && lower[j] == b'1' ==> (found_sep && j <= pos as int),
        decreases lower.len() - s,
    {
        if lower[s] == b'1' {
            pos = s;
            found_sep = true;
        }
        s = s + 1;
    }
    if !found_sep || pos == 0 || lower.len() - pos != 84 {
        proof {
            assert forall|owner: Word12, hrp: Seq<u8>, bytes: [u8; 48], data: [u8; 77]|
                canonical_word12(owner) && valid_hrp_bytes(hrp)
                    && #[trigger] encode_address_spec(owner, hrp, bytes, data, addr@) implies false by {
                lemma_encode_address_spec_props(owner, hrp, bytes, data, addr@);
                assert(lower@ =~= addr@);
                assert(lower[hrp.len() as int] == b'1');
                assert(found_sep && hrp.len() <= pos as int);
                if (pos as int) > hrp.len() {
                    assert(addr[pos as int] != b'1');
                }
            };
        }
        return None;
    }

    // Extract HRP.
    let mut hrp: Vec<u8> = Vec::new();
    let mut hi: usize = 0;
    while hi < pos
        invariant
            0 <= hi <= pos,
            pos <= 83,
            pos < lower.len(),
            forall|j: int| 0 <= j < lower.len() ==> 33u8 <= lower[j] <= 126u8 && !(b'A' <= lower[j] && lower[j] <= b'Z'),
            hrp@ =~= lower@.subrange(0, hi as int),
        decreases pos - hi,
    {
        hrp.push(lower[hi]);
        hi = hi + 1;
    }

    // Decode 83 data+checksum characters (`77 + 6`).
    let mut data_all: Vec<u8> = Vec::new();
    let mut di: usize = 0;
    while di < 83
        invariant
            0 <= di <= 83,
            lower.len() == addr.len(),
            pos + 84 == lower.len(),
            forall|j: int| 0 <= j < addr.len() ==> (!(b'A' <= addr[j] && addr[j] <= b'Z') ==> lower[j] == addr[j]),
            data_all.len() == di,
            forall|j: int| 0 <= j < di ==> {
                &&& data_all[j] < 32u8
                &&& bech32_val_spec(lower[pos + 1 + j]) == Some(data_all[j])
            },
        decreases 83 - di,
    {
        let ch = lower[pos + 1 + di];
        match bech32_decode_char(ch) {
            Some(v) => data_all.push(v),
            None => {
                proof {
                    assert forall|owner: Word12, hrp_s: Seq<u8>, bytes: [u8; 48], data: [u8; 77]|
                        canonical_word12(owner) && valid_hrp_bytes(hrp_s)
                            && #[trigger] encode_address_spec(owner, hrp_s, bytes, data, addr@) implies false by {
                        lemma_encode_address_spec_props(owner, hrp_s, bytes, data, addr@);
                        assert(lower@ =~= addr@);
                        assert(pos == hrp_s.len());
                        if di < 77 {
                            lemma_bech32_charset_bijection(data[di as int], data[di as int]);
                        } else {
                            let prefix = hrp_expand_spec(hrp_s) + data@;
                            let pm = bech32_polymod_spec(prefix + zero_6_spec()) ^ BECH32M_CONST;
                            let cs = checksum_6_spec(pm);
                            let cj = (di as int) - 77;
                            lemma_bech32_charset_bijection(cs[cj], cs[cj]);
                        }
                    };
                }
                return None;
            }
        }
        di = di + 1;
    }

    // Verify BIP-350 polymod checksum.
    let mut values = hrp_expand(hrp.as_slice());
    let ghost hrp_exp = values@;
    let mut vi: usize = 0;
    while vi < 83
        invariant
            0 <= vi <= 83,
            data_all.len() == 83,
            hrp_exp == hrp_expand_spec(hrp@),
            forall|j: int| 0 <= j < hrp_exp.len() ==> hrp_exp[j] < 32u8,
            forall|j: int| 0 <= j < 83 ==> data_all[j] < 32u8,
            values@ =~= hrp_exp + data_all@.subrange(0, vi as int),
        decreases 83 - vi,
    {
        values.push(data_all[vi]);
        vi = vi + 1;
    }
    assert(data_all@.subrange(0, 83) =~= data_all@);
    proof {
        assert forall|j: int| 0 <= j < values.len() implies values[j] < 32u8 by {
            if j < hrp_exp.len() { assert(values[j] == hrp_exp[j]); }
            else { assert(values[j] == data_all[j - hrp_exp.len()]); }
        };
    }
    if bech32_polymod(values.as_slice()) != BECH32M_CONST {
        proof {
            assert forall|owner: Word12, hrp_s: Seq<u8>, bytes: [u8; 48], data: [u8; 77]|
                canonical_word12(owner) && valid_hrp_bytes(hrp_s)
                    && #[trigger] encode_address_spec(owner, hrp_s, bytes, data, addr@) implies false by {
                lemma_encode_address_spec_props(owner, hrp_s, bytes, data, addr@);
                assert(lower@ =~= addr@);
                assert(pos == hrp_s.len());
                assert(hrp@ =~= hrp_s);
                let prefix = hrp_expand_spec(hrp_s) + data@;
                let pm = bech32_polymod_spec(prefix + zero_6_spec()) ^ BECH32M_CONST;
                let cs = checksum_6_spec(pm);
                assert forall|j: int| 0 <= j < 77 implies data_all[j] == data[j] by {
                    lemma_bech32_charset_bijection(data[j], data[j]);
                };
                assert forall|j: int| 0 <= j < 6 implies data_all[77 + j] == cs[j] by {
                    lemma_bech32_charset_bijection(cs[j], cs[j]);
                };
                assert(values@ =~= prefix + cs);
            };
        }
        return None;
    }

    // Copy 77 payload quintets and convert 5->8 (strict, pad=false).
    let mut payload_q = [0u8; 77];
    let mut qi: usize = 0;
    while qi < 77
        invariant
            0 <= qi <= 77,
            data_all.len() == 83,
            forall|j: int| 0 <= j < qi ==> payload_q[j] == data_all[j],
        decreases 77 - qi,
    {
        let ghost prev = payload_q;
        payload_q[qi] = data_all[qi];
        proof {
            assert forall|j: int| 0 <= j < (qi + 1) as int implies payload_q[j] == data_all[j] by {
                if j < qi as int { assert(payload_q[j] == prev[j]); }
            };
        }
        qi = qi + 1;
    }
    let payload_bytes = match convertbits_5to8_77(&payload_q) {
        Some(b) => b,
        None => {
            proof {
                assert forall|owner: Word12, hrp_s: Seq<u8>, bytes: [u8; 48], data: [u8; 77]|
                    canonical_word12(owner) && valid_hrp_bytes(hrp_s)
                        && #[trigger] encode_address_spec(owner, hrp_s, bytes, data, addr@) implies false by {
                    lemma_encode_address_spec_props(owner, hrp_s, bytes, data, addr@);
                    assert(lower@ =~= addr@);
                    assert(pos == hrp_s.len());
                    assert forall|j: int| 0 <= j < 77 implies payload_q[j] == data[j] by {
                        lemma_bech32_charset_bijection(data[j], data[j]);
                    };
                    assert(payload_q =~= data);
                };
            }
            return None;
        }
    };
    let owner = match word_from_bytes_checked_12(&payload_bytes) {
        Some(w) => w,
        None => {
            proof {
                assert forall|owner: Word12, hrp_s: Seq<u8>, bytes: [u8; 48], data: [u8; 77]|
                    canonical_word12(owner) && valid_hrp_bytes(hrp_s)
                        && #[trigger] encode_address_spec(owner, hrp_s, bytes, data, addr@) implies false by {
                    lemma_encode_address_spec_props(owner, hrp_s, bytes, data, addr@);
                    assert(lower@ =~= addr@);
                    assert(pos == hrp_s.len());
                    assert forall|j: int| 0 <= j < 77 implies payload_q[j] == data[j] by {
                        lemma_bech32_charset_bijection(data[j], data[j]);
                    };
                    assert(payload_q =~= data);
                    lemma_quintets_determine_bytes(payload_bytes, bytes, data);
                };
            }
            return None;
        }
    };
    proof {
        assert forall|o_s: Word12, hrp_s: Seq<u8>, bytes: [u8; 48], data: [u8; 77]|
            canonical_word12(o_s) && valid_hrp_bytes(hrp_s)
                && #[trigger] encode_address_spec(o_s, hrp_s, bytes, data, addr@) implies
            hrp@ =~= hrp_s && owner == o_s by {
            lemma_encode_address_spec_props(o_s, hrp_s, bytes, data, addr@);
            assert(lower@ =~= addr@);
            assert(pos == hrp_s.len());
            assert(hrp@ =~= hrp_s);
            assert forall|j: int| 0 <= j < 77 implies payload_q[j] == data[j] by {
                lemma_bech32_charset_bijection(data[j], data[j]);
            };
            assert(payload_q =~= data);
            lemma_quintets_determine_bytes(payload_bytes, bytes, data);
            lemma_word12_bytes_determine_word(owner, o_s, bytes);
        };
    }
    Some((hrp, owner))
}

/// Pure spec injectivity theorem: two distinct `(hrp, owner)` pairs NEVER produce the same
/// Bech32m address bytes (preventing cross-owner or cross-network address collisions).
pub proof fn lemma_encode_address_injective(
    o1: Word12, h1: Seq<u8>, b1: [u8; 48], d1: [u8; 77],
    o2: Word12, h2: Seq<u8>, b2: [u8; 48], d2: [u8; 77],
    out: Seq<u8>,
)
    requires
        canonical_word12(o1),
        canonical_word12(o2),
        valid_hrp_bytes(h1),
        valid_hrp_bytes(h2),
        encode_address_spec(o1, h1, b1, d1, out),
        encode_address_spec(o2, h2, b2, d2, out),
    ensures
        h1 =~= h2,
        o1 == o2,
{
    lemma_encode_address_spec_props(o1, h1, b1, d1, out);
    lemma_encode_address_spec_props(o2, h2, b2, d2, out);
    assert(out.len() == h1.len() + 84 && out.len() == h2.len() + 84);
    assert(h1.len() == h2.len());
    assert(h1 =~= out.subrange(0, h1.len() as int));
    assert(h2 =~= out.subrange(0, h2.len() as int));
    assert(h1 =~= h2);
    assert forall|i: int| 0 <= i < 77 implies d1[i] == d2[i] by {
        assert(bech32_char_spec(d1[i]) == bech32_char_spec(d2[i]));
        lemma_bech32_charset_bijection(d1[i], d2[i]);
    };
    assert(d1 =~= d2);
    lemma_quintets_determine_bytes(b1, b2, d1);
    lemma_word12_bytes_determine_word(o1, o2, b1);
}

/// Exec round-trip theorem: `decode_address(encode_address(o, h))` ALWAYS returns `Some((h, o))`.
pub fn exec_address_roundtrip(owner: &Word12, hrp: &[u8])
    requires
        canonical_word12(*owner),
        valid_hrp_bytes(hrp@),
{
    let addr = encode_address(owner, hrp);
    let dec = decode_address(addr.as_slice());
    match dec {
        Some((gh, go)) => {
            assert(gh@ =~= hrp@ && go == *owner);
        }
        None => {
            assert(false);
        }
    }
}

/// Verified BIP-350 canonical empty-payload KAT vectors (`wallet_kdf.rs:332-335`):
/// `"a"` -> `"a1lqfn3a"` and `"?"` -> `"?1v759aa"`.
pub proof fn lemma_bip350_canonical_kats()
    ensures
        ({
            // hrp_expand("a") = [3, 0, 1]
            let s0 = polymod_step_spec(1u32, 3u8);
            let s1 = polymod_step_spec(s0, 0u8);
            let s2 = polymod_step_spec(s1, 1u8);
            let s3 = polymod_step_spec(s2, 0u8);
            let s4 = polymod_step_spec(s3, 0u8);
            let s5 = polymod_step_spec(s4, 0u8);
            let s6 = polymod_step_spec(s5, 0u8);
            let s7 = polymod_step_spec(s6, 0u8);
            let s8 = polymod_step_spec(s7, 0u8);
            let pm = s8 ^ BECH32M_CONST;
            bech32_char_spec(((pm >> 25u32) & 31u32) as u8) == b'l'
                && bech32_char_spec(((pm >> 20u32) & 31u32) as u8) == b'q'
                && bech32_char_spec(((pm >> 15u32) & 31u32) as u8) == b'f'
                && bech32_char_spec(((pm >> 10u32) & 31u32) as u8) == b'n'
                && bech32_char_spec(((pm >> 5u32) & 31u32) as u8) == b'3'
                && bech32_char_spec((pm & 31u32) as u8) == b'a'
        }),
        ({
            // hrp_expand("?") = [1, 0, 31]
            let s0 = polymod_step_spec(1u32, 1u8);
            let s1 = polymod_step_spec(s0, 0u8);
            let s2 = polymod_step_spec(s1, 31u8);
            let s3 = polymod_step_spec(s2, 0u8);
            let s4 = polymod_step_spec(s3, 0u8);
            let s5 = polymod_step_spec(s4, 0u8);
            let s6 = polymod_step_spec(s5, 0u8);
            let s7 = polymod_step_spec(s6, 0u8);
            let s8 = polymod_step_spec(s7, 0u8);
            let pm = s8 ^ BECH32M_CONST;
            bech32_char_spec(((pm >> 25u32) & 31u32) as u8) == b'v'
                && bech32_char_spec(((pm >> 20u32) & 31u32) as u8) == b'7'
                && bech32_char_spec(((pm >> 15u32) & 31u32) as u8) == b'5'
                && bech32_char_spec(((pm >> 10u32) & 31u32) as u8) == b'9'
                && bech32_char_spec(((pm >> 5u32) & 31u32) as u8) == b'a'
                && bech32_char_spec((pm & 31u32) as u8) == b'a'
        }),
{
    assert_by_compute(({
        let s0 = polymod_step_spec(1u32, 3u8);
        let s1 = polymod_step_spec(s0, 0u8);
        let s2 = polymod_step_spec(s1, 1u8);
        let s3 = polymod_step_spec(s2, 0u8);
        let s4 = polymod_step_spec(s3, 0u8);
        let s5 = polymod_step_spec(s4, 0u8);
        let s6 = polymod_step_spec(s5, 0u8);
        let s7 = polymod_step_spec(s6, 0u8);
        let s8 = polymod_step_spec(s7, 0u8);
        let pm = s8 ^ BECH32M_CONST;
        bech32_char_spec(((pm >> 25u32) & 31u32) as u8) == b'l'
            && bech32_char_spec(((pm >> 20u32) & 31u32) as u8) == b'q'
            && bech32_char_spec(((pm >> 15u32) & 31u32) as u8) == b'f'
            && bech32_char_spec(((pm >> 10u32) & 31u32) as u8) == b'n'
            && bech32_char_spec(((pm >> 5u32) & 31u32) as u8) == b'3'
            && bech32_char_spec((pm & 31u32) as u8) == b'a'
    }));
    assert_by_compute(({
        let s0 = polymod_step_spec(1u32, 1u8);
        let s1 = polymod_step_spec(s0, 0u8);
        let s2 = polymod_step_spec(s1, 31u8);
        let s3 = polymod_step_spec(s2, 0u8);
        let s4 = polymod_step_spec(s3, 0u8);
        let s5 = polymod_step_spec(s4, 0u8);
        let s6 = polymod_step_spec(s5, 0u8);
        let s7 = polymod_step_spec(s6, 0u8);
        let s8 = polymod_step_spec(s7, 0u8);
        let pm = s8 ^ BECH32M_CONST;
        bech32_char_spec(((pm >> 25u32) & 31u32) as u8) == b'v'
            && bech32_char_spec(((pm >> 20u32) & 31u32) as u8) == b'7'
            && bech32_char_spec(((pm >> 15u32) & 31u32) as u8) == b'5'
            && bech32_char_spec(((pm >> 10u32) & 31u32) as u8) == b'9'
            && bech32_char_spec(((pm >> 5u32) & 31u32) as u8) == b'a'
            && bech32_char_spec((pm & 31u32) as u8) == b'a'
    }));
}

} // verus!

fn main() {}
