//! Verus verification of `prover/validity/src/tx_wire.rs`:
//! the cursor `Cur` and all four canonical tail parsers (`parse_matured`, `parse_releases`,
//! `parse_release_witnesses`, `parse_tx` / `deserialize`) plus their matching serializers.
//!
//! Proves under `verus --no-cheating`:
//!   1. `Cur` (`take`, `read_u8`, `read_u32`, `read_u64`, `read_word`): panic-freedom, exact
//!      cursor advancement, exact LE decoding, and strict KoalaBear canonicality (`< P`).
//!      Explicitly surfaces the `b.len() <= usize::MAX - u32::MAX` precondition (automatically
//!      satisfied by every Rust slice on 64-bit targets, documenting the 32-bit `self.i + n`
//!      overflow hazard in `Cur::take` in `tx_wire.rs`).
//!   2. `parse_matured` / `serialize_matured`: exact bounds (`n <= MAXCB = 2`, `idx < CAPACITY`),
//!      canonical decode-reencode identity (`serialize(parse(b)) == b`), and wire injectivity.
//!   3. `parse_releases` / `deserialize_releases` / `serialize_releases`: exact bounds
//!      (`n <= MAX_BRIDGE_PROOFS = 32`, canonical `chain_id`/`dest`/`nf`, `net <= A_MAX - F_FEE`,
//!      `idx < CAPACITY`), trailing-byte rejection, decode-reencode identity, and wire injectivity.
//!   4. `parse_release_witnesses` / `serialize_release_witnesses`: exact bounds
//!      (`n <= 32`, `proof_len <= 2^21`, `vk_len <= 2^18`, 5 canonical `param_words`),
//!      decode-reencode identity, and wire injectivity.
//!   5. `parse_tx` / `deserialize_tx` / `try_serialize_tx`: all 3 versions (`v1`, `v2` BRIDGE_LOCK,
//!      `v3` BRIDGE_REGISTER), exact count/amount/index/canonicality bounds, `v2`/`v3`
//!      single-output rule, trailing-byte rejection, decode-reencode identity
//!      (`try_serialize(deserialize(b)) == b`), and wire injectivity
//!      (`spec_tx(a) == spec_tx(b) ==> a == b`, zero txid/wire aliasing).
//!
//! Run via `formal/verus/tx_wire/verify.sh`, which mechanically pins constants and parser guards
//! against `prover/validity/src/{tx_wire.rs, state_machine.rs, hash.rs, indexed_tree_w24.rs,
//! registry_w24.rs}` and executes 7 negative mutation controls.

use vstd::prelude::*;

verus! {

// Consensus constants pinned against prover/validity/src/*.rs
pub const TX_VERSION: u8 = 1;
pub const TX_VERSION_V2: u8 = 2;
pub const TX_VERSION_V3: u8 = 3;
pub const P: u32 = 0x7F00_0001;
pub const N2: usize = 12;
pub const WORD_BYTES: usize = 48;
pub const MAX_INPUTS: usize = 32;
pub const MAX_OUTPUTS: usize = 32;
pub const MAXCB: usize = 2;
pub const F_FEE: u64 = 2;
pub const A_MAX: u64 = 4_294_967_295; // (1u64 << 32) - 1
pub const CAPACITY: u64 = 1_073_741_824; // 1u64 << 30
pub const MAX_BRIDGE_PROOFS: usize = 32;
pub const WIRE_SIG_LEN: usize = 7192;
pub const MAX_RELEASE_PROOF_BYTES: usize = 2_097_152; // 1 << 21
pub const MAX_RELEASE_VK_BYTES: usize = 262_144; // 1 << 18

pub type Word12 = [u32; 12];

pub proof fn lemma_const_identities()
    ensures
        A_MAX == ((1u64 << 32) - 1),
        CAPACITY == (1u64 << 30),
        MAX_RELEASE_PROOF_BYTES == (1usize << 21),
        MAX_RELEASE_VK_BYTES == (1usize << 18),
        WORD_BYTES == N2 * 4,
{
    assert(((1u64 << 32) - 1) == 4_294_967_295u64) by (bit_vector);
    assert((1u64 << 30) == 1_073_741_824u64) by (bit_vector);
    assert((1usize << 21) == 2_097_152usize) by (bit_vector);
    assert((1usize << 18) == 262_144usize) by (bit_vector);
}

// =========================================================================
// 1. Canonical LE primitives & Word12 spec + bitvector lemmas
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

pub open spec fn spec_word12_prefix(w: Word12, k: nat) -> Seq<u8>
    recommends k <= 12,
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        spec_word12_prefix(w, (k - 1) as nat) + u32_to_le_spec(w[(k - 1) as int])
    }
}

pub open spec fn spec_word12(w: Word12) -> Seq<u8> {
    spec_word12_prefix(w, 12)
}

pub proof fn lemma_word12_prefix_len(w: Word12, k: nat)
    requires k <= 12,
    ensures spec_word12_prefix(w, k).len() == 4 * k,
    decreases k,
{
    if k > 0 {
        lemma_word12_prefix_len(w, (k - 1) as nat);
    }
}

pub proof fn lemma_word12_limb_bytes(w: Word12, k: nat, j: int)
    requires
        k <= 12,
        0 <= j < k,
    ensures
        spec_word12_prefix(w, k).len() == 4 * k,
        spec_word12_prefix(w, k).subrange(4 * j, 4 * j + 4) =~= u32_to_le_spec(w[j]),
    decreases k,
{
    lemma_word12_prefix_len(w, k);
    if j < (k - 1) as int {
        lemma_word12_limb_bytes(w, (k - 1) as nat, j);
    }
}

pub open spec fn word_limb_at(b: Seq<u8>, off: int, i: int) -> u32
    recommends 0 <= off && off + 48 <= b.len() && 0 <= i < 12,
{
    u32_from_le_spec(b[off + i * 4], b[off + i * 4 + 1], b[off + i * 4 + 2], b[off + i * 4 + 3])
}

pub open spec fn bytes_at_canonical_word(b: Seq<u8>, off: int) -> bool
    recommends 0 <= off && off + 48 <= b.len(),
{
    forall|i: int| 0 <= i < 12 ==> #[trigger] word_limb_at(b, off, i) < P
}

pub proof fn lemma_spec_word12_canonical_bytes(w: Word12, b: Seq<u8>, off: int)
    requires
        is_canonical_word(w),
        0 <= off && off + 48 <= b.len(),
        b.subrange(off, off + 48) =~= spec_word12(w),
    ensures
        bytes_at_canonical_word(b, off),
        forall|i: int| 0 <= i < 12 ==> #[trigger] word_limb_at(b, off, i) == w[i],
{
    assert forall|i: int| 0 <= i < 12 implies #[trigger] word_limb_at(b, off, i) == w[i] by {
        lemma_word12_limb_bytes(w, 12, i);
        let limb = u32_to_le_spec(w[i]);
        assert(b[off + i * 4] == limb[0]);
        assert(b[off + i * 4 + 1] == limb[1]);
        assert(b[off + i * 4 + 2] == limb[2]);
        assert(b[off + i * 4 + 3] == limb[3]);
        lemma_u32_le_from_to(w[i]);
    };
}

pub fn push_u32_le(out: &mut Vec<u8>, x: u32)
    ensures
        final(out)@ =~= old(out)@ + u32_to_le_spec(x),
{
    out.push((x & 0xff) as u8);
    out.push(((x >> 8) & 0xff) as u8);
    out.push(((x >> 16) & 0xff) as u8);
    out.push(((x >> 24) & 0xff) as u8);
}

pub fn push_u64_le(out: &mut Vec<u8>, x: u64)
    ensures
        final(out)@ =~= old(out)@ + u64_to_le_spec(x),
{
    out.push((x & 0xff) as u8);
    out.push(((x >> 8) & 0xff) as u8);
    out.push(((x >> 16) & 0xff) as u8);
    out.push(((x >> 24) & 0xff) as u8);
    out.push(((x >> 32) & 0xff) as u8);
    out.push(((x >> 40) & 0xff) as u8);
    out.push(((x >> 48) & 0xff) as u8);
    out.push(((x >> 56) & 0xff) as u8);
}

pub fn push_slice(out: &mut Vec<u8>, s: &[u8])
    ensures
        final(out)@ =~= old(out)@ + s@,
{
    let ghost orig = out@;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s.len(),
            out@ =~= orig + s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        out.push(s[i]);
        i = i + 1;
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);
}

pub fn push_word12(out: &mut Vec<u8>, w: &Word12)
    ensures
        final(out)@ =~= old(out)@ + spec_word12(*w),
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

// =========================================================================
// 2. Wire data types & TxError (in `tx_wire.rs`)
// =========================================================================

#[derive(PartialEq, Eq)]
pub enum TxError {
    BadVersion,
    TooManyInputs,
    TooManyOutputs,
    AmountOverflow,
    NonCanonicalWord,
    Short,
    Trailing,
    IndexOutOfRange,
    TooManyMatured,
    BridgeLockInvalidOutputs,
    RegisterInvalidOutputs,
    TooManyReleases,
    TooLong,
}

pub struct LockFields {
    pub chain_id: Word12,
    pub a_lock: u64,
    pub mint_selector: u32,
    pub dest: Word12,
    pub nonce: Word12,
}

pub struct RegParams {
    pub burn_contract: Word12,
    pub anchor_genesis: Word12,
    pub recovery_rule: Word12,
    pub release_vk_commit: Word12,
    pub envelope_version: u32,
    pub staleness_window: u32,
}

pub struct WireInput {
    pub amount: u64,
    pub owner: Word12,
    pub salt: Word12,
    pub idx: u32,
    pub sig: Vec<u8>,
}

pub struct WireOutput {
    pub amount: u64,
    pub owner: Word12,
    pub salt: Word12,
    pub idx: u32,
}

pub struct WireTx {
    pub version: u8,
    pub fee_max: u64,
    pub expiry_height: u64,
    pub inputs: Vec<WireInput>,
    pub outputs: Vec<WireOutput>,
    pub lock: Option<LockFields>,
    pub reg_params: Option<RegParams>,
}

pub struct WireRelease {
    pub chain_id: Word12,
    pub net: u64,
    pub dest: Word12,
    pub nf: Word12,
    pub idx: u32,
}

pub struct WireReleaseWitness {
    pub proof_bytes: Vec<u8>,
    pub vk_bytes: Vec<u8>,
    pub param_words: [Word12; 5],
}

// =========================================================================
// 3. Cursor `Cur` (in `tx_wire.rs`)
// =========================================================================

pub struct Cur<'a> {
    pub b: &'a [u8],
    pub i: usize,
}

impl<'a> Cur<'a> {
    /// Mirrors `Cur::take` in `tx_wire.rs`. Precondition `old(self).i <= usize::MAX - n` makes
    /// explicit the 64-bit assumption (`self.i <= isize::MAX`, `n <= u32::MAX`) on `self.i + n`.
    pub fn take(&mut self, n: usize) -> (res: Result<&'a [u8], TxError>)
        requires
            old(self).i <= old(self).b.len(),
            old(self).i <= usize::MAX - n,
        ensures
            final(self).b@ == old(self).b@,
            final(self).i <= final(self).b.len(),
            match res {
                Ok(s) => {
                    &&& old(self).i + n <= old(self).b.len()
                    &&& final(self).i == old(self).i + n
                    &&& s@ =~= old(self).b@.subrange(old(self).i as int, (old(self).i + n) as int)
                }
                Err(e) => {
                    &&& e == TxError::Short
                    &&& old(self).i + n > old(self).b.len()
                    &&& final(self).i == old(self).i
                }
            },
    {
        if self.i + n > self.b.len() {
            return Err(TxError::Short);
        }
        let start = self.i;
        let end = self.i + n;
        let s = vstd::slice::slice_subrange(self.b, start, end);
        self.i = end;
        Ok(s)
    }

    pub fn read_u8(&mut self) -> (res: Result<u8, TxError>)
        requires
            old(self).i <= old(self).b.len(),
            old(self).b.len() <= usize::MAX - 48,
        ensures
            final(self).b@ == old(self).b@,
            final(self).i <= final(self).b.len(),
            match res {
                Ok(v) => {
                    &&& old(self).i + 1 <= old(self).b.len()
                    &&& final(self).i == old(self).i + 1
                    &&& v == old(self).b[old(self).i as int]
                    &&& old(self).b@.subrange(old(self).i as int, final(self).i as int) =~= seq![v]
                }
                Err(e) => {
                    &&& e == TxError::Short
                    &&& old(self).i + 1 > old(self).b.len()
                }
            },
    {
        let s = self.take(1)?;
        Ok(s[0])
    }

    pub fn read_u32(&mut self) -> (res: Result<u32, TxError>)
        requires
            old(self).i <= old(self).b.len(),
            old(self).b.len() <= usize::MAX - 48,
        ensures
            final(self).b@ == old(self).b@,
            final(self).i <= final(self).b.len(),
            match res {
                Ok(v) => {
                    &&& old(self).i + 4 <= old(self).b.len()
                    &&& final(self).i == old(self).i + 4
                    &&& v == u32_from_le_spec(
                        old(self).b[old(self).i as int],
                        old(self).b[old(self).i + 1],
                        old(self).b[old(self).i + 2],
                        old(self).b[old(self).i + 3],
                    )
                    &&& old(self).b@.subrange(old(self).i as int, final(self).i as int) =~= u32_to_le_spec(v)
                }
                Err(e) => {
                    &&& e == TxError::Short
                    &&& old(self).i + 4 > old(self).b.len()
                }
            },
    {
        let s = self.take(4)?;
        let v = (s[0] as u32)
            | ((s[1] as u32) << 8)
            | ((s[2] as u32) << 16)
            | ((s[3] as u32) << 24);
        proof {
            lemma_u32_le_to_from(s[0], s[1], s[2], s[3]);
        }
        Ok(v)
    }

    pub fn read_u64(&mut self) -> (res: Result<u64, TxError>)
        requires
            old(self).i <= old(self).b.len(),
            old(self).b.len() <= usize::MAX - 48,
        ensures
            final(self).b@ == old(self).b@,
            final(self).i <= final(self).b.len(),
            match res {
                Ok(v) => {
                    &&& old(self).i + 8 <= old(self).b.len()
                    &&& final(self).i == old(self).i + 8
                    &&& v == u64_from_le_spec(
                        old(self).b[old(self).i as int],
                        old(self).b[old(self).i + 1],
                        old(self).b[old(self).i + 2],
                        old(self).b[old(self).i + 3],
                        old(self).b[old(self).i + 4],
                        old(self).b[old(self).i + 5],
                        old(self).b[old(self).i + 6],
                        old(self).b[old(self).i + 7],
                    )
                    &&& old(self).b@.subrange(old(self).i as int, final(self).i as int) =~= u64_to_le_spec(v)
                }
                Err(e) => {
                    &&& e == TxError::Short
                    &&& old(self).i + 8 > old(self).b.len()
                }
            },
    {
        let s = self.take(8)?;
        let v = (s[0] as u64)
            | ((s[1] as u64) << 8)
            | ((s[2] as u64) << 16)
            | ((s[3] as u64) << 24)
            | ((s[4] as u64) << 32)
            | ((s[5] as u64) << 40)
            | ((s[6] as u64) << 48)
            | ((s[7] as u64) << 56);
        proof {
            lemma_u64_le_to_from(s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]);
        }
        Ok(v)
    }

    pub fn read_word(&mut self) -> (res: Result<Word12, TxError>)
        requires
            old(self).i <= old(self).b.len(),
            old(self).b.len() <= usize::MAX - 48,
        ensures
            final(self).b@ == old(self).b@,
            final(self).i <= final(self).b.len(),
            match res {
                Ok(w) => {
                    &&& old(self).i + WORD_BYTES <= old(self).b.len()
                    &&& final(self).i == old(self).i + WORD_BYTES
                    &&& is_canonical_word(w)
                    &&& bytes_at_canonical_word(old(self).b@, old(self).i as int)
                    &&& old(self).b@.subrange(old(self).i as int, final(self).i as int) =~= spec_word12(w)
                }
                Err(TxError::Short) => old(self).i + WORD_BYTES > old(self).b.len(),
                Err(TxError::NonCanonicalWord) => {
                    &&& old(self).i + WORD_BYTES <= old(self).b.len()
                    &&& !bytes_at_canonical_word(old(self).b@, old(self).i as int)
                }
                Err(_) => false,
            },
    {
        let ghost start = self.i as int;
        let s = self.take(WORD_BYTES)?;
        let mut w: [u32; 12] = [0u32; 12];
        let mut k: usize = 0;
        while k < N2
            invariant
                0 <= k <= N2,
                0 <= start,
                start == old(self).i as int,
                self.b@ == old(self).b@,
                self.i == start + 48,
                start + 48 <= self.b.len(),
                s@ =~= self.b@.subrange(start, start + 48),
                forall|j: int| 0 <= j < k ==> {
                    &&& w[j] == #[trigger] word_limb_at(self.b@, start, j)
                    &&& w[j] < P
                },
                self.b@.subrange(start, start + 4 * k) =~= spec_word12_prefix(w, k as nat),
            decreases N2 - k,
        {
            let off = k * 4;
            let b0 = s[off];
            let b1 = s[off + 1];
            let b2 = s[off + 2];
            let b3 = s[off + 3];
            let v = (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24);
            assert(v == word_limb_at(self.b@, start, k as int));
            if v >= P {
                return Err(TxError::NonCanonicalWord);
            }
            let ghost prev = w;
            w[k] = v;
            proof {
                lemma_u32_le_to_from(b0, b1, b2, b3);
                assert forall|j: int| 0 <= j < (k + 1) as int implies {
                    &&& w[j] == #[trigger] word_limb_at(self.b@, start, j)
                    &&& w[j] < P
                } by {
                    if j < k as int {
                        assert(w[j] == prev[j]);
                    }
                };
                lemma_word12_prefix_eq_on_prefix(prev, w, k as nat);
                assert(self.b@.subrange(start, start + 4 * (k + 1))
                    =~= self.b@.subrange(start, start + 4 * k) + self.b@.subrange(start + 4 * k, start + 4 * (k + 1)));
                assert(self.b@.subrange(start + 4 * k, start + 4 * (k + 1)) =~= u32_to_le_spec(v));
            }
            k = k + 1;
        }
        proof {
            assert forall|j: int| 0 <= j < 12 implies w[j] < P by {
                assert(w[j] == word_limb_at(self.b@, start, j));
            };
        }
        Ok(w)
    }
}

pub proof fn lemma_word12_prefix_eq_on_prefix(a: Word12, b: Word12, k: nat)
    requires
        k <= 12,
        forall|j: int| 0 <= j < k ==> a[j] == b[j],
    ensures
        spec_word12_prefix(a, k) =~= spec_word12_prefix(b, k),
    decreases k,
{
    if k > 0 {
        lemma_word12_prefix_eq_on_prefix(a, b, (k - 1) as nat);
    }
}

// =========================================================================
// 4. Tail Parser 1: `parse_matured` & `serialize_matured` (in `tx_wire.rs`)
// =========================================================================

pub open spec fn valid_matured(xs: Seq<u32>) -> bool {
    xs.len() <= MAXCB
        && forall|k: int| 0 <= k < xs.len() ==> (xs[k] as u64) < CAPACITY
}

pub open spec fn spec_matured_items(xs: Seq<u32>) -> Seq<u8>
    decreases xs.len(),
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        spec_matured_items(xs.drop_last()) + u32_to_le_spec(xs.last())
    }
}

pub open spec fn spec_matured(xs: Seq<u32>) -> Seq<u8> {
    u32_to_le_spec(xs.len() as u32) + spec_matured_items(xs)
}

pub fn serialize_matured(xs: &[u32]) -> (out: Vec<u8>)
    requires
        xs.len() <= MAXCB,
    ensures
        out@ =~= spec_matured(xs@),
{
    let mut o: Vec<u8> = Vec::new();
    push_u32_le(&mut o, xs.len() as u32);
    let mut k: usize = 0;
    while k < xs.len()
        invariant
            0 <= k <= xs.len(),
            o@ =~= u32_to_le_spec(xs.len() as u32) + spec_matured_items(xs@.subrange(0, k as int)),
        decreases xs.len() - k,
    {
        push_u32_le(&mut o, xs[k]);
        proof {
            let sub_next = xs@.subrange(0, (k + 1) as int);
            assert(sub_next.drop_last() =~= xs@.subrange(0, k as int));
            assert(sub_next.last() == xs[k as int]);
        }
        k = k + 1;
    }
    assert(xs@.subrange(0, xs.len() as int) =~= xs@);
    o
}

pub fn parse_matured(c: &mut Cur<'_>) -> (res: Result<Vec<u32>, TxError>)
    requires
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - 48,
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(v) => {
                &&& valid_matured(v@)
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_matured(v@)
            }
            Err(_) => true,
        },
{
    let ghost start = c.i as int;
    let n = c.read_u32()? as usize;
    if n > MAXCB {
        return Err(TxError::TooManyMatured);
    }
    let mut v: Vec<u32> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n <= MAXCB,
            c.b@ == old(c).b@,
            0 <= start <= c.i <= c.b.len(),
            c.b.len() <= usize::MAX - 48,
            v.len() == k,
            forall|j: int| 0 <= j < k ==> (v[j] as u64) < CAPACITY,
            c.b@.subrange(start, c.i as int) =~= u32_to_le_spec(n as u32) + spec_matured_items(v@),
        decreases n - k,
    {
        let ghost pre_i = c.i as int;
        let idx = c.read_u32()?;
        if (idx as u64) >= CAPACITY {
            return Err(TxError::IndexOutOfRange);
        }
        let ghost prev_v = v@;
        v.push(idx);
        proof {
            assert(v@.drop_last() =~= prev_v);
            assert(v@.last() == idx);
            assert(c.b@.subrange(start, c.i as int)
                =~= c.b@.subrange(start, pre_i) + c.b@.subrange(pre_i, c.i as int));
        }
        k = k + 1;
    }
    Ok(v)
}

// =========================================================================
// 5. Tail Parser 2: `parse_releases` & `serialize_releases` (in `tx_wire.rs`)
// =========================================================================

pub open spec fn valid_release(r: WireRelease) -> bool {
    &&& is_canonical_word(r.chain_id)
    &&& r.net <= A_MAX - F_FEE
    &&& is_canonical_word(r.dest)
    &&& is_canonical_word(r.nf)
    &&& (r.idx as u64) < CAPACITY
}

pub open spec fn valid_releases(rs: Seq<WireRelease>) -> bool {
    rs.len() <= MAX_BRIDGE_PROOFS
        && forall|k: int| 0 <= k < rs.len() ==> valid_release(rs[k])
}

pub open spec fn spec_release(r: WireRelease) -> Seq<u8> {
    spec_word12(r.chain_id)
        + u64_to_le_spec(r.net)
        + spec_word12(r.dest)
        + spec_word12(r.nf)
        + u32_to_le_spec(r.idx)
}

pub open spec fn spec_releases_items(rs: Seq<WireRelease>) -> Seq<u8>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Seq::empty()
    } else {
        spec_releases_items(rs.drop_last()) + spec_release(rs.last())
    }
}

pub open spec fn spec_releases(rs: Seq<WireRelease>) -> Seq<u8> {
    u32_to_le_spec(rs.len() as u32) + spec_releases_items(rs)
}

pub fn serialize_releases(releases: &[WireRelease]) -> (out: Vec<u8>)
    requires
        releases.len() <= MAX_BRIDGE_PROOFS,
    ensures
        out@ =~= spec_releases(releases@),
{
    let mut o: Vec<u8> = Vec::new();
    push_u32_le(&mut o, releases.len() as u32);
    let mut k: usize = 0;
    while k < releases.len()
        invariant
            0 <= k <= releases.len(),
            o@ =~= u32_to_le_spec(releases.len() as u32) + spec_releases_items(releases@.subrange(0, k as int)),
        decreases releases.len() - k,
    {
        let r = &releases[k];
        push_word12(&mut o, &r.chain_id);
        push_u64_le(&mut o, r.net);
        push_word12(&mut o, &r.dest);
        push_word12(&mut o, &r.nf);
        push_u32_le(&mut o, r.idx);
        proof {
            let sub_next = releases@.subrange(0, (k + 1) as int);
            assert(sub_next.drop_last() =~= releases@.subrange(0, k as int));
            assert(sub_next.last() == releases[k as int]);
        }
        k = k + 1;
    }
    assert(releases@.subrange(0, releases.len() as int) =~= releases@);
    o
}

pub fn parse_releases(c: &mut Cur<'_>) -> (res: Result<Vec<WireRelease>, TxError>)
    requires
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - 48,
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(v) => {
                &&& valid_releases(v@)
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_releases(v@)
            }
            Err(_) => true,
        },
{
    let ghost start = c.i as int;
    let n = c.read_u32()? as usize;
    if n > MAX_BRIDGE_PROOFS {
        return Err(TxError::TooManyReleases);
    }
    let mut v: Vec<WireRelease> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n <= MAX_BRIDGE_PROOFS,
            c.b@ == old(c).b@,
            0 <= start <= c.i <= c.b.len(),
            c.b.len() <= usize::MAX - 48,
            v.len() == k,
            forall|j: int| 0 <= j < k ==> valid_release(v[j]),
            c.b@.subrange(start, c.i as int) =~= u32_to_le_spec(n as u32) + spec_releases_items(v@),
        decreases n - k,
    {
        let ghost i0 = c.i as int;
        let chain_id = c.read_word()?;
        let ghost i1 = c.i as int;
        let net = c.read_u64()?;
        if net > A_MAX - F_FEE {
            return Err(TxError::AmountOverflow);
        }
        let ghost i2 = c.i as int;
        let dest = c.read_word()?;
        let ghost i3 = c.i as int;
        let nf = c.read_word()?;
        let ghost i4 = c.i as int;
        let idx = c.read_u32()?;
        if (idx as u64) >= CAPACITY {
            return Err(TxError::IndexOutOfRange);
        }
        let r = WireRelease { chain_id, net, dest, nf, idx };
        let ghost prev_v = v@;
        v.push(r);
        proof {
            assert(v@.drop_last() =~= prev_v);
            assert(c.b@.subrange(i0, c.i as int)
                =~= c.b@.subrange(i0, i1)
                    + c.b@.subrange(i1, i2)
                    + c.b@.subrange(i2, i3)
                    + c.b@.subrange(i3, i4)
                    + c.b@.subrange(i4, c.i as int));
            assert(c.b@.subrange(start, c.i as int)
                =~= c.b@.subrange(start, i0) + c.b@.subrange(i0, c.i as int));
        }
        k = k + 1;
    }
    Ok(v)
}

pub fn deserialize_releases(bytes: &[u8]) -> (res: Result<Vec<WireRelease>, TxError>)
    requires
        bytes.len() <= usize::MAX - 48,
    ensures
        match res {
            Ok(v) => valid_releases(v@) && bytes@ =~= spec_releases(v@),
            Err(_) => true,
        },
{
    let mut c = Cur { b: bytes, i: 0 };
    let v = parse_releases(&mut c)?;
    if c.i != bytes.len() {
        return Err(TxError::Trailing);
    }
    assert(bytes@.subrange(0, bytes.len() as int) =~= bytes@);
    Ok(v)
}

// =========================================================================
// 6. Tail Parser 3: `parse_release_witnesses` (in `tx_wire.rs`)
// =========================================================================

pub open spec fn valid_witness(w: WireReleaseWitness) -> bool {
    &&& w.proof_bytes.len() <= MAX_RELEASE_PROOF_BYTES
    &&& w.vk_bytes.len() <= MAX_RELEASE_VK_BYTES
    &&& forall|j: int| 0 <= j < 5 ==> is_canonical_word(w.param_words[j])
}

pub open spec fn valid_witnesses(ws: Seq<WireReleaseWitness>) -> bool {
    ws.len() <= MAX_BRIDGE_PROOFS
        && forall|k: int| 0 <= k < ws.len() ==> valid_witness(ws[k])
}

pub open spec fn spec_param_words_prefix(pws: [Word12; 5], k: nat) -> Seq<u8>
    recommends k <= 5,
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        spec_param_words_prefix(pws, (k - 1) as nat) + spec_word12(pws[(k - 1) as int])
    }
}

pub open spec fn spec_param_words(pws: [Word12; 5]) -> Seq<u8> {
    spec_param_words_prefix(pws, 5)
}

pub proof fn lemma_param_words_prefix_eq(a: [Word12; 5], b: [Word12; 5], k: nat)
    requires
        k <= 5,
        forall|j: int| 0 <= j < k ==> a[j] == b[j],
    ensures
        spec_param_words_prefix(a, k) =~= spec_param_words_prefix(b, k),
    decreases k,
{
    if k > 0 {
        lemma_param_words_prefix_eq(a, b, (k - 1) as nat);
    }
}

pub open spec fn spec_witness(w: WireReleaseWitness) -> Seq<u8> {
    u32_to_le_spec(w.proof_bytes.len() as u32)
        + w.proof_bytes@
        + u32_to_le_spec(w.vk_bytes.len() as u32)
        + w.vk_bytes@
        + spec_param_words(w.param_words)
}

pub open spec fn spec_witnesses_items(ws: Seq<WireReleaseWitness>) -> Seq<u8>
    decreases ws.len(),
{
    if ws.len() == 0 {
        Seq::empty()
    } else {
        spec_witnesses_items(ws.drop_last()) + spec_witness(ws.last())
    }
}

pub open spec fn spec_witnesses(ws: Seq<WireReleaseWitness>) -> Seq<u8> {
    u32_to_le_spec(ws.len() as u32) + spec_witnesses_items(ws)
}

pub fn serialize_release_witnesses(ws: &[WireReleaseWitness]) -> (out: Vec<u8>)
    requires
        ws.len() <= MAX_BRIDGE_PROOFS,
        forall|k: int| 0 <= k < ws.len() ==> valid_witness(ws[k]),
    ensures
        out@ =~= spec_witnesses(ws@),
{
    let mut o: Vec<u8> = Vec::new();
    push_u32_le(&mut o, ws.len() as u32);
    let mut k: usize = 0;
    while k < ws.len()
        invariant
            0 <= k <= ws.len(),
            forall|j: int| 0 <= j < ws.len() ==> valid_witness(ws[j]),
            o@ =~= u32_to_le_spec(ws.len() as u32) + spec_witnesses_items(ws@.subrange(0, k as int)),
        decreases ws.len() - k,
    {
        let w = &ws[k];
        let ghost pre = o@;
        push_u32_le(&mut o, w.proof_bytes.len() as u32);
        push_slice(&mut o, w.proof_bytes.as_slice());
        push_u32_le(&mut o, w.vk_bytes.len() as u32);
        push_slice(&mut o, w.vk_bytes.as_slice());
        let ghost pre_pw = o@;
        let mut p: usize = 0;
        while p < 5
            invariant
                0 <= p <= 5,
                o@ =~= pre_pw + spec_param_words_prefix(w.param_words, p as nat),
            decreases 5 - p,
        {
            push_word12(&mut o, &w.param_words[p]);
            p = p + 1;
        }
        proof {
            let sub_next = ws@.subrange(0, (k + 1) as int);
            assert(sub_next.drop_last() =~= ws@.subrange(0, k as int));
            assert(sub_next.last() == ws[k as int]);
            assert(o@ =~= pre + spec_witness(*w));
        }
        k = k + 1;
    }
    assert(ws@.subrange(0, ws.len() as int) =~= ws@);
    o
}

pub fn parse_release_witnesses(c: &mut Cur<'_>) -> (res: Result<Vec<WireReleaseWitness>, TxError>)
    requires
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - MAX_RELEASE_PROOF_BYTES,
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(v) => {
                &&& valid_witnesses(v@)
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_witnesses(v@)
            }
            Err(_) => true,
        },
{
    let ghost start = c.i as int;
    let n = c.read_u32()? as usize;
    if n > MAX_BRIDGE_PROOFS {
        return Err(TxError::TooManyReleases);
    }
    let mut v: Vec<WireReleaseWitness> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n <= MAX_BRIDGE_PROOFS,
            c.b@ == old(c).b@,
            0 <= start <= c.i <= c.b.len(),
            c.b.len() <= usize::MAX - MAX_RELEASE_PROOF_BYTES,
            v.len() == k,
            forall|j: int| 0 <= j < k ==> valid_witness(v[j]),
            c.b@.subrange(start, c.i as int) =~= u32_to_le_spec(n as u32) + spec_witnesses_items(v@),
        decreases n - k,
    {
        let ghost i0 = c.i as int;
        let proof_len = c.read_u32()? as usize;
        if proof_len > MAX_RELEASE_PROOF_BYTES {
            return Err(TxError::TooLong);
        }
        let ghost i1 = c.i as int;
        let proof_slice = c.take(proof_len)?;
        let mut proof_bytes: Vec<u8> = Vec::new();
        push_slice(&mut proof_bytes, proof_slice);
        let ghost i2 = c.i as int;

        let vk_len = c.read_u32()? as usize;
        if vk_len > MAX_RELEASE_VK_BYTES {
            return Err(TxError::TooLong);
        }
        let ghost i3 = c.i as int;
        let vk_slice = c.take(vk_len)?;
        let mut vk_bytes: Vec<u8> = Vec::new();
        push_slice(&mut vk_bytes, vk_slice);
        let ghost i4 = c.i as int;

        let mut param_words: [Word12; 5] = [[0u32; 12]; 5];
        let mut p: usize = 0;
        while p < 5
            invariant
                0 <= p <= 5,
                c.b@ == old(c).b@,
                0 <= i4 <= c.i <= c.b.len(),
                c.b.len() <= usize::MAX - MAX_RELEASE_PROOF_BYTES,
                forall|j: int| 0 <= j < p ==> is_canonical_word(param_words[j]),
                c.b@.subrange(i4, c.i as int) =~= spec_param_words_prefix(param_words, p as nat),
            decreases 5 - p,
        {
            let ghost pre_p = c.i as int;
            let w = c.read_word()?;
            let ghost prev_pw = param_words;
            param_words[p] = w;
            proof {
                assert forall|j: int| 0 <= j < (p + 1) as int implies is_canonical_word(param_words[j]) by {
                    if j < p as int {
                        assert(param_words[j] == prev_pw[j]);
                    }
                };
                lemma_param_words_prefix_eq(prev_pw, param_words, p as nat);
                assert(c.b@.subrange(i4, c.i as int)
                    =~= c.b@.subrange(i4, pre_p) + c.b@.subrange(pre_p, c.i as int));
            }
            p = p + 1;
        }
        let item = WireReleaseWitness { proof_bytes, vk_bytes, param_words };
        let ghost prev_v = v@;
        v.push(item);
        proof {
            assert(v@.drop_last() =~= prev_v);
            assert(c.b@.subrange(i0, c.i as int)
                =~= c.b@.subrange(i0, i1)
                    + c.b@.subrange(i1, i2)
                    + c.b@.subrange(i2, i3)
                    + c.b@.subrange(i3, i4)
                    + c.b@.subrange(i4, c.i as int));
            assert(c.b@.subrange(start, c.i as int)
                =~= c.b@.subrange(start, i0) + c.b@.subrange(i0, c.i as int));
        }
        k = k + 1;
    }
    Ok(v)
}

// =========================================================================
// 7. Tail Parser 4: `parse_tx` / `deserialize` / `try_serialize` (in `tx_wire.rs`)
// =========================================================================

pub open spec fn valid_lock(l: LockFields) -> bool {
    &&& is_canonical_word(l.chain_id)
    &&& l.a_lock <= A_MAX
    &&& l.mint_selector < P
    &&& is_canonical_word(l.dest)
    &&& is_canonical_word(l.nonce)
}

pub open spec fn valid_reg_params(p: RegParams) -> bool {
    &&& is_canonical_word(p.burn_contract)
    &&& is_canonical_word(p.anchor_genesis)
    &&& is_canonical_word(p.recovery_rule)
    &&& is_canonical_word(p.release_vk_commit)
    &&& p.envelope_version < P
    &&& p.staleness_window < P
}

pub open spec fn valid_input(inp: WireInput) -> bool {
    &&& inp.amount <= A_MAX
    &&& is_canonical_word(inp.owner)
    &&& is_canonical_word(inp.salt)
    &&& (inp.idx as u64) < CAPACITY
    &&& inp.sig.len() <= WIRE_SIG_LEN
}

pub open spec fn valid_output(out: WireOutput) -> bool {
    &&& out.amount <= A_MAX
    &&& is_canonical_word(out.owner)
    &&& is_canonical_word(out.salt)
    &&& (out.idx as u64) < CAPACITY
}

pub open spec fn valid_wire_tx(tx: WireTx) -> bool {
    &&& (tx.version == TX_VERSION || tx.version == TX_VERSION_V2 || tx.version == TX_VERSION_V3)
    &&& tx.inputs.len() <= MAX_INPUTS
    &&& tx.outputs.len() <= MAX_OUTPUTS
    &&& tx.fee_max <= A_MAX
    &&& tx.expiry_height <= A_MAX
    &&& match tx.lock {
        Some(l) => tx.version == TX_VERSION_V2 && tx.outputs.len() == 1 && valid_lock(l),
        None => tx.version != TX_VERSION_V2,
    }
    &&& match tx.reg_params {
        Some(p) => tx.version == TX_VERSION_V3 && tx.outputs.len() == 1 && valid_reg_params(p),
        None => tx.version != TX_VERSION_V3,
    }
    &&& forall|k: int| 0 <= k < tx.inputs.len() ==> valid_input(tx.inputs[k])
    &&& forall|k: int| 0 <= k < tx.outputs.len() ==> valid_output(tx.outputs[k])
}

pub open spec fn spec_lock(l: LockFields) -> Seq<u8> {
    spec_word12(l.chain_id)
        + u64_to_le_spec(l.a_lock)
        + u32_to_le_spec(l.mint_selector)
        + spec_word12(l.dest)
        + spec_word12(l.nonce)
}

pub open spec fn spec_reg_params(p: RegParams) -> Seq<u8> {
    spec_word12(p.burn_contract)
        + spec_word12(p.anchor_genesis)
        + spec_word12(p.recovery_rule)
        + spec_word12(p.release_vk_commit)
        + u32_to_le_spec(p.envelope_version)
        + u32_to_le_spec(p.staleness_window)
}

pub open spec fn spec_input(inp: WireInput) -> Seq<u8> {
    u64_to_le_spec(inp.amount)
        + spec_word12(inp.owner)
        + spec_word12(inp.salt)
        + u32_to_le_spec(inp.idx)
        + u32_to_le_spec(inp.sig.len() as u32)
        + inp.sig@
}

pub open spec fn spec_inputs(inps: Seq<WireInput>) -> Seq<u8>
    decreases inps.len(),
{
    if inps.len() == 0 {
        Seq::empty()
    } else {
        spec_inputs(inps.drop_last()) + spec_input(inps.last())
    }
}

pub open spec fn spec_output(out: WireOutput) -> Seq<u8> {
    u64_to_le_spec(out.amount)
        + spec_word12(out.owner)
        + spec_word12(out.salt)
        + u32_to_le_spec(out.idx)
}

pub open spec fn spec_outputs(outs: Seq<WireOutput>) -> Seq<u8>
    decreases outs.len(),
{
    if outs.len() == 0 {
        Seq::empty()
    } else {
        spec_outputs(outs.drop_last()) + spec_output(outs.last())
    }
}

pub open spec fn spec_tx_header(tx: WireTx) -> Seq<u8> {
    seq![tx.version, tx.inputs.len() as u8, tx.outputs.len() as u8]
        + u64_to_le_spec(tx.fee_max)
        + u64_to_le_spec(tx.expiry_height)
}

pub open spec fn spec_tx_extra(tx: WireTx) -> Seq<u8> {
    if tx.version == TX_VERSION_V2 {
        match tx.lock {
            Some(l) => spec_lock(l),
            None => Seq::empty(),
        }
    } else if tx.version == TX_VERSION_V3 {
        match tx.reg_params {
            Some(p) => spec_reg_params(p),
            None => Seq::empty(),
        }
    } else {
        Seq::empty()
    }
}

pub open spec fn spec_tx(tx: WireTx) -> Seq<u8> {
    spec_tx_header(tx)
        + spec_tx_extra(tx)
        + spec_inputs(tx.inputs@)
        + spec_outputs(tx.outputs@)
}

pub fn push_lock(o: &mut Vec<u8>, l: &LockFields)
    ensures
        final(o)@ =~= old(o)@ + spec_lock(*l),
{
    push_word12(o, &l.chain_id);
    push_u64_le(o, l.a_lock);
    push_u32_le(o, l.mint_selector);
    push_word12(o, &l.dest);
    push_word12(o, &l.nonce);
}

pub fn push_reg_params(o: &mut Vec<u8>, p: &RegParams)
    ensures
        final(o)@ =~= old(o)@ + spec_reg_params(*p),
{
    push_word12(o, &p.burn_contract);
    push_word12(o, &p.anchor_genesis);
    push_word12(o, &p.recovery_rule);
    push_word12(o, &p.release_vk_commit);
    push_u32_le(o, p.envelope_version);
    push_u32_le(o, p.staleness_window);
}

pub fn push_input(o: &mut Vec<u8>, inp: &WireInput)
    ensures
        final(o)@ =~= old(o)@ + spec_input(*inp),
{
    push_u64_le(o, inp.amount);
    push_word12(o, &inp.owner);
    push_word12(o, &inp.salt);
    push_u32_le(o, inp.idx);
    push_u32_le(o, inp.sig.len() as u32);
    push_slice(o, inp.sig.as_slice());
}

pub fn push_output(o: &mut Vec<u8>, out: &WireOutput)
    ensures
        final(o)@ =~= old(o)@ + spec_output(*out),
{
    push_u64_le(o, out.amount);
    push_word12(o, &out.owner);
    push_word12(o, &out.salt);
    push_u32_le(o, out.idx);
}

pub fn push_inputs(o: &mut Vec<u8>, inputs: &[WireInput])
    ensures
        final(o)@ =~= old(o)@ + spec_inputs(inputs@),
{
    let ghost orig = o@;
    let mut i: usize = 0;
    while i < inputs.len()
        invariant
            0 <= i <= inputs.len(),
            o@ =~= orig + spec_inputs(inputs@.subrange(0, i as int)),
        decreases inputs.len() - i,
    {
        let ghost pre = o@;
        push_input(o, &inputs[i]);
        proof {
            let sub_next = inputs@.subrange(0, (i + 1) as int);
            assert(sub_next.drop_last() =~= inputs@.subrange(0, i as int));
            assert(sub_next.last() == inputs[i as int]);
            assert(o@ =~= pre + spec_input(inputs[i as int]));
        }
        i = i + 1;
    }
    assert(inputs@.subrange(0, inputs.len() as int) =~= inputs@);
}

pub fn push_outputs(o: &mut Vec<u8>, outputs: &[WireOutput])
    ensures
        final(o)@ =~= old(o)@ + spec_outputs(outputs@),
{
    let ghost orig = o@;
    let mut j: usize = 0;
    while j < outputs.len()
        invariant
            0 <= j <= outputs.len(),
            o@ =~= orig + spec_outputs(outputs@.subrange(0, j as int)),
        decreases outputs.len() - j,
    {
        let ghost pre = o@;
        push_output(o, &outputs[j]);
        proof {
            let sub_next = outputs@.subrange(0, (j + 1) as int);
            assert(sub_next.drop_last() =~= outputs@.subrange(0, j as int));
            assert(sub_next.last() == outputs[j as int]);
            assert(o@ =~= pre + spec_output(outputs[j as int]));
        }
        j = j + 1;
    }
    assert(outputs@.subrange(0, outputs.len() as int) =~= outputs@);
}

pub fn try_serialize_tx(tx: &WireTx) -> (res: Result<Vec<u8>, TxError>)
    ensures
        match res {
            Ok(out) => {
                &&& tx.inputs.len() <= MAX_INPUTS
                &&& tx.outputs.len() <= MAX_OUTPUTS
                &&& (tx.version == TX_VERSION_V2 ==> tx.lock is Some && tx.outputs.len() == 1)
                &&& (tx.version == TX_VERSION_V3 ==> tx.reg_params is Some)
                &&& out@ =~= spec_tx(*tx)
            }
            Err(_) => {
                tx.inputs.len() > MAX_INPUTS
                    || tx.outputs.len() > MAX_OUTPUTS
                    || (tx.version == TX_VERSION_V2 && (tx.lock is None || tx.outputs.len() != 1))
                    || (tx.version == TX_VERSION_V3 && tx.reg_params is None)
            }
        },
{
    if tx.inputs.len() > MAX_INPUTS {
        return Err(TxError::TooManyInputs);
    }
    if tx.outputs.len() > MAX_OUTPUTS {
        return Err(TxError::TooManyOutputs);
    }
    let mut o: Vec<u8> = Vec::new();
    o.push(tx.version);
    o.push(tx.inputs.len() as u8);
    o.push(tx.outputs.len() as u8);
    push_u64_le(&mut o, tx.fee_max);
    push_u64_le(&mut o, tx.expiry_height);
    assert(o@ =~= spec_tx_header(*tx));

    if tx.version == TX_VERSION_V2 {
        let l = match &tx.lock {
            Some(l) => l,
            None => return Err(TxError::BridgeLockInvalidOutputs),
        };
        if tx.outputs.len() != 1 {
            return Err(TxError::BridgeLockInvalidOutputs);
        }
        push_lock(&mut o, l);
    }
    if tx.version == TX_VERSION_V3 {
        let p = match &tx.reg_params {
            Some(p) => p,
            None => return Err(TxError::RegisterInvalidOutputs),
        };
        push_reg_params(&mut o, p);
    }
    assert(o@ =~= spec_tx_header(*tx) + spec_tx_extra(*tx));
    push_inputs(&mut o, tx.inputs.as_slice());
    push_outputs(&mut o, tx.outputs.as_slice());
    Ok(o)
}

pub fn parse_lock_fields(c: &mut Cur<'_>) -> (res: Result<LockFields, TxError>)
    requires
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - 48,
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(l) => {
                &&& valid_lock(l)
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_lock(l)
            }
            Err(_) => true,
        },
{
    let ghost l0 = c.i as int;
    let chain_id = c.read_word()?;
    let ghost l1 = c.i as int;
    let a_lock = c.read_u64()?;
    if a_lock > A_MAX {
        return Err(TxError::AmountOverflow);
    }
    let ghost l2 = c.i as int;
    let mint_selector = c.read_u32()?;
    if mint_selector >= P {
        return Err(TxError::NonCanonicalWord);
    }
    let ghost l3 = c.i as int;
    let dest = c.read_word()?;
    let ghost l4 = c.i as int;
    let nonce = c.read_word()?;
    let l = LockFields { chain_id, a_lock, mint_selector, dest, nonce };
    proof {
        assert(c.b@.subrange(l0, c.i as int)
            =~= c.b@.subrange(l0, l1)
                + c.b@.subrange(l1, l2)
                + c.b@.subrange(l2, l3)
                + c.b@.subrange(l3, l4)
                + c.b@.subrange(l4, c.i as int));
    }
    Ok(l)
}

pub fn parse_reg_params(c: &mut Cur<'_>) -> (res: Result<RegParams, TxError>)
    requires
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - 48,
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(p) => {
                &&& valid_reg_params(p)
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_reg_params(p)
            }
            Err(_) => true,
        },
{
    let ghost r0 = c.i as int;
    let burn_contract = c.read_word()?;
    let ghost r1 = c.i as int;
    let anchor_genesis = c.read_word()?;
    let ghost r2 = c.i as int;
    let recovery_rule = c.read_word()?;
    let ghost r3 = c.i as int;
    let release_vk_commit = c.read_word()?;
    let ghost r4 = c.i as int;
    let envelope_version = c.read_u32()?;
    if envelope_version >= P {
        return Err(TxError::NonCanonicalWord);
    }
    let ghost r5 = c.i as int;
    let staleness_window = c.read_u32()?;
    if staleness_window >= P {
        return Err(TxError::NonCanonicalWord);
    }
    let p = RegParams {
        burn_contract,
        anchor_genesis,
        recovery_rule,
        release_vk_commit,
        envelope_version,
        staleness_window,
    };
    proof {
        assert(c.b@.subrange(r0, c.i as int)
            =~= c.b@.subrange(r0, r1)
                + c.b@.subrange(r1, r2)
                + c.b@.subrange(r2, r3)
                + c.b@.subrange(r3, r4)
                + c.b@.subrange(r4, r5)
                + c.b@.subrange(r5, c.i as int));
    }
    Ok(p)
}

pub fn parse_one_input(c: &mut Cur<'_>) -> (res: Result<WireInput, TxError>)
    requires
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - (u32::MAX as usize),
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(inp) => {
                &&& valid_input(inp)
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_input(inp)
            }
            Err(_) => true,
        },
{
    let ghost p0 = c.i as int;
    let amount = c.read_u64()?;
    if amount > A_MAX {
        return Err(TxError::AmountOverflow);
    }
    let ghost p1 = c.i as int;
    let owner = c.read_word()?;
    let ghost p2 = c.i as int;
    let salt = c.read_word()?;
    let ghost p3 = c.i as int;
    let idx = c.read_u32()?;
    if (idx as u64) >= CAPACITY {
        return Err(TxError::IndexOutOfRange);
    }
    let ghost p4 = c.i as int;
    let sig_len_u32 = c.read_u32()?;
    let sig_len = sig_len_u32 as usize;
    if sig_len > WIRE_SIG_LEN {
        return Err(TxError::TooLong);
    }
    let ghost p5 = c.i as int;
    let sig_slice = c.take(sig_len)?;
    let mut sig: Vec<u8> = Vec::new();
    push_slice(&mut sig, sig_slice);
    let inp = WireInput { amount, owner, salt, idx, sig };
    proof {
        assert(c.b@.subrange(p0, c.i as int)
            =~= c.b@.subrange(p0, p1)
                + c.b@.subrange(p1, p2)
                + c.b@.subrange(p2, p3)
                + c.b@.subrange(p3, p4)
                + c.b@.subrange(p4, p5)
                + c.b@.subrange(p5, c.i as int));
    }
    Ok(inp)
}

pub fn parse_one_output(c: &mut Cur<'_>) -> (res: Result<WireOutput, TxError>)
    requires
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - 48,
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(out) => {
                &&& valid_output(out)
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_output(out)
            }
            Err(_) => true,
        },
{
    let ghost q0 = c.i as int;
    let amount = c.read_u64()?;
    if amount > A_MAX {
        return Err(TxError::AmountOverflow);
    }
    let ghost q1 = c.i as int;
    let owner = c.read_word()?;
    let ghost q2 = c.i as int;
    let salt = c.read_word()?;
    let ghost q3 = c.i as int;
    let idx = c.read_u32()?;
    if (idx as u64) >= CAPACITY {
        return Err(TxError::IndexOutOfRange);
    }
    let out = WireOutput { amount, owner, salt, idx };
    proof {
        assert(c.b@.subrange(q0, c.i as int)
            =~= c.b@.subrange(q0, q1)
                + c.b@.subrange(q1, q2)
                + c.b@.subrange(q2, q3)
                + c.b@.subrange(q3, c.i as int));
    }
    Ok(out)
}

pub fn parse_tx_inputs(c: &mut Cur<'_>, n_in: usize) -> (res: Result<Vec<WireInput>, TxError>)
    requires
        n_in <= MAX_INPUTS,
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - (u32::MAX as usize),
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(inputs) => {
                &&& inputs.len() == n_in
                &&& forall|j: int| 0 <= j < inputs.len() ==> valid_input(inputs[j])
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_inputs(inputs@)
            }
            Err(_) => true,
        },
{
    let ghost start = c.i as int;
    let mut inputs: Vec<WireInput> = Vec::with_capacity(n_in);
    let mut k: usize = 0;
    while k < n_in
        invariant
            0 <= k <= n_in <= MAX_INPUTS,
            c.b@ == old(c).b@,
            0 <= start <= c.i <= c.b.len(),
            c.b.len() <= usize::MAX - (u32::MAX as usize),
            inputs.len() == k,
            forall|j: int| 0 <= j < k ==> valid_input(inputs[j]),
            c.b@.subrange(start, c.i as int) =~= spec_inputs(inputs@),
        decreases n_in - k,
    {
        let ghost pre_i = c.i as int;
        let inp = parse_one_input(c)?;
        let ghost prev_in = inputs@;
        inputs.push(inp);
        proof {
            assert(inputs@.drop_last() =~= prev_in);
            assert(c.b@.subrange(start, c.i as int)
                =~= c.b@.subrange(start, pre_i) + c.b@.subrange(pre_i, c.i as int));
        }
        k = k + 1;
    }
    Ok(inputs)
}

pub fn parse_tx_outputs(c: &mut Cur<'_>, n_out: usize) -> (res: Result<Vec<WireOutput>, TxError>)
    requires
        n_out <= MAX_OUTPUTS,
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - 48,
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(outputs) => {
                &&& outputs.len() == n_out
                &&& forall|j: int| 0 <= j < outputs.len() ==> valid_output(outputs[j])
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_outputs(outputs@)
            }
            Err(_) => true,
        },
{
    let ghost start = c.i as int;
    let mut outputs: Vec<WireOutput> = Vec::with_capacity(n_out);
    let mut m: usize = 0;
    while m < n_out
        invariant
            0 <= m <= n_out <= MAX_OUTPUTS,
            c.b@ == old(c).b@,
            0 <= start <= c.i <= c.b.len(),
            c.b.len() <= usize::MAX - 48,
            outputs.len() == m,
            forall|j: int| 0 <= j < m ==> valid_output(outputs[j]),
            c.b@.subrange(start, c.i as int) =~= spec_outputs(outputs@),
        decreases n_out - m,
    {
        let ghost pre_i = c.i as int;
        let out = parse_one_output(c)?;
        let ghost prev_out = outputs@;
        outputs.push(out);
        proof {
            assert(outputs@.drop_last() =~= prev_out);
            assert(c.b@.subrange(start, c.i as int)
                =~= c.b@.subrange(start, pre_i) + c.b@.subrange(pre_i, c.i as int));
        }
        m = m + 1;
    }
    Ok(outputs)
}

pub struct TxHeader {
    pub version: u8,
    pub n_in: usize,
    pub n_out: usize,
    pub fee_max: u64,
    pub expiry_height: u64,
}

pub open spec fn spec_hdr(h: TxHeader) -> Seq<u8> {
    seq![h.version, h.n_in as u8, h.n_out as u8]
        + u64_to_le_spec(h.fee_max)
        + u64_to_le_spec(h.expiry_height)
}

pub fn parse_tx_header(c: &mut Cur<'_>) -> (res: Result<TxHeader, TxError>)
    requires
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - 48,
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(h) => {
                &&& (h.version == TX_VERSION || h.version == TX_VERSION_V2 || h.version == TX_VERSION_V3)
                &&& h.n_in <= MAX_INPUTS
                &&& h.n_out <= MAX_OUTPUTS
                &&& h.fee_max <= A_MAX
                &&& h.expiry_height <= A_MAX
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_hdr(h)
            }
            Err(_) => true,
        },
{
    let ghost start = c.i as int;
    let version = c.read_u8()?;
    if version != TX_VERSION && version != TX_VERSION_V2 && version != TX_VERSION_V3 {
        return Err(TxError::BadVersion);
    }
    let ghost i1 = c.i as int;
    let n_in = c.read_u8()? as usize;
    let ghost i2 = c.i as int;
    let n_out = c.read_u8()? as usize;
    if n_in > MAX_INPUTS {
        return Err(TxError::TooManyInputs);
    }
    if n_out > MAX_OUTPUTS {
        return Err(TxError::TooManyOutputs);
    }
    let ghost i3 = c.i as int;
    let fee_max = c.read_u64()?;
    if fee_max > A_MAX {
        return Err(TxError::AmountOverflow);
    }
    let ghost i4 = c.i as int;
    let expiry_height = c.read_u64()?;
    if expiry_height > A_MAX {
        return Err(TxError::AmountOverflow);
    }
    let h = TxHeader { version, n_in, n_out, fee_max, expiry_height };
    proof {
        assert(c.b@.subrange(start, c.i as int)
            =~= c.b@.subrange(start, i1)
                + c.b@.subrange(i1, i2)
                + c.b@.subrange(i2, i3)
                + c.b@.subrange(i3, i4)
                + c.b@.subrange(i4, c.i as int));
        assert(c.b@.subrange(start, c.i as int) =~= spec_hdr(h));
    }
    Ok(h)
}

pub fn parse_tx(c: &mut Cur<'_>) -> (res: Result<WireTx, TxError>)
    requires
        old(c).i <= old(c).b.len(),
        old(c).b.len() <= usize::MAX - (u32::MAX as usize),
    ensures
        final(c).b@ == old(c).b@,
        final(c).i <= final(c).b.len(),
        match res {
            Ok(tx) => {
                &&& valid_wire_tx(tx)
                &&& old(c).i <= final(c).i
                &&& old(c).b@.subrange(old(c).i as int, final(c).i as int) =~= spec_tx(tx)
            }
            Err(_) => true,
        },
{
    let ghost start = c.i as int;
    let h = parse_tx_header(c)?;
    let ghost after_hdr_i = c.i as int;

    let lock = if h.version == TX_VERSION_V2 {
        if h.n_out != 1 {
            return Err(TxError::BridgeLockInvalidOutputs);
        }
        Some(parse_lock_fields(c)?)
    } else {
        None
    };

    let reg_params = if h.version == TX_VERSION_V3 {
        if h.n_out != 1 {
            return Err(TxError::RegisterInvalidOutputs);
        }
        Some(parse_reg_params(c)?)
    } else {
        None
    };

    let ghost after_extra_i = c.i as int;
    let inputs = parse_tx_inputs(c, h.n_in)?;
    let ghost after_in_i = c.i as int;
    let outputs = parse_tx_outputs(c, h.n_out)?;

    let tx = WireTx {
        version: h.version,
        fee_max: h.fee_max,
        expiry_height: h.expiry_height,
        inputs,
        outputs,
        lock,
        reg_params,
    };
    proof {
        assert(c.b@.subrange(start, after_hdr_i) =~= spec_tx_header(tx));
        assert(c.b@.subrange(after_hdr_i, after_extra_i) =~= spec_tx_extra(tx));
        assert(c.b@.subrange(start, after_extra_i)
            =~= c.b@.subrange(start, after_hdr_i) + c.b@.subrange(after_hdr_i, after_extra_i));
        assert(c.b@.subrange(start, after_in_i)
            =~= c.b@.subrange(start, after_extra_i) + c.b@.subrange(after_extra_i, after_in_i));
        assert(c.b@.subrange(start, c.i as int)
            =~= c.b@.subrange(start, after_in_i) + c.b@.subrange(after_in_i, c.i as int));
    }
    Ok(tx)
}

pub fn deserialize_tx(bytes: &[u8]) -> (res: Result<WireTx, TxError>)
    requires
        bytes.len() <= usize::MAX - (u32::MAX as usize),
    ensures
        match res {
            Ok(tx) => valid_wire_tx(tx) && bytes@ =~= spec_tx(tx),
            Err(_) => true,
        },
{
    let mut c = Cur { b: bytes, i: 0 };
    let tx = parse_tx(&mut c)?;
    if c.i != bytes.len() {
        return Err(TxError::Trailing);
    }
    assert(bytes@.subrange(0, bytes.len() as int) =~= bytes@);
    Ok(tx)
}

// =========================================================================
// 8. End-to-end canonical uniqueness (re-encoding = identity) & injectivity
// =========================================================================

/// Canonical wire uniqueness for `deserialize_tx`: every accepted byte buffer re-encodes
/// byte-for-byte identically via `try_serialize_tx` (zero wire malleability / trailing bytes).
pub fn tx_decode_reencode_identity(bytes: &[u8]) -> (res: Result<Vec<u8>, TxError>)
    requires
        bytes.len() <= usize::MAX - (u32::MAX as usize),
    ensures
        match res {
            Ok(reencoded) => reencoded@ =~= bytes@,
            Err(_) => true,
        },
{
    let tx = deserialize_tx(bytes)?;
    let out = try_serialize_tx(&tx)?;
    Ok(out)
}

/// Canonical wire uniqueness for `deserialize_releases`: every accepted release buffer re-encodes
/// byte-for-byte identically via `serialize_releases`.
pub fn releases_decode_reencode_identity(bytes: &[u8]) -> (res: Result<Vec<u8>, TxError>)
    requires
        bytes.len() <= usize::MAX - 48,
    ensures
        match res {
            Ok(reencoded) => reencoded@ =~= bytes@,
            Err(_) => true,
        },
{
    let rs = deserialize_releases(bytes)?;
    let out = serialize_releases(rs.as_slice());
    Ok(out)
}

/// Canonical wire uniqueness for `parse_matured`: every accepted matured section re-encodes
/// identically.
pub fn matured_decode_reencode_identity(bytes: &[u8]) -> (res: Result<Vec<u8>, TxError>)
    requires
        bytes.len() <= usize::MAX - 48,
    ensures
        match res {
            Ok(reencoded) => reencoded@ =~= bytes@,
            Err(_) => true,
        },
{
    let mut c = Cur { b: bytes, i: 0 };
    let v = parse_matured(&mut c)?;
    if c.i != bytes.len() {
        return Err(TxError::Trailing);
    }
    assert(bytes@.subrange(0, bytes.len() as int) =~= bytes@);
    Ok(serialize_matured(v.as_slice()))
}

/// Canonical wire uniqueness for `parse_release_witnesses`: every accepted witness section
/// re-encodes identically.
pub fn witnesses_decode_reencode_identity(bytes: &[u8]) -> (res: Result<Vec<u8>, TxError>)
    requires
        bytes.len() <= usize::MAX - MAX_RELEASE_PROOF_BYTES,
    ensures
        match res {
            Ok(reencoded) => reencoded@ =~= bytes@,
            Err(_) => true,
        },
{
    let mut c = Cur { b: bytes, i: 0 };
    let v = parse_release_witnesses(&mut c)?;
    if c.i != bytes.len() {
        return Err(TxError::Trailing);
    }
    assert(bytes@.subrange(0, bytes.len() as int) =~= bytes@);
    Ok(serialize_release_witnesses(v.as_slice()))
}

pub proof fn lemma_u32_le_prefix_injective(a: u32, b: u32, tail_a: Seq<u8>, tail_b: Seq<u8>)
    requires
        u32_to_le_spec(a) + tail_a =~= u32_to_le_spec(b) + tail_b,
    ensures
        a == b && tail_a =~= tail_b,
{
    let sa = u32_to_le_spec(a);
    let sb = u32_to_le_spec(b);
    let fa = sa + tail_a;
    let fb = sb + tail_b;
    assert(fa[0] == fb[0] && fa[1] == fb[1] && fa[2] == fb[2] && fa[3] == fb[3]);
    assert(sa[0] == sb[0] && sa[1] == sb[1] && sa[2] == sb[2] && sa[3] == sb[3]);
    lemma_u32_le_from_to(a);
    lemma_u32_le_from_to(b);
    assert(tail_a =~= fa.subrange(4, fa.len() as int));
    assert(tail_b =~= fb.subrange(4, fb.len() as int));
}

pub proof fn lemma_u64_le_prefix_injective(a: u64, b: u64, tail_a: Seq<u8>, tail_b: Seq<u8>)
    requires
        u64_to_le_spec(a) + tail_a =~= u64_to_le_spec(b) + tail_b,
    ensures
        a == b && tail_a =~= tail_b,
{
    let sa = u64_to_le_spec(a);
    let sb = u64_to_le_spec(b);
    let fa = sa + tail_a;
    let fb = sb + tail_b;
    assert(
        fa[0] == fb[0] && fa[1] == fb[1] && fa[2] == fb[2] && fa[3] == fb[3]
            && fa[4] == fb[4] && fa[5] == fb[5] && fa[6] == fb[6] && fa[7] == fb[7]
    );
    assert(
        sa[0] == sb[0] && sa[1] == sb[1] && sa[2] == sb[2] && sa[3] == sb[3]
            && sa[4] == sb[4] && sa[5] == sb[5] && sa[6] == sb[6] && sa[7] == sb[7]
    );
    lemma_u64_le_from_to(a);
    lemma_u64_le_from_to(b);
    assert(tail_a =~= fa.subrange(8, fa.len() as int));
    assert(tail_b =~= fb.subrange(8, fb.len() as int));
}

pub proof fn lemma_word12_prefix_injective(a: Word12, b: Word12, tail_a: Seq<u8>, tail_b: Seq<u8>)
    requires
        spec_word12(a) + tail_a =~= spec_word12(b) + tail_b,
    ensures
        a == b && tail_a =~= tail_b,
{
    lemma_word12_prefix_len(a, 12);
    lemma_word12_prefix_len(b, 12);
    let full_a = spec_word12(a) + tail_a;
    let full_b = spec_word12(b) + tail_b;
    assert forall|j: int| 0 <= j < 12 implies a[j] == b[j] by {
        lemma_word12_limb_bytes(a, 12, j);
        lemma_word12_limb_bytes(b, 12, j);
        let la = u32_to_le_spec(a[j]);
        let lb = u32_to_le_spec(b[j]);
        assert(la[0] == full_a[4 * j] && lb[0] == full_b[4 * j]);
        assert(la[1] == full_a[4 * j + 1] && lb[1] == full_b[4 * j + 1]);
        assert(la[2] == full_a[4 * j + 2] && lb[2] == full_b[4 * j + 2]);
        assert(la[3] == full_a[4 * j + 3] && lb[3] == full_b[4 * j + 3]);
        lemma_u32_le_from_to(a[j]);
        lemma_u32_le_from_to(b[j]);
    };
    assert(a =~= b);
    assert(tail_a =~= full_a.subrange(48, full_a.len() as int));
    assert(tail_b =~= full_b.subrange(48, full_b.len() as int));
}

pub proof fn lemma_matured_items_injective(a: Seq<u32>, b: Seq<u32>, tail_a: Seq<u8>, tail_b: Seq<u8>)
    requires
        a.len() == b.len(),
        spec_matured_items(a) + tail_a =~= spec_matured_items(b) + tail_b,
    ensures
        a =~= b && tail_a =~= tail_b,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(spec_matured_items(a) + tail_a
            =~= spec_matured_items(a.drop_last()) + (u32_to_le_spec(a.last()) + tail_a));
        assert(spec_matured_items(b) + tail_b
            =~= spec_matured_items(b.drop_last()) + (u32_to_le_spec(b.last()) + tail_b));
        lemma_matured_items_injective(
            a.drop_last(),
            b.drop_last(),
            u32_to_le_spec(a.last()) + tail_a,
            u32_to_le_spec(b.last()) + tail_b,
        );
        lemma_u32_le_prefix_injective(a.last(), b.last(), tail_a, tail_b);
        assert(a =~= a.drop_last().push(a.last()));
        assert(b =~= b.drop_last().push(b.last()));
    }
}

pub proof fn lemma_matured_injective(a: Seq<u32>, b: Seq<u32>)
    requires
        a.len() <= MAXCB && b.len() <= MAXCB,
        spec_matured(a) =~= spec_matured(b),
    ensures
        a =~= b,
{
    lemma_u32_le_prefix_injective(
        a.len() as u32,
        b.len() as u32,
        spec_matured_items(a),
        spec_matured_items(b),
    );
    lemma_matured_items_injective(a, b, Seq::empty(), Seq::empty());
}

pub proof fn lemma_release_prefix_injective(
    a: WireRelease,
    b: WireRelease,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        spec_release(a) + tail_a =~= spec_release(b) + tail_b,
    ensures
        a == b && tail_a =~= tail_b,
{
    let t1a = u64_to_le_spec(a.net) + spec_word12(a.dest) + spec_word12(a.nf) + u32_to_le_spec(a.idx) + tail_a;
    let t1b = u64_to_le_spec(b.net) + spec_word12(b.dest) + spec_word12(b.nf) + u32_to_le_spec(b.idx) + tail_b;
    assert(spec_word12(a.chain_id) + t1a =~= spec_release(a) + tail_a);
    assert(spec_word12(b.chain_id) + t1b =~= spec_release(b) + tail_b);
    lemma_word12_prefix_injective(a.chain_id, b.chain_id, t1a, t1b);

    let t2a = spec_word12(a.dest) + spec_word12(a.nf) + u32_to_le_spec(a.idx) + tail_a;
    let t2b = spec_word12(b.dest) + spec_word12(b.nf) + u32_to_le_spec(b.idx) + tail_b;
    assert(u64_to_le_spec(a.net) + t2a =~= t1a);
    assert(u64_to_le_spec(b.net) + t2b =~= t1b);
    lemma_u64_le_prefix_injective(a.net, b.net, t2a, t2b);

    let t3a = spec_word12(a.nf) + u32_to_le_spec(a.idx) + tail_a;
    let t3b = spec_word12(b.nf) + u32_to_le_spec(b.idx) + tail_b;
    assert(spec_word12(a.dest) + t3a =~= t2a);
    assert(spec_word12(b.dest) + t3b =~= t2b);
    lemma_word12_prefix_injective(a.dest, b.dest, t3a, t3b);

    let t4a = u32_to_le_spec(a.idx) + tail_a;
    let t4b = u32_to_le_spec(b.idx) + tail_b;
    assert(spec_word12(a.nf) + t4a =~= t3a);
    assert(spec_word12(b.nf) + t4b =~= t3b);
    lemma_word12_prefix_injective(a.nf, b.nf, t4a, t4b);

    lemma_u32_le_prefix_injective(a.idx, b.idx, tail_a, tail_b);
}

pub proof fn lemma_releases_items_injective(
    a: Seq<WireRelease>,
    b: Seq<WireRelease>,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        a.len() == b.len(),
        spec_releases_items(a) + tail_a =~= spec_releases_items(b) + tail_b,
    ensures
        a =~= b && tail_a =~= tail_b,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(spec_releases_items(a) + tail_a
            =~= spec_releases_items(a.drop_last()) + (spec_release(a.last()) + tail_a));
        assert(spec_releases_items(b) + tail_b
            =~= spec_releases_items(b.drop_last()) + (spec_release(b.last()) + tail_b));
        lemma_releases_items_injective(
            a.drop_last(),
            b.drop_last(),
            spec_release(a.last()) + tail_a,
            spec_release(b.last()) + tail_b,
        );
        lemma_release_prefix_injective(a.last(), b.last(), tail_a, tail_b);
        assert(a =~= a.drop_last().push(a.last()));
        assert(b =~= b.drop_last().push(b.last()));
    }
}

pub proof fn lemma_releases_injective(a: Seq<WireRelease>, b: Seq<WireRelease>)
    requires
        a.len() <= MAX_BRIDGE_PROOFS && b.len() <= MAX_BRIDGE_PROOFS,
        spec_releases(a) =~= spec_releases(b),
    ensures
        a =~= b,
{
    lemma_u32_le_prefix_injective(
        a.len() as u32,
        b.len() as u32,
        spec_releases_items(a),
        spec_releases_items(b),
    );
    lemma_releases_items_injective(a, b, Seq::empty(), Seq::empty());
}

pub proof fn lemma_input_prefix_injective(
    a: WireInput,
    b: WireInput,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        a.sig.len() <= u32::MAX as usize && b.sig.len() <= u32::MAX as usize,
        spec_input(a) + tail_a =~= spec_input(b) + tail_b,
    ensures
        a.amount == b.amount
            && a.owner == b.owner
            && a.salt == b.salt
            && a.idx == b.idx
            && a.sig@ =~= b.sig@
            && tail_a =~= tail_b,
{
    let t1a = spec_word12(a.owner) + spec_word12(a.salt) + u32_to_le_spec(a.idx) + u32_to_le_spec(a.sig.len() as u32) + a.sig@ + tail_a;
    let t1b = spec_word12(b.owner) + spec_word12(b.salt) + u32_to_le_spec(b.idx) + u32_to_le_spec(b.sig.len() as u32) + b.sig@ + tail_b;
    assert(u64_to_le_spec(a.amount) + t1a =~= spec_input(a) + tail_a);
    assert(u64_to_le_spec(b.amount) + t1b =~= spec_input(b) + tail_b);
    lemma_u64_le_prefix_injective(a.amount, b.amount, t1a, t1b);

    let t2a = spec_word12(a.salt) + u32_to_le_spec(a.idx) + u32_to_le_spec(a.sig.len() as u32) + a.sig@ + tail_a;
    let t2b = spec_word12(b.salt) + u32_to_le_spec(b.idx) + u32_to_le_spec(b.sig.len() as u32) + b.sig@ + tail_b;
    assert(spec_word12(a.owner) + t2a =~= t1a);
    assert(spec_word12(b.owner) + t2b =~= t1b);
    lemma_word12_prefix_injective(a.owner, b.owner, t2a, t2b);

    let t3a = u32_to_le_spec(a.idx) + u32_to_le_spec(a.sig.len() as u32) + a.sig@ + tail_a;
    let t3b = u32_to_le_spec(b.idx) + u32_to_le_spec(b.sig.len() as u32) + b.sig@ + tail_b;
    assert(spec_word12(a.salt) + t3a =~= t2a);
    assert(spec_word12(b.salt) + t3b =~= t2b);
    lemma_word12_prefix_injective(a.salt, b.salt, t3a, t3b);

    let t4a = u32_to_le_spec(a.sig.len() as u32) + a.sig@ + tail_a;
    let t4b = u32_to_le_spec(b.sig.len() as u32) + b.sig@ + tail_b;
    assert(u32_to_le_spec(a.idx) + t4a =~= t3a);
    assert(u32_to_le_spec(b.idx) + t4b =~= t3b);
    lemma_u32_le_prefix_injective(a.idx, b.idx, t4a, t4b);

    let t5a = a.sig@ + tail_a;
    let t5b = b.sig@ + tail_b;
    assert(u32_to_le_spec(a.sig.len() as u32) + t5a =~= t4a);
    assert(u32_to_le_spec(b.sig.len() as u32) + t5b =~= t4b);
    lemma_u32_le_prefix_injective(a.sig.len() as u32, b.sig.len() as u32, t5a, t5b);

    let n = a.sig.len() as int;
    assert(a.sig@ =~= t5a.subrange(0, n));
    assert(b.sig@ =~= t5b.subrange(0, n));
    assert(tail_a =~= t5a.subrange(n, t5a.len() as int));
    assert(tail_b =~= t5b.subrange(n, t5b.len() as int));
}

pub proof fn lemma_output_prefix_injective(
    a: WireOutput,
    b: WireOutput,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        spec_output(a) + tail_a =~= spec_output(b) + tail_b,
    ensures
        a == b && tail_a =~= tail_b,
{
    let t1a = spec_word12(a.owner) + spec_word12(a.salt) + u32_to_le_spec(a.idx) + tail_a;
    let t1b = spec_word12(b.owner) + spec_word12(b.salt) + u32_to_le_spec(b.idx) + tail_b;
    assert(u64_to_le_spec(a.amount) + t1a =~= spec_output(a) + tail_a);
    assert(u64_to_le_spec(b.amount) + t1b =~= spec_output(b) + tail_b);
    lemma_u64_le_prefix_injective(a.amount, b.amount, t1a, t1b);

    let t2a = spec_word12(a.salt) + u32_to_le_spec(a.idx) + tail_a;
    let t2b = spec_word12(b.salt) + u32_to_le_spec(b.idx) + tail_b;
    assert(spec_word12(a.owner) + t2a =~= t1a);
    assert(spec_word12(b.owner) + t2b =~= t1b);
    lemma_word12_prefix_injective(a.owner, b.owner, t2a, t2b);

    let t3a = u32_to_le_spec(a.idx) + tail_a;
    let t3b = u32_to_le_spec(b.idx) + tail_b;
    assert(spec_word12(a.salt) + t3a =~= t2a);
    assert(spec_word12(b.salt) + t3b =~= t2b);
    lemma_word12_prefix_injective(a.salt, b.salt, t3a, t3b);

    lemma_u32_le_prefix_injective(a.idx, b.idx, tail_a, tail_b);
}

pub proof fn lemma_inputs_prefix_injective(
    a: Seq<WireInput>,
    b: Seq<WireInput>,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> a[k].sig.len() <= u32::MAX as usize,
        forall|k: int| 0 <= k < b.len() ==> b[k].sig.len() <= u32::MAX as usize,
        spec_inputs(a) + tail_a =~= spec_inputs(b) + tail_b,
    ensures
        tail_a =~= tail_b,
        forall|k: int| 0 <= k < a.len() ==> {
            &&& a[k].amount == b[k].amount
            &&& a[k].owner == b[k].owner
            &&& a[k].salt == b[k].salt
            &&& a[k].idx == b[k].idx
            &&& a[k].sig@ =~= b[k].sig@
        },
    decreases a.len(),
{
    if a.len() > 0 {
        let la = a.last();
        let lb = b.last();
        assert(spec_inputs(a) + tail_a =~= spec_inputs(a.drop_last()) + (spec_input(la) + tail_a));
        assert(spec_inputs(b) + tail_b =~= spec_inputs(b.drop_last()) + (spec_input(lb) + tail_b));
        lemma_inputs_prefix_injective(
            a.drop_last(),
            b.drop_last(),
            spec_input(la) + tail_a,
            spec_input(lb) + tail_b,
        );
        lemma_input_prefix_injective(la, lb, tail_a, tail_b);
        assert forall|k: int| 0 <= k < a.len() implies {
            &&& a[k].amount == b[k].amount
            &&& a[k].owner == b[k].owner
            &&& a[k].salt == b[k].salt
            &&& a[k].idx == b[k].idx
            &&& a[k].sig@ =~= b[k].sig@
        } by {
            if k < a.len() - 1 {
                assert(a[k] == a.drop_last()[k]);
                assert(b[k] == b.drop_last()[k]);
            }
        };
    }
}

pub proof fn lemma_outputs_prefix_injective(
    a: Seq<WireOutput>,
    b: Seq<WireOutput>,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        a.len() == b.len(),
        spec_outputs(a) + tail_a =~= spec_outputs(b) + tail_b,
    ensures
        a =~= b && tail_a =~= tail_b,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(spec_outputs(a) + tail_a =~= spec_outputs(a.drop_last()) + (spec_output(a.last()) + tail_a));
        assert(spec_outputs(b) + tail_b =~= spec_outputs(b.drop_last()) + (spec_output(b.last()) + tail_b));
        lemma_outputs_prefix_injective(
            a.drop_last(),
            b.drop_last(),
            spec_output(a.last()) + tail_a,
            spec_output(b.last()) + tail_b,
        );
        lemma_output_prefix_injective(a.last(), b.last(), tail_a, tail_b);
        assert(a =~= a.drop_last().push(a.last()));
        assert(b =~= b.drop_last().push(b.last()));
    }
}

pub proof fn lemma_lock_prefix_injective(
    a: LockFields,
    b: LockFields,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        spec_lock(a) + tail_a =~= spec_lock(b) + tail_b,
    ensures
        a == b && tail_a =~= tail_b,
{
    let t1a = u64_to_le_spec(a.a_lock) + u32_to_le_spec(a.mint_selector) + spec_word12(a.dest) + spec_word12(a.nonce) + tail_a;
    let t1b = u64_to_le_spec(b.a_lock) + u32_to_le_spec(b.mint_selector) + spec_word12(b.dest) + spec_word12(b.nonce) + tail_b;
    assert(spec_word12(a.chain_id) + t1a =~= spec_lock(a) + tail_a);
    assert(spec_word12(b.chain_id) + t1b =~= spec_lock(b) + tail_b);
    lemma_word12_prefix_injective(a.chain_id, b.chain_id, t1a, t1b);

    let t2a = u32_to_le_spec(a.mint_selector) + spec_word12(a.dest) + spec_word12(a.nonce) + tail_a;
    let t2b = u32_to_le_spec(b.mint_selector) + spec_word12(b.dest) + spec_word12(b.nonce) + tail_b;
    assert(u64_to_le_spec(a.a_lock) + t2a =~= t1a);
    assert(u64_to_le_spec(b.a_lock) + t2b =~= t1b);
    lemma_u64_le_prefix_injective(a.a_lock, b.a_lock, t2a, t2b);

    let t3a = spec_word12(a.dest) + spec_word12(a.nonce) + tail_a;
    let t3b = spec_word12(b.dest) + spec_word12(b.nonce) + tail_b;
    assert(u32_to_le_spec(a.mint_selector) + t3a =~= t2a);
    assert(u32_to_le_spec(b.mint_selector) + t3b =~= t2b);
    lemma_u32_le_prefix_injective(a.mint_selector, b.mint_selector, t3a, t3b);

    let t4a = spec_word12(a.nonce) + tail_a;
    let t4b = spec_word12(b.nonce) + tail_b;
    assert(spec_word12(a.dest) + t4a =~= t3a);
    assert(spec_word12(b.dest) + t4b =~= t3b);
    lemma_word12_prefix_injective(a.dest, b.dest, t4a, t4b);

    lemma_word12_prefix_injective(a.nonce, b.nonce, tail_a, tail_b);
}

pub proof fn lemma_reg_params_prefix_injective(
    a: RegParams,
    b: RegParams,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        spec_reg_params(a) + tail_a =~= spec_reg_params(b) + tail_b,
    ensures
        a == b && tail_a =~= tail_b,
{
    let t1a = spec_word12(a.anchor_genesis) + spec_word12(a.recovery_rule) + spec_word12(a.release_vk_commit) + u32_to_le_spec(a.envelope_version) + u32_to_le_spec(a.staleness_window) + tail_a;
    let t1b = spec_word12(b.anchor_genesis) + spec_word12(b.recovery_rule) + spec_word12(b.release_vk_commit) + u32_to_le_spec(b.envelope_version) + u32_to_le_spec(b.staleness_window) + tail_b;
    assert(spec_word12(a.burn_contract) + t1a =~= spec_reg_params(a) + tail_a);
    assert(spec_word12(b.burn_contract) + t1b =~= spec_reg_params(b) + tail_b);
    lemma_word12_prefix_injective(a.burn_contract, b.burn_contract, t1a, t1b);

    let t2a = spec_word12(a.recovery_rule) + spec_word12(a.release_vk_commit) + u32_to_le_spec(a.envelope_version) + u32_to_le_spec(a.staleness_window) + tail_a;
    let t2b = spec_word12(b.recovery_rule) + spec_word12(b.release_vk_commit) + u32_to_le_spec(b.envelope_version) + u32_to_le_spec(b.staleness_window) + tail_b;
    assert(spec_word12(a.anchor_genesis) + t2a =~= t1a);
    assert(spec_word12(b.anchor_genesis) + t2b =~= t1b);
    lemma_word12_prefix_injective(a.anchor_genesis, b.anchor_genesis, t2a, t2b);

    let t3a = spec_word12(a.release_vk_commit) + u32_to_le_spec(a.envelope_version) + u32_to_le_spec(a.staleness_window) + tail_a;
    let t3b = spec_word12(b.release_vk_commit) + u32_to_le_spec(b.envelope_version) + u32_to_le_spec(b.staleness_window) + tail_b;
    assert(spec_word12(a.recovery_rule) + t3a =~= t2a);
    assert(spec_word12(b.recovery_rule) + t3b =~= t2b);
    lemma_word12_prefix_injective(a.recovery_rule, b.recovery_rule, t3a, t3b);

    let t4a = u32_to_le_spec(a.envelope_version) + u32_to_le_spec(a.staleness_window) + tail_a;
    let t4b = u32_to_le_spec(b.envelope_version) + u32_to_le_spec(b.staleness_window) + tail_b;
    assert(spec_word12(a.release_vk_commit) + t4a =~= t3a);
    assert(spec_word12(b.release_vk_commit) + t4b =~= t3b);
    lemma_word12_prefix_injective(a.release_vk_commit, b.release_vk_commit, t4a, t4b);

    let t5a = u32_to_le_spec(a.staleness_window) + tail_a;
    let t5b = u32_to_le_spec(b.staleness_window) + tail_b;
    assert(u32_to_le_spec(a.envelope_version) + t5a =~= t4a);
    assert(u32_to_le_spec(b.envelope_version) + t5b =~= t4b);
    lemma_u32_le_prefix_injective(a.envelope_version, b.envelope_version, t5a, t5b);

    lemma_u32_le_prefix_injective(a.staleness_window, b.staleness_window, tail_a, tail_b);
}

pub proof fn lemma_tx_header_prefix_injective(
    a: WireTx,
    b: WireTx,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        valid_wire_tx(a),
        valid_wire_tx(b),
        spec_tx_header(a) + tail_a =~= spec_tx_header(b) + tail_b,
    ensures
        a.version == b.version,
        a.inputs.len() == b.inputs.len(),
        a.outputs.len() == b.outputs.len(),
        a.fee_max == b.fee_max,
        a.expiry_height == b.expiry_height,
        tail_a =~= tail_b,
{
    let fa = spec_tx_header(a) + tail_a;
    let fb = spec_tx_header(b) + tail_b;
    assert(fa[0] == a.version && fb[0] == b.version);
    assert(fa[1] == a.inputs.len() as u8 && fb[1] == b.inputs.len() as u8);
    assert(fa[2] == a.outputs.len() as u8 && fb[2] == b.outputs.len() as u8);
    let r3a = u64_to_le_spec(a.fee_max) + u64_to_le_spec(a.expiry_height) + tail_a;
    let r3b = u64_to_le_spec(b.fee_max) + u64_to_le_spec(b.expiry_height) + tail_b;
    assert(r3a =~= fa.subrange(3, fa.len() as int));
    assert(r3b =~= fb.subrange(3, fb.len() as int));
    let r11a = u64_to_le_spec(a.expiry_height) + tail_a;
    let r11b = u64_to_le_spec(b.expiry_height) + tail_b;
    assert(u64_to_le_spec(a.fee_max) + r11a =~= r3a);
    assert(u64_to_le_spec(b.fee_max) + r11b =~= r3b);
    lemma_u64_le_prefix_injective(a.fee_max, b.fee_max, r11a, r11b);
    lemma_u64_le_prefix_injective(a.expiry_height, b.expiry_height, tail_a, tail_b);
}

pub proof fn lemma_tx_extra_prefix_injective(
    a: WireTx,
    b: WireTx,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        valid_wire_tx(a),
        valid_wire_tx(b),
        a.version == b.version,
        spec_tx_extra(a) + tail_a =~= spec_tx_extra(b) + tail_b,
    ensures
        a.lock == b.lock,
        a.reg_params == b.reg_params,
        tail_a =~= tail_b,
{
    if a.version == TX_VERSION_V2 {
        match (a.lock, b.lock) {
            (Some(la), Some(lb)) => {
                lemma_lock_prefix_injective(la, lb, tail_a, tail_b);
            }
            _ => {}
        }
    } else if a.version == TX_VERSION_V3 {
        match (a.reg_params, b.reg_params) {
            (Some(pa), Some(pb)) => {
                lemma_reg_params_prefix_injective(pa, pb, tail_a, tail_b);
            }
            _ => {}
        }
    }
}

pub proof fn lemma_seq_assoc4(s1: Seq<u8>, s2: Seq<u8>, s3: Seq<u8>, s4: Seq<u8>)
    ensures
        ((s1 + s2) + s3) + s4 =~= s1 + (s2 + (s3 + s4)),
{
}

/// Wire injectivity of `WireTx`: two valid transactions that serialize to identical bytes
/// agree on every single field (eliminates txid / payload-leaf aliasing).
pub proof fn lemma_tx_wire_injective(a: WireTx, b: WireTx)
    requires
        valid_wire_tx(a),
        valid_wire_tx(b),
        spec_tx(a) =~= spec_tx(b),
    ensures
        a.version == b.version,
        a.fee_max == b.fee_max,
        a.expiry_height == b.expiry_height,
        a.lock == b.lock,
        a.reg_params == b.reg_params,
        a.inputs.len() == b.inputs.len(),
        forall|k: int| 0 <= k < a.inputs.len() ==> {
            &&& a.inputs[k].amount == b.inputs[k].amount
            &&& a.inputs[k].owner == b.inputs[k].owner
            &&& a.inputs[k].salt == b.inputs[k].salt
            &&& a.inputs[k].idx == b.inputs[k].idx
            &&& a.inputs[k].sig@ =~= b.inputs[k].sig@
        },
        a.outputs@ =~= b.outputs@,
{
    let ha = spec_tx_header(a);
    let hb = spec_tx_header(b);
    let ea = spec_tx_extra(a);
    let eb = spec_tx_extra(b);
    let ia = spec_inputs(a.inputs@);
    let ib = spec_inputs(b.inputs@);
    let oa = spec_outputs(a.outputs@);
    let ob = spec_outputs(b.outputs@);
    lemma_seq_assoc4(ha, ea, ia, oa);
    lemma_seq_assoc4(hb, eb, ib, ob);
    lemma_tx_header_prefix_injective(a, b, ea + (ia + oa), eb + (ib + ob));
    lemma_tx_extra_prefix_injective(a, b, ia + oa, ib + ob);
    lemma_inputs_prefix_injective(a.inputs@, b.inputs@, oa, ob);
    lemma_outputs_prefix_injective(a.outputs@, b.outputs@, Seq::empty(), Seq::empty());
}

pub proof fn lemma_param_words_prefix_injective(
    a: [Word12; 5],
    b: [Word12; 5],
    k: nat,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        k <= 5,
        spec_param_words_prefix(a, k) + tail_a =~= spec_param_words_prefix(b, k) + tail_b,
    ensures
        (forall|j: int| 0 <= j < k ==> a[j] == b[j]),
        tail_a =~= tail_b,
    decreases k,
{
    if k > 0 {
        let km1 = (k - 1) as nat;
        assert(spec_param_words_prefix(a, k) + tail_a
            =~= spec_param_words_prefix(a, km1) + (spec_word12(a[km1 as int]) + tail_a));
        assert(spec_param_words_prefix(b, k) + tail_b
            =~= spec_param_words_prefix(b, km1) + (spec_word12(b[km1 as int]) + tail_b));
        lemma_param_words_prefix_injective(
            a,
            b,
            km1,
            spec_word12(a[km1 as int]) + tail_a,
            spec_word12(b[km1 as int]) + tail_b,
        );
        lemma_word12_prefix_injective(a[km1 as int], b[km1 as int], tail_a, tail_b);
    }
}

pub proof fn lemma_witness_prefix_injective(
    a: WireReleaseWitness,
    b: WireReleaseWitness,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        valid_witness(a),
        valid_witness(b),
        spec_witness(a) + tail_a =~= spec_witness(b) + tail_b,
    ensures
        a.proof_bytes@ =~= b.proof_bytes@,
        a.vk_bytes@ =~= b.vk_bytes@,
        a.param_words == b.param_words,
        tail_a =~= tail_b,
{
    let t1a = a.proof_bytes@ + u32_to_le_spec(a.vk_bytes.len() as u32) + a.vk_bytes@ + spec_param_words(a.param_words) + tail_a;
    let t1b = b.proof_bytes@ + u32_to_le_spec(b.vk_bytes.len() as u32) + b.vk_bytes@ + spec_param_words(b.param_words) + tail_b;
    assert(u32_to_le_spec(a.proof_bytes.len() as u32) + t1a =~= spec_witness(a) + tail_a);
    assert(u32_to_le_spec(b.proof_bytes.len() as u32) + t1b =~= spec_witness(b) + tail_b);
    lemma_u32_le_prefix_injective(a.proof_bytes.len() as u32, b.proof_bytes.len() as u32, t1a, t1b);

    let plen = a.proof_bytes.len() as int;
    assert(a.proof_bytes@ =~= t1a.subrange(0, plen));
    assert(b.proof_bytes@ =~= t1b.subrange(0, plen));
    let t2a = u32_to_le_spec(a.vk_bytes.len() as u32) + a.vk_bytes@ + spec_param_words(a.param_words) + tail_a;
    let t2b = u32_to_le_spec(b.vk_bytes.len() as u32) + b.vk_bytes@ + spec_param_words(b.param_words) + tail_b;
    assert(t2a =~= t1a.subrange(plen, t1a.len() as int));
    assert(t2b =~= t1b.subrange(plen, t1b.len() as int));

    let t3a = a.vk_bytes@ + spec_param_words(a.param_words) + tail_a;
    let t3b = b.vk_bytes@ + spec_param_words(b.param_words) + tail_b;
    assert(u32_to_le_spec(a.vk_bytes.len() as u32) + t3a =~= t2a);
    assert(u32_to_le_spec(b.vk_bytes.len() as u32) + t3b =~= t2b);
    lemma_u32_le_prefix_injective(a.vk_bytes.len() as u32, b.vk_bytes.len() as u32, t3a, t3b);

    let vlen = a.vk_bytes.len() as int;
    assert(a.vk_bytes@ =~= t3a.subrange(0, vlen));
    assert(b.vk_bytes@ =~= t3b.subrange(0, vlen));
    let t4a = spec_param_words(a.param_words) + tail_a;
    let t4b = spec_param_words(b.param_words) + tail_b;
    assert(t4a =~= t3a.subrange(vlen, t3a.len() as int));
    assert(t4b =~= t3b.subrange(vlen, t3b.len() as int));

    lemma_param_words_prefix_injective(a.param_words, b.param_words, 5, tail_a, tail_b);
    assert(a.param_words =~= b.param_words);
}

pub proof fn lemma_witnesses_items_injective(
    a: Seq<WireReleaseWitness>,
    b: Seq<WireReleaseWitness>,
    tail_a: Seq<u8>,
    tail_b: Seq<u8>,
)
    requires
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> valid_witness(a[k]),
        forall|k: int| 0 <= k < b.len() ==> valid_witness(b[k]),
        spec_witnesses_items(a) + tail_a =~= spec_witnesses_items(b) + tail_b,
    ensures
        tail_a =~= tail_b,
        forall|k: int| 0 <= k < a.len() ==> {
            &&& a[k].proof_bytes@ =~= b[k].proof_bytes@
            &&& a[k].vk_bytes@ =~= b[k].vk_bytes@
            &&& a[k].param_words == b[k].param_words
        },
    decreases a.len(),
{
    if a.len() > 0 {
        let la = a.last();
        let lb = b.last();
        assert(spec_witnesses_items(a) + tail_a =~= spec_witnesses_items(a.drop_last()) + (spec_witness(la) + tail_a));
        assert(spec_witnesses_items(b) + tail_b =~= spec_witnesses_items(b.drop_last()) + (spec_witness(lb) + tail_b));
        lemma_witnesses_items_injective(
            a.drop_last(),
            b.drop_last(),
            spec_witness(la) + tail_a,
            spec_witness(lb) + tail_b,
        );
        lemma_witness_prefix_injective(la, lb, tail_a, tail_b);
        assert forall|k: int| 0 <= k < a.len() implies {
            &&& a[k].proof_bytes@ =~= b[k].proof_bytes@
            &&& a[k].vk_bytes@ =~= b[k].vk_bytes@
            &&& a[k].param_words == b[k].param_words
        } by {
            if k < a.len() - 1 {
                assert(a[k] == a.drop_last()[k]);
                assert(b[k] == b.drop_last()[k]);
            }
        };
    }
}

pub proof fn lemma_witnesses_injective(a: Seq<WireReleaseWitness>, b: Seq<WireReleaseWitness>)
    requires
        valid_witnesses(a),
        valid_witnesses(b),
        spec_witnesses(a) =~= spec_witnesses(b),
    ensures
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> {
            &&& a[k].proof_bytes@ =~= b[k].proof_bytes@
            &&& a[k].vk_bytes@ =~= b[k].vk_bytes@
            &&& a[k].param_words == b[k].param_words
        },
{
    lemma_u32_le_prefix_injective(
        a.len() as u32,
        b.len() as u32,
        spec_witnesses_items(a),
        spec_witnesses_items(b),
    );
    lemma_witnesses_items_injective(a, b, Seq::empty(), Seq::empty());
}

} // verus!

fn main() {}
