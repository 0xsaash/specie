//! Witness bundle: the byte-exact node-to-fold interface for one block's R_{H-1} witnesses.
//! Carries the touched-leaf authentication paths (S stream), the coinbase-ring slot, the maturing
//! coinbase preimages and an optional bridge witness (stream 2). The new roots are the header's
//! claim and are verified in-circuit, never carried here.
//! The normative layout is prover/fold/docs/fold-prover-interface.md section 5.3; the KAT
//! conformance/witness_bundle_v1.json freezes the bytes and both codecs must round-trip it.
//! The envelope is MAGIC | VERSION | state_depth | ring_depth. Decode checks a hard size cap
//! first and validates every length against a derived bound before allocating.

use p3_field::PrimeField32;
use specie_prover::poseidon2_w24::{Word12, F, N2, ZERO12};
use specie_prover::tx_wire::P;

/// Bytes of one serialized Word12: 12 little-endian 4-byte limbs.
pub const W12_BYTES: usize = N2 * 4;

/// Wire magic: the four ASCII bytes SWBN, in order.
pub const BUNDLE_MAGIC: [u8; 4] = *b"SWBN";
/// Encoding version; any envelope or body layout change bumps it.
pub const BUNDLE_VERSION: u8 = 1;
/// Envelope length: magic, version, state depth and ring depth.
pub const BUNDLE_HEADER_LEN: usize = 7;

/// Depth of the state-tree authentication paths, fixed on every network.
pub const STATE_DEPTH: usize = 30;
/// Bytes of one full state-tree sibling path.
pub const PATH_BYTES: usize = STATE_DEPTH * W12_BYTES;
/// Upper bound on touched state leaves, from the class segment budget.
pub const MAX_SEGS: usize = 8 * (specie_prover::state_machine::TOP_SIG_CLASS as usize) - 1;
/// Upper bound on maturation preimages carried for one ring slot.
pub const MAX_MATURED: usize = 256;
/// Maximum coinbase-ring depth; sizes the ring term of the size cap.
pub const RING_DEPTH_MAX: usize = 7;

const LEAF_PREIMAGE_BYTES: usize = 8 + 2 * W12_BYTES;
const PATHS_PER_SEG_S: usize = 2;
const MARGIN: usize = 1 << 16;

pub const REG_ENTRY_BYTES: usize = 3 * W12_BYTES + 4 + 8 + 8;
/// Encoded size of a RegPath.
pub const REG_PATH_BYTES: usize = 8 + REG_ENTRY_BYTES + STATE_DEPTH * W12_BYTES;
/// Encoded size of a NullPath (nullifier low leaf plus its path).
pub const NULL_PATH_BYTES: usize = 8 + 2 * W12_BYTES + 8 + STATE_DEPTH * W12_BYTES;
/// Encoded size of a SlotOpening.
pub const SLOT_OPENING_BYTES: usize = W12_BYTES + STATE_DEPTH * W12_BYTES;
const SPLICE_TAIL_BYTES: usize = 8 + STATE_DEPTH * W12_BYTES + SLOT_OPENING_BYTES;
pub const STREAM2_OP_MAX_BYTES: usize = 1 + REG_PATH_BYTES + (NULL_PATH_BYTES + SPLICE_TAIL_BYTES);
/// Max stream-2 bytes: 2 plus MAX_BRIDGE_PROOFS times one op's path bytes.
pub const STREAM2_MAX_BYTES: usize =
    2 + (specie_prover::registry_w24::MAX_BRIDGE_PROOFS as usize) * STREAM2_OP_MAX_BYTES;

/// Derived upper bound on an encoded bundle, checked before anything is parsed.
pub const MAX_BUNDLE_SIZE: usize = BUNDLE_HEADER_LEN
    + PATHS_PER_SEG_S * MAX_SEGS * (PATH_BYTES + LEAF_PREIMAGE_BYTES)
    + (RING_DEPTH_MAX * W12_BYTES + W12_BYTES + MAX_MATURED * LEAF_PREIMAGE_BYTES)
    + STREAM2_MAX_BYTES
    + MARGIN;

/// Distinct reasons a bundle fails to decode, mappable to a signed return code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BundleDecodeError {
    TooLarge,
    BadMagic,
    BadVersion,
    StateDepthMismatch,
    RingDepthMismatch,
    CountExceedsBound,
    BadFlag,
    BadBridgeTag,
    BridgeWitnessMismatch,
    TrailingBytes,
    Truncated,
    NonCanonical,
}

/// One state-tree entry against R_{H-1}: index, leaf and state_depth siblings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthPath {
    pub index: u64,
    pub leaf: Word12,
    pub siblings: Vec<Word12>,
}

/// The touched coinbase-ring slot: its current leaf and sibling path up the ring.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RingSlot {
    pub index: u32,
    pub leaf_old: Word12,
    pub siblings: Vec<Word12>,
}

/// Preimage of a maturing coinbase, welded to the ring leaf in-circuit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoinbasePreimage {
    pub amount: u64,
    pub owner: Word12,
    pub salt: Word12,
}


/// Raw fields of a bridge registry leaf.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegEntry {
    pub chain_id: Word12,
    pub anchor_state: Word12,
    pub mono: u32,
    pub balance: u64,
    pub next_index: u64,
    pub next_value: Word12,
}

/// A registry entry with its authentication path against the incoming registry root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegPath {
    pub index: u64,
    pub entry: RegEntry,
    pub siblings: Vec<Word12>,
}

/// A registry insert: the repointed low leaf plus the appended slot in the post-splice tree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegSplice {
    pub low: RegPath,
    pub new_index: u64,
    pub new_siblings: Vec<Word12>,
    pub prev: SlotOpening,
}

/// Merkle opening of one slot: its leaf commitment and state_depth siblings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotOpening {
    pub leaf: Word12,
    pub siblings: Vec<Word12>,
}

pub fn null_slot_opening(
    c: &specie_prover::poseidon2_w24::Consts24,
    q: &specie_prover::nullifier_w24::Nullifier,
    idx: u64,
) -> SlotOpening {
    use specie_prover::nullifier_w24::leaf_hash;
    let leaf = q.leaves.get(&idx).map(|l| leaf_hash(c, l)).unwrap_or(ZERO12);
    SlotOpening { leaf, siblings: q.path(c, idx) }
}

pub fn reg_slot_opening(
    c: &specie_prover::poseidon2_w24::Consts24,
    reg: &specie_prover::registry_w24::Registry,
    idx: u64,
) -> SlotOpening {
    use specie_prover::registry_w24::leaf_hash;
    let leaf = reg.leaves.get(&idx).map(|e| leaf_hash(c, e)).unwrap_or(ZERO12);
    SlotOpening { leaf, siblings: reg.path(c, idx) }
}

/// A nullifier low leaf with its path: the non-membership witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NullPath {
    pub low_index: u64,
    pub low_key: Word12,
    pub low_next_value: Word12,
    pub low_next_index: u64,
    pub siblings: Vec<Word12>,
}

/// A nullifier insert: the low-leaf witness plus the appended slot in the post-splice tree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NullSplice {
    pub low: NullPath,
    pub new_index: u64,
    pub new_siblings: Vec<Word12>,
    pub prev: SlotOpening,
}

/// One bridge operation and its stream-2 witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BridgeWitness {
    Lock(RegPath),
    Register(RegSplice),
    Release { reg: RegPath, null: NullSplice },
}

/// The complete witness bundle for one block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WitnessBundle {
    pub state_depth: u8,
    pub ring_depth: u8,
    pub s_paths: Vec<AuthPath>,
    pub ring_slot: RingSlot,
    pub matured: Vec<CoinbasePreimage>,
    pub bridge: Vec<BridgeWitness>,
}

pub(crate) fn put_word(out: &mut Vec<u8>, w: &Word12) {
    for limb in w.iter() {
        out.extend_from_slice(&limb.as_canonical_u32().to_le_bytes());
    }
}

pub(crate) fn put_auth_path(out: &mut Vec<u8>, p: &AuthPath) {
    out.extend_from_slice(&p.index.to_le_bytes());
    put_word(out, &p.leaf);
    for s in &p.siblings {
        put_word(out, s);
    }
}

pub(crate) fn put_ring_slot(out: &mut Vec<u8>, r: &RingSlot) {
    out.extend_from_slice(&r.index.to_le_bytes());
    put_word(out, &r.leaf_old);
    for s in &r.siblings {
        put_word(out, s);
    }
}

pub(crate) fn put_coinbase_preimage(out: &mut Vec<u8>, p: &CoinbasePreimage) {
    out.extend_from_slice(&p.amount.to_le_bytes());
    put_word(out, &p.owner);
    put_word(out, &p.salt);
}


fn put_reg_entry(out: &mut Vec<u8>, e: &RegEntry) {
    put_word(out, &e.chain_id);
    put_word(out, &e.anchor_state);
    out.extend_from_slice(&e.mono.to_le_bytes());
    out.extend_from_slice(&e.balance.to_le_bytes());
    out.extend_from_slice(&e.next_index.to_le_bytes());
    put_word(out, &e.next_value);
}

fn put_reg_path(out: &mut Vec<u8>, p: &RegPath) {
    out.extend_from_slice(&p.index.to_le_bytes());
    put_reg_entry(out, &p.entry);
    for s in &p.siblings {
        put_word(out, s);
    }
}

fn put_slot_opening(out: &mut Vec<u8>, o: &SlotOpening) {
    put_word(out, &o.leaf);
    for w in &o.siblings {
        put_word(out, w);
    }
}

fn put_reg_splice(out: &mut Vec<u8>, s: &RegSplice) {
    put_reg_path(out, &s.low);
    out.extend_from_slice(&s.new_index.to_le_bytes());
    for w in &s.new_siblings {
        put_word(out, w);
    }
    put_slot_opening(out, &s.prev);
}

fn put_null_path(out: &mut Vec<u8>, p: &NullPath) {
    out.extend_from_slice(&p.low_index.to_le_bytes());
    put_word(out, &p.low_key);
    put_word(out, &p.low_next_value);
    out.extend_from_slice(&p.low_next_index.to_le_bytes());
    for s in &p.siblings {
        put_word(out, s);
    }
}

fn put_null_splice(out: &mut Vec<u8>, s: &NullSplice) {
    put_null_path(out, &s.low);
    out.extend_from_slice(&s.new_index.to_le_bytes());
    for w in &s.new_siblings {
        put_word(out, w);
    }
    put_slot_opening(out, &s.prev);
}

fn put_bridge_witness(out: &mut Vec<u8>, w: &BridgeWitness) {
    match w {
        BridgeWitness::Lock(p) => {
            out.push(0);
            put_reg_path(out, p);
        }
        BridgeWitness::Register(s) => {
            out.push(1);
            put_reg_splice(out, s);
        }
        BridgeWitness::Release { reg, null } => {
            out.push(2);
            put_reg_path(out, reg);
            put_null_splice(out, null);
        }
    }
}

#[derive(Debug)]
pub(crate) struct Cursor<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    pub(crate) fn new(buf: &'a [u8]) -> Self {
        Cursor { buf, pos: 0 }
    }

    pub(crate) fn remaining(&self) -> usize {
        self.buf.len() - self.pos
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], BundleDecodeError> {
        let end = self.pos.checked_add(n).ok_or(BundleDecodeError::Truncated)?;
        if end > self.buf.len() {
            return Err(BundleDecodeError::Truncated);
        }
        let s = &self.buf[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    fn read_u8(&mut self) -> Result<u8, BundleDecodeError> {
        Ok(self.take(1)?[0])
    }

    fn read_u32_le(&mut self) -> Result<u32, BundleDecodeError> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn read_u64_le(&mut self) -> Result<u64, BundleDecodeError> {
        let b = self.take(8)?;
        Ok(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
    }

    fn read_count(&mut self, max: usize) -> Result<usize, BundleDecodeError> {
        let n = self.read_u32_le()? as usize;
        if n > max {
            return Err(BundleDecodeError::CountExceedsBound);
        }
        Ok(n)
    }

    pub(crate) fn read_word(&mut self) -> Result<Word12, BundleDecodeError> {
        let bytes = self.take(W12_BYTES)?;
        let mut w = ZERO12;
        for (i, limb) in w.iter_mut().enumerate() {
            let mut b = [0u8; 4];
            b.copy_from_slice(&bytes[i * 4..i * 4 + 4]);
            let v = u32::from_le_bytes(b);
            if v >= P {
                return Err(BundleDecodeError::NonCanonical);
            }
            *limb = F::new(v);
        }
        Ok(w)
    }

    pub(crate) fn read_auth_path(&mut self, depth: usize) -> Result<AuthPath, BundleDecodeError> {
        let index = self.read_u64_le()?;
        let leaf = self.read_word()?;
        let mut siblings = Vec::with_capacity(depth);
        for _ in 0..depth {
            siblings.push(self.read_word()?);
        }
        Ok(AuthPath { index, leaf, siblings })
    }

    pub(crate) fn read_ring_slot(&mut self, ring_depth: usize) -> Result<RingSlot, BundleDecodeError> {
        let index = self.read_u32_le()?;
        let leaf_old = self.read_word()?;
        let mut siblings = Vec::with_capacity(ring_depth);
        for _ in 0..ring_depth {
            siblings.push(self.read_word()?);
        }
        Ok(RingSlot { index, leaf_old, siblings })
    }

    pub(crate) fn read_coinbase_preimage(&mut self) -> Result<CoinbasePreimage, BundleDecodeError> {
        let amount = self.read_u64_le()?;
        let owner = self.read_word()?;
        let salt = self.read_word()?;
        Ok(CoinbasePreimage { amount, owner, salt })
    }


    fn read_reg_entry(&mut self) -> Result<RegEntry, BundleDecodeError> {
        let chain_id = self.read_word()?;
        let anchor_state = self.read_word()?;
        let mono = self.read_u32_le()?;
        let balance = self.read_u64_le()?;
        let next_index = self.read_u64_le()?;
        let next_value = self.read_word()?;
        Ok(RegEntry { chain_id, anchor_state, mono, balance, next_index, next_value })
    }

    fn read_siblings(&mut self, depth: usize) -> Result<Vec<Word12>, BundleDecodeError> {
        let mut v = Vec::with_capacity(depth);
        for _ in 0..depth {
            v.push(self.read_word()?);
        }
        Ok(v)
    }

    fn read_reg_path(&mut self, depth: usize) -> Result<RegPath, BundleDecodeError> {
        let index = self.read_u64_le()?;
        let entry = self.read_reg_entry()?;
        let siblings = self.read_siblings(depth)?;
        Ok(RegPath { index, entry, siblings })
    }

    fn read_slot_opening(&mut self, depth: usize) -> Result<SlotOpening, BundleDecodeError> {
        let leaf = self.read_word()?;
        let siblings = self.read_siblings(depth)?;
        Ok(SlotOpening { leaf, siblings })
    }

    fn read_reg_splice(&mut self, depth: usize) -> Result<RegSplice, BundleDecodeError> {
        let low = self.read_reg_path(depth)?;
        let new_index = self.read_u64_le()?;
        let new_siblings = self.read_siblings(depth)?;
        let prev = self.read_slot_opening(depth)?;
        Ok(RegSplice { low, new_index, new_siblings, prev })
    }

    fn read_null_path(&mut self, depth: usize) -> Result<NullPath, BundleDecodeError> {
        let low_index = self.read_u64_le()?;
        let low_key = self.read_word()?;
        let low_next_value = self.read_word()?;
        let low_next_index = self.read_u64_le()?;
        let siblings = self.read_siblings(depth)?;
        Ok(NullPath { low_index, low_key, low_next_value, low_next_index, siblings })
    }

    fn read_null_splice(&mut self, depth: usize) -> Result<NullSplice, BundleDecodeError> {
        let low = self.read_null_path(depth)?;
        let new_index = self.read_u64_le()?;
        let new_siblings = self.read_siblings(depth)?;
        let prev = self.read_slot_opening(depth)?;
        Ok(NullSplice { low, new_index, new_siblings, prev })
    }

    fn read_bridge_witness(&mut self, depth: usize) -> Result<BridgeWitness, BundleDecodeError> {
        match self.read_u8()? {
            0 => Ok(BridgeWitness::Lock(self.read_reg_path(depth)?)),
            1 => Ok(BridgeWitness::Register(self.read_reg_splice(depth)?)),
            2 => {
                let reg = self.read_reg_path(depth)?;
                let null = self.read_null_splice(depth)?;
                Ok(BridgeWitness::Release { reg, null })
            }
            _ => Err(BundleDecodeError::BadBridgeTag),
        }
    }
}

pub(crate) fn put_envelope_header(out: &mut Vec<u8>, state_depth: u8, ring_depth: u8) {
    out.extend_from_slice(&BUNDLE_MAGIC);
    out.push(BUNDLE_VERSION);
    out.push(state_depth);
    out.push(ring_depth);
}

pub(crate) fn decode_envelope<'a>(
    bytes: &'a [u8],
    expected_state_depth: u8,
    expected_ring_depth: u8,
) -> Result<Cursor<'a>, BundleDecodeError> {
    if bytes.len() > MAX_BUNDLE_SIZE {
        return Err(BundleDecodeError::TooLarge);
    }
    if bytes.len() < BUNDLE_HEADER_LEN || bytes[0..4] != BUNDLE_MAGIC {
        return Err(BundleDecodeError::BadMagic);
    }
    if bytes[4] != BUNDLE_VERSION {
        return Err(BundleDecodeError::BadVersion);
    }
    if bytes[5] != expected_state_depth {
        return Err(BundleDecodeError::StateDepthMismatch);
    }
    if bytes[6] != expected_ring_depth {
        return Err(BundleDecodeError::RingDepthMismatch);
    }
    let mut cur = Cursor::new(bytes);
    cur.pos = BUNDLE_HEADER_LEN;
    Ok(cur)
}

/// Encodes a bundle; panics if any path has the wrong number of siblings.
pub fn encode_bundle(b: &WitnessBundle) -> Vec<u8> {
    let sd = b.state_depth as usize;
    let rd = b.ring_depth as usize;
    let mut out = Vec::new();
    put_envelope_header(&mut out, b.state_depth, b.ring_depth);
    out.extend_from_slice(&(b.s_paths.len() as u32).to_le_bytes());
    for p in &b.s_paths {
        assert_eq!(p.siblings.len(), sd, "S_entry sibling count must equal state_depth");
        put_auth_path(&mut out, p);
    }
    assert_eq!(b.ring_slot.siblings.len(), rd, "ring slot sibling count must equal ring_depth");
    put_ring_slot(&mut out, &b.ring_slot);
    out.extend_from_slice(&(b.matured.len() as u32).to_le_bytes());
    for m in &b.matured {
        put_coinbase_preimage(&mut out, m);
    }
    assert!(
        b.bridge.len() <= specie_prover::registry_w24::MAX_BRIDGE_PROOFS as usize,
        "bridge witness count {} exceeds MAX_BRIDGE_PROOFS",
        b.bridge.len()
    );
    match b.bridge.as_slice() {
        [] => out.push(0),
        [w] => {
            assert_bridge_sibling_depths(w, sd);
            out.push(1);
            put_bridge_witness(&mut out, w);
        }
        many => {
            out.push(2);
            out.push(many.len() as u8);
            for w in many {
                assert_bridge_sibling_depths(w, sd);
                put_bridge_witness(&mut out, w);
            }
        }
    }
    out
}

fn assert_bridge_sibling_depths(w: &BridgeWitness, sd: usize) {
    let reg = |p: &RegPath| assert_eq!(p.siblings.len(), sd, "RegPath siblings must equal state_depth");
    let regsp = |s: &RegSplice| {
        reg(&s.low);
        assert_eq!(s.new_siblings.len(), sd, "RegSplice new_siblings must equal state_depth");
        assert_eq!(s.prev.siblings.len(), sd, "RegSplice prev.siblings must equal state_depth");
    };
    match w {
        BridgeWitness::Lock(p) => reg(p),
        BridgeWitness::Register(s) => regsp(s),
        BridgeWitness::Release { reg: r, null } => {
            reg(r);
            assert_eq!(null.low.siblings.len(), sd, "NullPath siblings must equal state_depth");
            assert_eq!(null.new_siblings.len(), sd, "NullSplice new_siblings must equal state_depth");
            assert_eq!(null.prev.siblings.len(), sd, "NullSplice prev.siblings must equal state_depth");
        }
    }
}

/// Decodes and fully validates a bundle against the expected state and ring depths.
pub fn decode_bundle(
    bytes: &[u8],
    expected_state_depth: u8,
    expected_ring_depth: u8,
) -> Result<WitnessBundle, BundleDecodeError> {
    let mut cur = decode_envelope(bytes, expected_state_depth, expected_ring_depth)?;
    let sd = expected_state_depth as usize;
    let rd = expected_ring_depth as usize;

    let n_s = cur.read_count(MAX_SEGS)?;
    let mut s_paths = Vec::with_capacity(n_s);
    for _ in 0..n_s {
        s_paths.push(cur.read_auth_path(sd)?);
    }

    let ring_slot = cur.read_ring_slot(rd)?;

    let n_m = cur.read_count(MAX_MATURED)?;
    let mut matured = Vec::with_capacity(n_m);
    for _ in 0..n_m {
        matured.push(cur.read_coinbase_preimage()?);
    }

    let bridge = match cur.read_u8()? {
        0 => Vec::new(),
        1 => vec![cur.read_bridge_witness(sd)?],
        2 => {
            let count = cur.read_u8()? as usize;
            // Flag 2 carries two or more ops; one op is always flag 1, so each bundle has one encoding.
            if count < 2 || count > specie_prover::registry_w24::MAX_BRIDGE_PROOFS as usize {
                return Err(BundleDecodeError::CountExceedsBound);
            }
            let mut ops = Vec::with_capacity(count);
            for _ in 0..count {
                ops.push(cur.read_bridge_witness(sd)?);
            }
            ops
        }
        _ => return Err(BundleDecodeError::BadFlag),
    };

    if cur.remaining() != 0 {
        return Err(BundleDecodeError::TrailingBytes);
    }
    Ok(WitnessBundle {
        state_depth: expected_state_depth,
        ring_depth: expected_ring_depth,
        s_paths,
        ring_slot,
        matured,
        bridge,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn word(limbs: [u32; N2]) -> Word12 {
        let mut w = ZERO12;
        for (i, v) in limbs.iter().enumerate() {
            w[i] = F::new(*v);
        }
        w
    }

    fn w0(v0: u32) -> Word12 {
        let mut w = ZERO12;
        w[0] = F::new(v0);
        w
    }

    fn sample_auth_path(depth: usize, seed: u32) -> AuthPath {
        AuthPath {
            index: seed as u64,
            leaf: word([seed + 1000; N2]),
            siblings: (0..depth).map(|i| word([seed + i as u32; N2])).collect(),
        }
    }

    fn sample_ring_slot(ring_depth: usize) -> RingSlot {
        RingSlot {
            index: 5,
            leaf_old: word([9; N2]),
            siblings: (0..ring_depth).map(|i| word([(i + 100) as u32; N2])).collect(),
        }
    }

    fn hex_to_bytes(s: &str) -> Vec<u8> {
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    }

    const SD: u8 = STATE_DEPTH as u8;
    const RD: u8 = 7;


    #[test]
    fn word_roundtrip() {
        let w = word([0, 1, 2, 3, 100, 65535, 65536, 0x0070_0000, P - 1, 7, 8, 9]);
        let mut out = Vec::new();
        put_word(&mut out, &w);
        assert_eq!(out.len(), W12_BYTES);
        let mut cur = Cursor::new(&out);
        assert_eq!(cur.read_word().expect("decode"), w);
        assert_eq!(cur.remaining(), 0);
    }

    #[test]
    fn word_max_canonical_ok() {
        let w = word([P - 1; N2]);
        let mut out = Vec::new();
        put_word(&mut out, &w);
        assert_eq!(Cursor::new(&out).read_word().expect("canonical"), w);
    }

    #[test]
    fn word_non_canonical_rejected() {
        let mut out = Vec::new();
        out.extend_from_slice(&P.to_le_bytes());
        for _ in 1..N2 {
            out.extend_from_slice(&0u32.to_le_bytes());
        }
        assert_eq!(Cursor::new(&out).read_word().unwrap_err(), BundleDecodeError::NonCanonical);
    }

    #[test]
    fn word_truncated_rejected() {
        let mut out = Vec::new();
        put_word(&mut out, &word([1; N2]));
        out.truncate(W12_BYTES - 1);
        assert_eq!(Cursor::new(&out).read_word().unwrap_err(), BundleDecodeError::Truncated);
    }


    #[test]
    fn envelope_roundtrip_positions_at_body() {
        let mut out = Vec::new();
        put_envelope_header(&mut out, SD, RD);
        out.extend_from_slice(&[0xAB, 0xCD]);
        assert_eq!(out.len(), BUNDLE_HEADER_LEN + 2);
        assert_eq!(decode_envelope(&out, SD, RD).expect("valid").remaining(), 2);
    }

    #[test]
    fn envelope_too_large_checked_before_magic() {
        let big = vec![0u8; MAX_BUNDLE_SIZE + 1];
        assert_eq!(decode_envelope(&big, SD, RD).unwrap_err(), BundleDecodeError::TooLarge);
    }

    #[test]
    fn envelope_bad_magic() {
        let mut out = Vec::new();
        put_envelope_header(&mut out, SD, RD);
        out[0] = b'X';
        assert_eq!(decode_envelope(&out, SD, RD).unwrap_err(), BundleDecodeError::BadMagic);
        assert_eq!(decode_envelope(&[0u8; 3], SD, RD).unwrap_err(), BundleDecodeError::BadMagic);
    }

    #[test]
    fn envelope_bad_version() {
        let mut out = Vec::new();
        put_envelope_header(&mut out, SD, RD);
        out[4] = BUNDLE_VERSION.wrapping_add(1);
        assert_eq!(decode_envelope(&out, SD, RD).unwrap_err(), BundleDecodeError::BadVersion);
    }

    #[test]
    fn envelope_state_depth_mismatch() {
        let mut out = Vec::new();
        put_envelope_header(&mut out, 24, RD);
        assert_eq!(decode_envelope(&out, SD, RD).unwrap_err(), BundleDecodeError::StateDepthMismatch);
        assert!(decode_envelope(&out, 24, RD).is_ok());
    }

    #[test]
    fn envelope_ring_depth_mismatch() {
        let mut out = Vec::new();
        put_envelope_header(&mut out, SD, 3);
        assert_eq!(decode_envelope(&out, SD, RD).unwrap_err(), BundleDecodeError::RingDepthMismatch);
        assert!(decode_envelope(&out, SD, 3).is_ok());
    }

    #[test]
    fn envelope_state_depth_checked_before_ring_depth() {
        let mut out = Vec::new();
        put_envelope_header(&mut out, 24, 3);
        assert_eq!(decode_envelope(&out, SD, RD).unwrap_err(), BundleDecodeError::StateDepthMismatch);
    }

    #[test]
    fn max_bundle_size_derivation_sane() {
        assert_eq!(MAX_SEGS, 8 * specie_prover::state_machine::TOP_SIG_CLASS as usize - 1);
        assert_eq!(MAX_SEGS, 4095);
        assert_eq!(PATH_BYTES, 30 * 48);
        assert!(MAX_BUNDLE_SIZE > 10_000_000, "cap too small: {MAX_BUNDLE_SIZE}");
        assert!(MAX_BUNDLE_SIZE < 20_000_000, "cap too large: {MAX_BUNDLE_SIZE}");
    }


    #[test]
    fn auth_path_roundtrip_has_leaf() {
        let p = sample_auth_path(STATE_DEPTH, 3);
        let mut out = Vec::new();
        put_auth_path(&mut out, &p);
        assert_eq!(out.len(), 8 + W12_BYTES + STATE_DEPTH * W12_BYTES);
        assert_eq!(Cursor::new(&out).read_auth_path(STATE_DEPTH).expect("decode"), p);
    }

    #[test]
    fn auth_path_truncated_siblings() {
        let mut out = Vec::new();
        put_auth_path(&mut out, &sample_auth_path(STATE_DEPTH, 0));
        out.truncate(out.len() - 1);
        assert_eq!(
            Cursor::new(&out).read_auth_path(STATE_DEPTH).unwrap_err(),
            BundleDecodeError::Truncated
        );
    }

    #[test]
    fn read_count_bounds() {
        let mut over = Vec::new();
        over.extend_from_slice(&(MAX_SEGS as u32 + 1).to_le_bytes());
        assert_eq!(Cursor::new(&over).read_count(MAX_SEGS).unwrap_err(), BundleDecodeError::CountExceedsBound);
        let mut ok = Vec::new();
        ok.extend_from_slice(&(MAX_SEGS as u32).to_le_bytes());
        assert_eq!(Cursor::new(&ok).read_count(MAX_SEGS).unwrap(), MAX_SEGS);
    }


    #[test]
    fn ring_slot_roundtrip() {
        let r = sample_ring_slot(7);
        let mut out = Vec::new();
        put_ring_slot(&mut out, &r);
        assert_eq!(out.len(), 4 + W12_BYTES + 7 * W12_BYTES);
        assert_eq!(Cursor::new(&out).read_ring_slot(7).expect("decode"), r);
    }

    #[test]
    fn ring_slot_regtest_depth3() {
        let r = RingSlot { index: 0, leaf_old: ZERO12, siblings: vec![ZERO12; 3] };
        let mut out = Vec::new();
        put_ring_slot(&mut out, &r);
        assert_eq!(out.len(), 4 + W12_BYTES + 3 * W12_BYTES);
        assert_eq!(Cursor::new(&out).read_ring_slot(3).expect("decode"), r);
    }

    #[test]
    fn ring_slot_truncated() {
        let mut out = Vec::new();
        put_ring_slot(&mut out, &sample_ring_slot(7));
        out.truncate(out.len() - 1);
        assert_eq!(Cursor::new(&out).read_ring_slot(7).unwrap_err(), BundleDecodeError::Truncated);
    }

    #[test]
    fn coinbase_preimage_roundtrip() {
        let p = CoinbasePreimage { amount: 0xFEED_FACE_1234_5678, owner: word([3; N2]), salt: word([4; N2]) };
        let mut out = Vec::new();
        put_coinbase_preimage(&mut out, &p);
        assert_eq!(out.len(), 8 + 2 * W12_BYTES);
        assert_eq!(Cursor::new(&out).read_coinbase_preimage().expect("decode"), p);
    }


    #[test]
    fn bundle_v1_roundtrip() {
        let b = WitnessBundle {
            state_depth: SD,
            ring_depth: 7,
            s_paths: vec![sample_auth_path(STATE_DEPTH, 1), sample_auth_path(STATE_DEPTH, 2)],
            ring_slot: sample_ring_slot(7),
            matured: vec![CoinbasePreimage { amount: 50, owner: word([1; N2]), salt: word([2; N2]) }],
            bridge: vec![],
        };
        let bytes = encode_bundle(&b);
        assert_eq!(decode_bundle(&bytes, SD, 7).expect("decode"), b);
    }

    #[test]
    fn bundle_empty_s_and_matured_ring_required() {
        let b = WitnessBundle {
            state_depth: SD, ring_depth: 3,
            s_paths: vec![],
            ring_slot: RingSlot { index: 0, leaf_old: ZERO12, siblings: vec![ZERO12; 3] },
            matured: vec![],
            bridge: vec![],
        };
        let bytes = encode_bundle(&b);
        assert_eq!(decode_bundle(&bytes, SD, 3).expect("decode"), b);
    }

    #[test]
    fn bundle_trailing_bytes_rejected() {
        let b = WitnessBundle {
            state_depth: SD, ring_depth: 7,
            s_paths: vec![], ring_slot: sample_ring_slot(7), matured: vec![], bridge: vec![],
        };
        let mut bytes = encode_bundle(&b);
        bytes.push(0xFF);
        assert_eq!(decode_bundle(&bytes, SD, 7).unwrap_err(), BundleDecodeError::TrailingBytes);
    }

    #[test]
    fn bundle_oversize_rejected() {
        let big = vec![0u8; MAX_BUNDLE_SIZE + 1];
        assert_eq!(decode_bundle(&big, SD, 7).unwrap_err(), BundleDecodeError::TooLarge);
    }

    #[test]
    fn bundle_s_paths_count_over_max_segs() {
        let mut bytes = Vec::new();
        put_envelope_header(&mut bytes, SD, 7);
        bytes.extend_from_slice(&((MAX_SEGS + 1) as u32).to_le_bytes());
        assert_eq!(decode_bundle(&bytes, SD, 7).unwrap_err(), BundleDecodeError::CountExceedsBound);
    }

    #[test]
    fn bundle_matured_count_over_max_rejected_before_loop() {
        let mut bytes = Vec::new();
        put_envelope_header(&mut bytes, SD, 7);
        bytes.extend_from_slice(&0u32.to_le_bytes());
        put_ring_slot(&mut bytes, &sample_ring_slot(7));
        bytes.extend_from_slice(&((MAX_MATURED + 1) as u32).to_le_bytes());
        assert_eq!(decode_bundle(&bytes, SD, 7).unwrap_err(), BundleDecodeError::CountExceedsBound);
    }

    #[test]
    fn bundle_non_canonical_limb_rejected() {
        let b = WitnessBundle {
            state_depth: SD, ring_depth: 7,
            s_paths: vec![], ring_slot: sample_ring_slot(7), matured: vec![], bridge: vec![],
        };
        let mut bytes = encode_bundle(&b);
        let off = BUNDLE_HEADER_LEN + 4 + 4;
        bytes[off..off + 4].copy_from_slice(&P.to_le_bytes());
        assert_eq!(decode_bundle(&bytes, SD, 7).unwrap_err(), BundleDecodeError::NonCanonical);
    }

    #[test]
    fn bundle_truncated_mid_field_rejected() {
        let b = WitnessBundle {
            state_depth: SD, ring_depth: 7,
            s_paths: vec![], ring_slot: sample_ring_slot(7), matured: vec![], bridge: vec![],
        };
        let mut bytes = encode_bundle(&b);
        bytes.truncate(BUNDLE_HEADER_LEN + 4 + 6);
        assert_eq!(decode_bundle(&bytes, SD, 7).unwrap_err(), BundleDecodeError::Truncated);
    }

    #[test]
    fn bundle_depth_skew_rejected_at_top_level() {
        let b = WitnessBundle {
            state_depth: SD, ring_depth: 7,
            s_paths: vec![], ring_slot: sample_ring_slot(7), matured: vec![], bridge: vec![],
        };
        let bytes = encode_bundle(&b);
        assert_eq!(decode_bundle(&bytes, SD, 3).unwrap_err(), BundleDecodeError::RingDepthMismatch);
    }

    #[test]
    fn bundle_bridge_flag_out_of_range_rejected() {
        let b = WitnessBundle {
            state_depth: SD, ring_depth: 7,
            s_paths: vec![], ring_slot: sample_ring_slot(7), matured: vec![], bridge: vec![],
        };
        let mut bytes = encode_bundle(&b);
        *bytes.last_mut().unwrap() = 3;
        assert_eq!(decode_bundle(&bytes, SD, 7).unwrap_err(), BundleDecodeError::BadFlag);
    }


    fn sample_reg_entry(seed: u32) -> RegEntry {
        RegEntry {
            chain_id: word([seed; N2]),
            anchor_state: word([seed + 1; N2]),
            mono: seed,
            balance: 1_000_000 + seed as u64,
            next_index: seed as u64 + 3,
            next_value: word([seed + 2; N2]),
        }
    }
    fn sample_reg_path(seed: u32) -> RegPath {
        RegPath {
            index: seed as u64,
            entry: sample_reg_entry(seed),
            siblings: (0..STATE_DEPTH).map(|i| word([seed + i as u32; N2])).collect(),
        }
    }
    fn sample_reg_splice(seed: u32) -> RegSplice {
        RegSplice {
            low: sample_reg_path(seed),
            new_index: seed as u64 + 100,
            new_siblings: (0..STATE_DEPTH).map(|i| word([seed + 500 + i as u32; N2])).collect(),
            prev: SlotOpening { leaf: word([seed + 900; N2]), siblings: (0..STATE_DEPTH).map(|i| word([seed + 600 + i as u32; N2])).collect() },
        }
    }
    fn sample_null_splice(seed: u32) -> NullSplice {
        NullSplice {
            low: NullPath {
                low_index: seed as u64,
                low_key: word([seed; N2]),
                low_next_value: word([seed + 1000; N2]),
                low_next_index: seed as u64 + 7,
                siblings: (0..STATE_DEPTH).map(|i| word([seed + i as u32; N2])).collect(),
            },
            new_index: seed as u64 + 200,
            new_siblings: (0..STATE_DEPTH).map(|i| word([seed + 700 + i as u32; N2])).collect(),
            prev: SlotOpening { leaf: word([seed + 950; N2]), siblings: (0..STATE_DEPTH).map(|i| word([seed + 800 + i as u32; N2])).collect() },
        }
    }
    fn bridge_bundle(bridge: BridgeWitness) -> WitnessBundle {
        WitnessBundle {
            state_depth: SD,
            ring_depth: 7,
            s_paths: vec![sample_auth_path(STATE_DEPTH, 1)],
            ring_slot: sample_ring_slot(7),
            matured: vec![],
            bridge: vec![bridge],
        }
    }

    #[test]
    fn bridge_lock_bundle_roundtrip() {
        let b = bridge_bundle(BridgeWitness::Lock(sample_reg_path(3)));
        assert_eq!(decode_bundle(&encode_bundle(&b), SD, 7).expect("decode"), b);
    }

    #[test]
    fn bridge_register_bundle_roundtrip() {
        let b = bridge_bundle(BridgeWitness::Register(sample_reg_splice(4)));
        assert_eq!(decode_bundle(&encode_bundle(&b), SD, 7).expect("decode"), b);
    }

    #[test]
    fn bridge_release_bundle_roundtrip_and_fits_cap() {
        let b = bridge_bundle(BridgeWitness::Release { reg: sample_reg_path(5), null: sample_null_splice(6) });
        let bytes = encode_bundle(&b);
        assert_eq!(decode_bundle(&bytes, SD, 7).expect("decode"), b);
        assert!(bytes.len() <= MAX_BUNDLE_SIZE, "release bundle exceeds cap: {}", bytes.len());
    }

    #[test]
    fn bridge_stream2_sizes_match_the_constants() {
        assert_eq!(REG_ENTRY_BYTES, 164);
        assert_eq!(REG_PATH_BYTES, 1612);
        assert_eq!(NULL_PATH_BYTES, 1552);
        assert_eq!(SLOT_OPENING_BYTES, 1488);
        assert_eq!(STREAM2_OP_MAX_BYTES, 1 + 1612 + 4488);
        assert_eq!(STREAM2_MAX_BYTES, 2 + 32 * STREAM2_OP_MAX_BYTES);
        let mut out = Vec::new();
        put_reg_path(&mut out, &sample_reg_path(1));
        assert_eq!(out.len(), REG_PATH_BYTES);
    }

    #[test]
    fn bridge_bad_op_tag_rejected() {
        let mut bytes = Vec::new();
        put_envelope_header(&mut bytes, SD, 7);
        bytes.extend_from_slice(&0u32.to_le_bytes());
        put_ring_slot(&mut bytes, &sample_ring_slot(7));
        bytes.extend_from_slice(&0u32.to_le_bytes());
        bytes.push(1);
        bytes.push(99);
        assert_eq!(decode_bundle(&bytes, SD, 7).unwrap_err(), BundleDecodeError::BadBridgeTag);
    }

    #[test]
    fn bridge_flag_set_but_witness_truncated() {
        let mut bytes = Vec::new();
        put_envelope_header(&mut bytes, SD, 7);
        bytes.extend_from_slice(&0u32.to_le_bytes());
        put_ring_slot(&mut bytes, &sample_ring_slot(7));
        bytes.extend_from_slice(&0u32.to_le_bytes());
        bytes.push(1);
        bytes.push(0);
        assert_eq!(decode_bundle(&bytes, SD, 7).unwrap_err(), BundleDecodeError::Truncated);
    }

    #[test]
    fn bridge_none_is_byte_identical_to_v1() {
        let b = WitnessBundle {
            state_depth: SD, ring_depth: 7,
            s_paths: vec![sample_auth_path(STATE_DEPTH, 1)], ring_slot: sample_ring_slot(7), matured: vec![], bridge: vec![],
        };
        let bytes = encode_bundle(&b);
        assert_eq!(*bytes.last().unwrap(), 0, "bridge=[] must end in a single 0 flag byte");
        assert!(decode_bundle(&bytes, SD, 7).expect("decode").bridge.is_empty());
    }

    #[test]
    fn bridge_multi_k32_roundtrip_and_fits_cap() {
        let mut ops = Vec::with_capacity(32);
        for i in 0..32u32 {
            ops.push(match i % 3 {
                0 => BridgeWitness::Register(sample_reg_splice(i + 1)),
                1 => BridgeWitness::Lock(sample_reg_path(i + 1)),
                _ => BridgeWitness::Release { reg: sample_reg_path(i + 1), null: sample_null_splice(i + 100) },
            });
        }
        let b = WitnessBundle {
            state_depth: SD,
            ring_depth: 7,
            s_paths: vec![sample_auth_path(STATE_DEPTH, 1)],
            ring_slot: sample_ring_slot(7),
            matured: vec![],
            bridge: ops,
        };
        let bytes = encode_bundle(&b);
        assert!(bytes.len() <= MAX_BUNDLE_SIZE, "K=32 bridge bundle exceeds cap: {}", bytes.len());
        assert_eq!(decode_bundle(&bytes, SD, 7).expect("decode K=32"), b);
    }


    #[test]
    fn bridge_flag_2_needs_two_to_k_ops() {
        let one = bridge_bundle(BridgeWitness::Release { reg: sample_reg_path(5), null: sample_null_splice(6) });
        let form1 = encode_bundle(&one);
        let mut none = one.clone();
        none.bridge.clear();
        let at = encode_bundle(&none).len() - 1;
        assert_eq!(form1[at], 1, "one op is written as flag 1");
        let mut form2 = form1.clone();
        form2[at] = 2;
        form2.insert(at + 1, 1);
        assert_eq!(decode_bundle(&form2, SD, 7).unwrap_err(), BundleDecodeError::CountExceedsBound,
                   "flag 2 with one op would be a second encoding of the flag-1 bundle");
        for bad in [0u8, specie_prover::registry_w24::MAX_BRIDGE_PROOFS as u8 + 1] {
            form2[at + 1] = bad;
            assert_eq!(decode_bundle(&form2, SD, 7).unwrap_err(), BundleDecodeError::CountExceedsBound);
        }
        form2[at + 1] = 2;
        assert_eq!(decode_bundle(&form2, SD, 7).unwrap_err(), BundleDecodeError::Truncated,
                   "control: count 2 passes the count check and runs out of witnesses");
    }

    const KAT_V1_JSON: &str = include_str!("../../../../conformance/witness_bundle_v1.json");

    fn kat_v1_hex() -> String {
        let marker = "\"bytes_hex\": \"";
        let start = KAT_V1_JSON.find(marker).expect("bytes_hex key") + marker.len();
        let rest = &KAT_V1_JSON[start..];
        let end = rest.find('"').expect("closing quote");
        rest[..end].to_string()
    }

    #[test]
    fn kat_v1_decodes_and_reencodes_bitforbit() {
        let hex = kat_v1_hex();
        assert_eq!(hex.len() % 2, 0, "hex must be even length");
        let bytes = hex_to_bytes(&hex);
        let b = decode_bundle(&bytes, 30, 7).expect("KAT must decode");

        assert_eq!(b.state_depth, 30);
        assert_eq!(b.ring_depth, 7);
        assert_eq!(b.s_paths.len(), 1);
        assert_eq!(b.s_paths[0].index, 7);
        assert_eq!(b.s_paths[0].leaf, w0(1));
        assert_eq!(b.s_paths[0].siblings, vec![ZERO12; 30]);
        assert_eq!(b.ring_slot.index, 5);
        assert_eq!(b.ring_slot.leaf_old, w0(9));
        assert_eq!(b.ring_slot.siblings, vec![ZERO12; 7]);
        assert_eq!(b.matured.len(), 1);
        assert_eq!(b.matured[0].amount, 50);
        assert_eq!(b.matured[0].owner, w0(1));
        assert_eq!(b.matured[0].salt, w0(2));

        assert_eq!(encode_bundle(&b), bytes, "fold encoder must reproduce the shared hex");
    }
}
