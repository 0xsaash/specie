//! Canonical transaction wire format, the digest `dig(tx)`, and the leaf-effects batch.
//! Owns the consensus serialization, the width-24 Merkle-Damgard digest (`DOM_DIGEST`) and the
//! effects encoding; conformance `tx_kats.json` pins serialized bytes, `txid` and effects.
//! Every consensus Word is a 12-limb `Word12`: 48 bytes, each limb a canonical u32 LE (< p).
//! Layout: u8 version | u8 n_in | u8 n_out | u64 fee_max | u64 expiry_height, then a version-2
//! bridge lock blob or a version-3 registration blob, then the inputs (amount, owner, salt, idx,
//! sig) and outputs (amount, owner, salt, idx). Deserialize is strict: bad version, over-limit
//! counts, amounts above A_MAX, non-canonical Words, short buffers and trailing bytes all fail.
//! `dig(tx)` is the seed Word the signature signs and equals the `txid`; it commits the fee
//! ceiling `fee_max` and the last (floating) output without its amount, so it is height-stable.

use std::sync::OnceLock;

use p3_field::PrimeField32;

use crate::digest_w24 as digest;
use crate::hash::{commitment_of_12, A_MAX};
use crate::poseidon2::F;
use crate::poseidon2_w24::{Consts24, Word12, N2, ZERO12};
use crate::state_machine::{MAX_INPUTS, MAX_OUTPUTS};

/// Transaction version 1: an ordinary spend.
pub const TX_VERSION: u8 = 1;
// spec: def:txexpiry
/// Expiry height used by the worked-example fixtures; part of their pinned digests.
pub const WORKED_EXAMPLE_EXPIRY: u64 = 1_000_000;
/// Transaction version 2: a BRIDGE_LOCK that locks `a_lock` into a chain's registry reserve.
pub const TX_VERSION_V2: u8 = 2;
/// Transaction version 3: a BRIDGE_REGISTER that registers a spend layer, with one output.
pub const TX_VERSION_V3: u8 = 3;
/// KoalaBear field modulus; every Word limb must be below it.
pub const P: u32 = 0x7F00_0001;

/// Byte length of a serialized consensus Word: 12 limbs of 4 bytes.
pub const WORD_BYTES: usize = N2 * 4;


/// Serializes a Word to 48 bytes, each limb a canonical u32 little-endian.
pub fn word_to_bytes_12(w: &Word12) -> [u8; WORD_BYTES] {
    let mut b = [0u8; WORD_BYTES];
    for i in 0..N2 {
        b[i * 4..i * 4 + 4].copy_from_slice(&w[i].as_canonical_u32().to_le_bytes());
    }
    b
}

/// Infallible parse for trusted canonical bytes only; untrusted input needs the checked form.
pub fn word_from_bytes_12(b: &[u8; WORD_BYTES]) -> Word12 {
    core::array::from_fn(|i| F::new(u32::from_le_bytes([b[i * 4], b[i * 4 + 1], b[i * 4 + 2], b[i * 4 + 3]])))
}

fn is_canonical_word12_bytes(b: &[u8; WORD_BYTES]) -> bool {
    (0..N2).all(|i| u32::from_le_bytes([b[i * 4], b[i * 4 + 1], b[i * 4 + 2], b[i * 4 + 3]]) < P)
}

/// Consensus parse of a Word: Some iff every limb is canonical.
pub fn word_from_bytes_checked_12(b: &[u8; WORD_BYTES]) -> Option<Word12> {
    is_canonical_word12_bytes(b).then(|| word_from_bytes_12(b))
}

// spec: def:register, def:registry
/// Registered spend-layer parameters of a BRIDGE_REGISTER; a fixed 200-byte wire blob.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegParams {
    pub burn_contract: Word12,
    pub anchor_genesis: Word12,
    pub recovery_rule: Word12,
    pub release_vk_commit: Word12,
    pub envelope_version: u32,
    // spec: def:register
    pub staleness_window: u32,
}

/// Names for the positions in `RegParams::param_words()`; the only way to index it.
pub mod pw {
    pub const BURN_CONTRACT: usize = 0;
    pub const ANCHOR_GENESIS: usize = 1;
    pub const RECOVERY_RULE: usize = 2;
    pub const RELEASE_VK_COMMIT: usize = 3;
    pub const CFG: usize = 4;
    pub const COUNT: usize = 5;
}

impl RegParams {
    // spec: def:registry
    /// The canonical param Words folded into `chain_id`, in fixed order.
    pub fn param_words(&self) -> Vec<Word12> {
        let mut cfg = ZERO12;
        cfg[0] = F::new(self.envelope_version);
        cfg[1] = F::new(self.staleness_window);
        let out = vec![self.burn_contract, self.anchor_genesis, self.recovery_rule, self.release_vk_commit, cfg];
        debug_assert_eq!(out.len(), pw::COUNT, "pw::COUNT must track this vector's length");
        debug_assert_eq!(out[pw::BURN_CONTRACT], self.burn_contract, "pw::BURN_CONTRACT names the wrong slot");
        debug_assert_eq!(out[pw::ANCHOR_GENESIS], self.anchor_genesis, "pw::ANCHOR_GENESIS names the wrong slot");
        debug_assert_eq!(out[pw::RECOVERY_RULE], self.recovery_rule, "pw::RECOVERY_RULE names the wrong slot");
        debug_assert_eq!(out[pw::RELEASE_VK_COMMIT], self.release_vk_commit, "pw::RELEASE_VK_COMMIT names the wrong slot");
        debug_assert_eq!(out[pw::CFG], cfg, "pw::CFG names the wrong slot");
        out
    }
    // spec: def:registry
    /// The self-certifying chain id: a domain-separated fold of the param Words.
    pub fn chain_id(&self, c: &Consts24) -> Word12 {
        crate::bridge_register::chain_id_12(c, &self.param_words())
    }
}

fn consts() -> &'static Consts24 {
    static C: OnceLock<Consts24> = OnceLock::new();
    C.get_or_init(Consts24::frozen)
}

// spec: def:bridgelock
/// BRIDGE_LOCK fields: credited chain id, locked amount and the mint-commitment opening.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LockFields { pub chain_id: Word12, pub a_lock: u64, pub mint_selector: u32, pub dest: Word12, pub nonce: Word12 }

impl LockFields {
    // spec: def:mintcommit
    /// The mint commitment derived from the opening, using the credited chain id.
    pub fn mint_commitment(&self, c: &Consts24) -> Word12 {
        crate::hash::mint_commitment_12(c, self.mint_selector, &self.chain_id, &self.dest, &self.nonce)
    }
}

/// A transaction input with its recorded consumption slot `idx` (unsigned, not in the txid).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireInput { pub amount: u64, pub owner: Word12, pub salt: Word12, pub idx: u32, pub sig: Vec<u8> }
/// A transaction output with its destination slot `idx` (unsigned, not in the txid).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireOutput { pub amount: u64, pub owner: Word12, pub salt: Word12, pub idx: u32 }

// spec: def:bridgelock
/// A canonical transaction; `lock` is set iff version 2 and `reg_params` iff version 3.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireTx {
    pub version: u8,
    pub fee_max: u64,
    // spec: def:txexpiry
    pub expiry_height: u64,
    pub inputs: Vec<WireInput>,
    pub outputs: Vec<WireOutput>,
    pub lock: Option<LockFields>,
    pub reg_params: Option<RegParams>,
}

impl WireTx {
    /// Builds an ordinary version-1 transaction with signed fee ceiling `fee_max`.
    pub fn v1(fee_max: u64, expiry: u64, inputs: Vec<WireInput>, outputs: Vec<WireOutput>) -> Self {
        WireTx { version: TX_VERSION, fee_max, expiry_height: expiry, inputs, outputs, lock: None, reg_params: None }
    }
    /// Builds a version-2 BRIDGE_LOCK transaction.
    pub fn bridge_lock(fee_max: u64, expiry: u64, inputs: Vec<WireInput>, outputs: Vec<WireOutput>, lock: LockFields) -> Self {
        WireTx { version: TX_VERSION_V2, fee_max, expiry_height: expiry, inputs, outputs, lock: Some(lock), reg_params: None }
    }
    /// Builds a version-3 BRIDGE_REGISTER transaction.
    pub fn bridge_register(fee_max: u64, expiry: u64, inputs: Vec<WireInput>, outputs: Vec<WireOutput>, params: RegParams) -> Self {
        WireTx { version: TX_VERSION_V3, fee_max, expiry_height: expiry, inputs, outputs, lock: None, reg_params: Some(params) }
    }
}

/// Reasons a transaction or body fails to serialize or parse.
#[derive(Debug, PartialEq, Eq)]
pub enum TxError {
    BadVersion, TooManyInputs, TooManyOutputs, AmountOverflow, NonCanonicalWord, Short, Trailing,
    FeeUnderflow,
    IndexOutOfRange,
    TooManyMatured,
    BridgeLockInvalidOutputs,
    RegisterInvalidOutputs,
    // spec: def:relayedextra
    TooManyReleases,
    TooLong,
    InvalidReleaseBatch,
}


impl WireTx {
    /// Serializes, returning Err if version and payload disagree or counts exceed the limits.
    pub fn try_serialize(&self) -> Result<Vec<u8>, TxError> {
        if self.inputs.len() > MAX_INPUTS { return Err(TxError::TooManyInputs); }
        if self.outputs.len() > MAX_OUTPUTS { return Err(TxError::TooManyOutputs); }
        let mut o = Vec::new();
        o.push(self.version);
        o.push(self.inputs.len() as u8);
        o.push(self.outputs.len() as u8);
        o.extend_from_slice(&self.fee_max.to_le_bytes());
        o.extend_from_slice(&self.expiry_height.to_le_bytes()); // spec: def:txexpiry
        if self.version == TX_VERSION_V2 {
            let l = self.lock.as_ref().ok_or(TxError::BridgeLockInvalidOutputs)?;
            if self.outputs.len() != 1 { return Err(TxError::BridgeLockInvalidOutputs); }
            o.extend_from_slice(&word_to_bytes_12(&l.chain_id));
            o.extend_from_slice(&l.a_lock.to_le_bytes());
            o.extend_from_slice(&l.mint_selector.to_le_bytes());
            o.extend_from_slice(&word_to_bytes_12(&l.dest));
            o.extend_from_slice(&word_to_bytes_12(&l.nonce));
        }
        if self.version == TX_VERSION_V3 {
            let p = self.reg_params.as_ref().ok_or(TxError::RegisterInvalidOutputs)?;
            o.extend_from_slice(&word_to_bytes_12(&p.burn_contract));
            o.extend_from_slice(&word_to_bytes_12(&p.anchor_genesis));
            o.extend_from_slice(&word_to_bytes_12(&p.recovery_rule));
            o.extend_from_slice(&word_to_bytes_12(&p.release_vk_commit));
            o.extend_from_slice(&p.envelope_version.to_le_bytes());
            o.extend_from_slice(&p.staleness_window.to_le_bytes());
        }
        for i in &self.inputs {
            o.extend_from_slice(&i.amount.to_le_bytes());
            o.extend_from_slice(&word_to_bytes_12(&i.owner));
            o.extend_from_slice(&word_to_bytes_12(&i.salt));
            o.extend_from_slice(&i.idx.to_le_bytes());
            o.extend_from_slice(&(i.sig.len() as u32).to_le_bytes());
            o.extend_from_slice(&i.sig);
        }
        for j in &self.outputs {
            o.extend_from_slice(&j.amount.to_le_bytes());
            o.extend_from_slice(&word_to_bytes_12(&j.owner));
            o.extend_from_slice(&word_to_bytes_12(&j.salt));
            o.extend_from_slice(&j.idx.to_le_bytes());
        }
        Ok(o)
    }

    pub fn serialize(&self) -> Vec<u8> {
        self.try_serialize()
            .expect("WireTx::serialize on a version/payload-inconsistent tx — use try_serialize() for untrusted input")
    }
}

// spec: def:payload
/// Canonical coinbase leaf of `payloadRoot`: output count, then amount and owner per output.
pub fn coinbase_leaf(outputs: &[(u64, Word12)]) -> Vec<u8> {
    // spec: rule:coinbase
    assert!(outputs.len() <= u8::MAX as usize, "coinbase outputs exceed the u8 count prefix (spec rule:coinbase)");
    let mut o = Vec::new();
    o.push(outputs.len() as u8);
    for (amount, owner) in outputs {
        o.extend_from_slice(&amount.to_le_bytes());
        o.extend_from_slice(&word_to_bytes_12(owner));
    }
    o
}

/// Canonical matured-slot leaf: a u32 count followed by each slot index.
pub fn matured_leaf(matured: &[u32]) -> Vec<u8> {
    let mut o = Vec::new();
    o.extend_from_slice(&(matured.len() as u32).to_le_bytes());
    for idx in matured {
        o.extend_from_slice(&idx.to_le_bytes());
    }
    o
}

// spec: def:payload
/// Canonical release leaf: the release statement followed by sha256 of its witness.
pub fn release_leaf(release: &WireRelease, witness: &WireReleaseWitness) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    let mut wit = Vec::new();
    wit.extend_from_slice(&(witness.proof_bytes.len() as u32).to_le_bytes());
    wit.extend_from_slice(&witness.proof_bytes);
    wit.extend_from_slice(&(witness.vk_bytes.len() as u32).to_le_bytes());
    wit.extend_from_slice(&witness.vk_bytes);
    for pw in &witness.param_words {
        wit.extend_from_slice(&word_to_bytes_12(pw));
    }
    let wh: [u8; 32] = Sha256::digest(&wit).into();

    let mut o = Vec::new();
    o.extend_from_slice(&word_to_bytes_12(&release.chain_id));
    o.extend_from_slice(&release.net.to_le_bytes());
    o.extend_from_slice(&word_to_bytes_12(&release.dest));
    o.extend_from_slice(&word_to_bytes_12(&release.nf));
    o.extend_from_slice(&release.idx.to_le_bytes());
    o.extend_from_slice(&wh);
    o
}

/// Serializes a producer body: emission, coinbase leaf, transaction count and transactions.
pub fn serialize_producer_body(coinbase: &[(u64, Word12)], txs: &[WireTx]) -> Vec<u8> {
    serialize_producer_body_v2(coinbase, &[], txs)
}
pub fn serialize_producer_body_v2(coinbase: &[(u64, Word12)], matured: &[u32], txs: &[WireTx]) -> Vec<u8> {
    assert!(matured.len() <= crate::state_machine::MAXCB, "matured section exceeds MAXCB");
    let emission: u64 = coinbase.iter().map(|(a, _)| *a).sum();
    let mut o = Vec::new();
    o.extend_from_slice(&emission.to_le_bytes());
    o.extend_from_slice(&coinbase_leaf(coinbase));
    o.extend_from_slice(&(matured.len() as u32).to_le_bytes());
    for m in matured { o.extend_from_slice(&m.to_le_bytes()); }
    o.extend_from_slice(&(txs.len() as u32).to_le_bytes());
    for tx in txs {
        o.extend_from_slice(&tx.serialize());
    }
    o
}


struct Cur<'a> { b: &'a [u8], i: usize }
impl<'a> Cur<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], TxError> {
        if self.i + n > self.b.len() { return Err(TxError::Short); }
        let s = &self.b[self.i..self.i + n];
        self.i += n;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, TxError> { Ok(self.take(1)?[0]) }
    fn u32(&mut self) -> Result<u32, TxError> { Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap())) }
    fn u64(&mut self) -> Result<u64, TxError> { Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap())) }
    fn word(&mut self) -> Result<Word12, TxError> {
        let b = self.take(WORD_BYTES)?;
        let mut a = [0u8; WORD_BYTES];
        a.copy_from_slice(b);
        word_from_bytes_checked_12(&a).ok_or(TxError::NonCanonicalWord)
    }
}

/// Strictly parses one transaction, rejecting trailing bytes.
pub fn deserialize(bytes: &[u8]) -> Result<WireTx, TxError> {
    let mut c = Cur { b: bytes, i: 0 };
    let tx = parse_tx(&mut c)?;
    if c.i != bytes.len() { return Err(TxError::Trailing); }
    Ok(tx)
}

fn parse_tx(c: &mut Cur) -> Result<WireTx, TxError> {
    let version = c.u8()?;
    if version != TX_VERSION && version != TX_VERSION_V2 && version != TX_VERSION_V3 { return Err(TxError::BadVersion); }
    let n_in = c.u8()? as usize;
    let n_out = c.u8()? as usize;
    if n_in > MAX_INPUTS { return Err(TxError::TooManyInputs); }
    if n_out > MAX_OUTPUTS { return Err(TxError::TooManyOutputs); }
    let fee_max = c.u64()?;
    if fee_max > A_MAX { return Err(TxError::AmountOverflow); }
    // spec: def:txexpiry
    let expiry_height = c.u64()?;
    if expiry_height > A_MAX { return Err(TxError::AmountOverflow); }
    let lock = if version == TX_VERSION_V2 {
        if n_out != 1 { return Err(TxError::BridgeLockInvalidOutputs); }
        let chain_id = c.word()?;
        let a_lock = c.u64()?;
        if a_lock > A_MAX { return Err(TxError::AmountOverflow); }
        let mint_selector = c.u32()?;
        if mint_selector >= 0x7f00_0001 { return Err(TxError::NonCanonicalWord); }
        let dest = c.word()?;
        let nonce = c.word()?;
        Some(LockFields { chain_id, a_lock, mint_selector, dest, nonce })
    } else { None };
    let reg_params = if version == TX_VERSION_V3 {
        if n_out != 1 { return Err(TxError::RegisterInvalidOutputs); }
        Some(RegParams {
            burn_contract: c.word()?,
            anchor_genesis: c.word()?,
            recovery_rule: c.word()?,
            release_vk_commit: c.word()?,
            envelope_version: { let v = c.u32()?; if v >= 0x7f00_0001 { return Err(TxError::NonCanonicalWord); } v },
            staleness_window: { let v = c.u32()?; if v >= 0x7f00_0001 { return Err(TxError::NonCanonicalWord); } v },
        })
    } else { None };

    let mut inputs = Vec::with_capacity(n_in);
    for _ in 0..n_in {
        let amount = c.u64()?;
        if amount > A_MAX { return Err(TxError::AmountOverflow); }
        let owner = c.word()?;
        let salt = c.word()?;
        let idx = c.u32()?;
        if idx as u64 >= crate::indexed_tree_w24::CAPACITY { return Err(TxError::IndexOutOfRange); }
        let sig_len = c.u32()? as usize;
        if sig_len > crate::state_machine::WIRE_SIG_LEN as usize { return Err(TxError::TooLong); }
        let sig = c.take(sig_len)?.to_vec();
        inputs.push(WireInput { amount, owner, salt, idx, sig });
    }
    let mut outputs = Vec::with_capacity(n_out);
    for _ in 0..n_out {
        let amount = c.u64()?;
        if amount > A_MAX { return Err(TxError::AmountOverflow); }
        let owner = c.word()?;
        let salt = c.word()?;
        let idx = c.u32()?;
        if idx as u64 >= crate::indexed_tree_w24::CAPACITY { return Err(TxError::IndexOutOfRange); }
        outputs.push(WireOutput { amount, owner, salt, idx });
    }
    Ok(WireTx { version, fee_max, expiry_height, inputs, outputs, lock, reg_params })
}

/// Inverse of `serialize_producer_body`; None on any malformed input.
pub fn deserialize_producer_body(bytes: &[u8]) -> Option<(u64, Vec<(u64, Word12)>, Vec<WireTx>)> {
    let (emission, coinbase, _matured, txs) = deserialize_producer_body_v2(bytes)?;
    Some((emission, coinbase, txs))
}
fn parse_matured(c: &mut Cur) -> Result<Vec<u32>, TxError> {
    let n = c.u32()? as usize;
    if n > crate::state_machine::MAXCB { return Err(TxError::TooManyMatured); }
    let mut v = Vec::new();

    for _ in 0..n {
        let idx = c.u32()?;
        if idx as u64 >= crate::indexed_tree_w24::CAPACITY { return Err(TxError::IndexOutOfRange); }
        v.push(idx);
    }
    Ok(v)
}
/// Strict parse of a body with matured slots: (emission, coinbase, matured, txs).
#[allow(clippy::type_complexity)]
pub fn deserialize_producer_body_v2(bytes: &[u8]) -> Option<(u64, Vec<(u64, Word12)>, Vec<u32>, Vec<WireTx>)> {
    let mut c = Cur { b: bytes, i: 0 };
    let emission = c.u64().ok()?;
    if emission > (crate::state_machine::MAXCB as u64) * A_MAX { return None; }
    let n_cb = c.u8().ok()? as usize;
    if n_cb == 0 || n_cb > crate::state_machine::MAXCB { return None; }
    let mut coinbase = Vec::with_capacity(n_cb);
    for _ in 0..n_cb {
        let amount = c.u64().ok()?;
        if amount > A_MAX { return None; }
        let owner = c.word().ok()?;
        coinbase.push((amount, owner));
    }
    if emission as u128 != coinbase.iter().map(|(a, _)| *a as u128).sum::<u128>() { return None; }
    let matured = parse_matured(&mut c).ok()?;
    let n_tx = c.u32().ok()? as usize;
    let mut txs = Vec::new();
    for _ in 0..n_tx {
        txs.push(parse_tx(&mut c).ok()?);
    }
    if c.i != bytes.len() { return None; }
    Some((emission, coinbase, matured, txs))
}


// spec: def:relayedextra
/// One block release record carrying gross amount, destination, nullifier and slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WireReleaseGross {
    pub chain_id: Word12,
    pub gross: u64,
    pub dest: Word12,
    pub nf: Word12,
    pub idx: u32,
}

// spec: def:relayedextra
/// One prunable Pi_meta batch witness covering 1 to 32 contiguous releases.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireBatchWitness {
    pub b_cnt: u32,
    pub proof_bytes: Vec<u8>,
    pub vk_bytes: Vec<u8>,
    pub param_words: [Word12; 5],
}

/// Unplaced burn statement in a P2P ReleaseBatch: no slot index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnplacedBurnRecord {
    pub chain_id: Word12,
    pub gross: u64,
    pub dest: Word12,
    pub nf: Word12,
}

/// Canonical unplaced P2P or RPC release batch: records plus one batch witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnplacedReleaseBatch {
    pub records: Vec<UnplacedBurnRecord>,
    pub witness: WireBatchWitness,
}

pub fn serialize_releases_gross(releases: &[WireReleaseGross]) -> Vec<u8> {
    let mut o = Vec::with_capacity(4 + releases.len() * 156);
    o.extend_from_slice(&(releases.len() as u32).to_le_bytes());
    for r in releases {
        o.extend_from_slice(&word_to_bytes_12(&r.chain_id));
        o.extend_from_slice(&r.gross.to_le_bytes());
        o.extend_from_slice(&word_to_bytes_12(&r.dest));
        o.extend_from_slice(&word_to_bytes_12(&r.nf));
        o.extend_from_slice(&r.idx.to_le_bytes());
    }
    o
}

pub fn deserialize_releases_gross(bytes: &[u8]) -> Result<Vec<WireReleaseGross>, TxError> {
    let mut c = Cur { b: bytes, i: 0 };
    let n = c.u32()? as usize;
    if n > crate::registry_w24::MAX_BRIDGE_PROOFS as usize {
        return Err(TxError::TooManyReleases);
    }
    let mut v = Vec::new();
    for _ in 0..n {
        let chain_id = c.word()?;
        let gross = c.u64()?;
        if gross > crate::state_machine::MAX_RELEASE_AMOUNT {
            return Err(TxError::AmountOverflow);
        }
        let dest = c.word()?;
        let nf = c.word()?;
        let idx = c.u32()?;
        if idx as u64 >= crate::indexed_tree_w24::CAPACITY {
            return Err(TxError::IndexOutOfRange);
        }
        v.push(WireReleaseGross { chain_id, gross, dest, nf, idx });
    }
    if c.i != bytes.len() {
        return Err(TxError::Trailing);
    }
    Ok(v)
}

pub fn serialize_batch_witness(w: &WireBatchWitness) -> Vec<u8> {
    let mut o = Vec::new();
    o.extend_from_slice(&w.b_cnt.to_le_bytes());
    o.extend_from_slice(&(w.proof_bytes.len() as u32).to_le_bytes());
    o.extend_from_slice(&w.proof_bytes);
    o.extend_from_slice(&(w.vk_bytes.len() as u32).to_le_bytes());
    o.extend_from_slice(&w.vk_bytes);
    for pw in &w.param_words {
        o.extend_from_slice(&word_to_bytes_12(pw));
    }
    o
}

pub fn serialize_batch_witnesses(witnesses: &[WireBatchWitness]) -> Vec<u8> {
    let mut o = Vec::new();
    o.extend_from_slice(&(witnesses.len() as u32).to_le_bytes());
    for w in witnesses {
        o.extend_from_slice(&serialize_batch_witness(w));
    }
    o
}

pub fn deserialize_batch_witnesses(bytes: &[u8], expected_n_releases: usize) -> Result<Vec<WireBatchWitness>, TxError> {
    let mut c = Cur { b: bytes, i: 0 };
    let m = c.u32()? as usize;
    if m > crate::registry_w24::MAX_RELEASE_BATCHES as usize {
        return Err(TxError::TooManyReleases);
    }
    if (m == 0) != (expected_n_releases == 0) {
        return Err(TxError::InvalidReleaseBatch);
    }
    let mut v = Vec::new();
    let mut covered = 0usize;
    for _ in 0..m {
        let b_cnt = c.u32()?;
        if b_cnt == 0 || b_cnt > crate::registry_w24::MAX_BRIDGE_PROOFS {
            return Err(TxError::InvalidReleaseBatch);
        }
        let plen = c.u32()? as usize;
        if plen > MAX_RELEASE_PROOF_BYTES {
            return Err(TxError::TooLong);
        }
        let proof_bytes = c.take(plen)?.to_vec();
        let vlen = c.u32()? as usize;
        if vlen > MAX_RELEASE_VK_BYTES {
            return Err(TxError::TooLong);
        }
        let vk_bytes = c.take(vlen)?.to_vec();
        let mut param_words = [crate::poseidon2_w24::ZERO12; 5];
        for pw in &mut param_words {
            *pw = c.word()?;
        }
        covered = covered.saturating_add(b_cnt as usize);
        v.push(WireBatchWitness { b_cnt, proof_bytes, vk_bytes, param_words });
    }
    if c.i != bytes.len() {
        return Err(TxError::Trailing);
    }
    if covered != expected_n_releases {
        return Err(TxError::InvalidReleaseBatch);
    }
    Ok(v)
}

// spec: def:releaseleaf
/// Payload leaf of one gross release: encoded record plus sha256 of the batch witness.
pub fn batch_release_leaf(release: &WireReleaseGross, witness: &WireBatchWitness) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    let wh: [u8; 32] = Sha256::digest(&serialize_batch_witness(witness)).into();
    let mut o = Vec::with_capacity(188);
    o.extend_from_slice(&word_to_bytes_12(&release.chain_id));
    o.extend_from_slice(&release.gross.to_le_bytes());
    o.extend_from_slice(&word_to_bytes_12(&release.dest));
    o.extend_from_slice(&word_to_bytes_12(&release.nf));
    o.extend_from_slice(&release.idx.to_le_bytes());
    o.extend_from_slice(&wh);
    o
}

impl UnplacedReleaseBatch {
    pub fn serialize(&self) -> Vec<u8> {
        let mut o = Vec::new();
        o.extend_from_slice(&(self.records.len() as u32).to_le_bytes());
        for r in &self.records {
            o.extend_from_slice(&word_to_bytes_12(&r.chain_id));
            o.extend_from_slice(&r.gross.to_le_bytes());
            o.extend_from_slice(&word_to_bytes_12(&r.dest));
            o.extend_from_slice(&word_to_bytes_12(&r.nf));
        }
        o.extend_from_slice(&(self.witness.proof_bytes.len() as u32).to_le_bytes());
        o.extend_from_slice(&self.witness.proof_bytes);
        o.extend_from_slice(&(self.witness.vk_bytes.len() as u32).to_le_bytes());
        o.extend_from_slice(&self.witness.vk_bytes);
        for pw in &self.witness.param_words {
            o.extend_from_slice(&word_to_bytes_12(pw));
        }
        o
    }

    pub fn deserialize(bytes: &[u8]) -> Result<Self, TxError> {
        let mut c = Cur { b: bytes, i: 0 };
        let b_cnt = c.u32()?;
        if b_cnt == 0 || b_cnt > crate::registry_w24::MAX_BRIDGE_PROOFS {
            return Err(TxError::TooManyReleases);
        }
        let mut records = Vec::new();
        for _ in 0..b_cnt {
            let chain_id = c.word()?;
            let gross = c.u64()?;
            if gross > crate::state_machine::MAX_RELEASE_AMOUNT {
                return Err(TxError::AmountOverflow);
            }
            let dest = c.word()?;
            let nf = c.word()?;
            records.push(UnplacedBurnRecord { chain_id, gross, dest, nf });
        }
        let plen = c.u32()? as usize;
        if plen > MAX_RELEASE_PROOF_BYTES {
            return Err(TxError::TooLong);
        }
        let proof_bytes = c.take(plen)?.to_vec();
        let vlen = c.u32()? as usize;
        if vlen > MAX_RELEASE_VK_BYTES {
            return Err(TxError::TooLong);
        }
        let vk_bytes = c.take(vlen)?.to_vec();
        let mut param_words = [crate::poseidon2_w24::ZERO12; 5];
        for pw in &mut param_words {
            *pw = c.word()?;
        }
        if c.i != bytes.len() {
            return Err(TxError::Trailing);
        }
        Ok(Self {
            records,
            witness: WireBatchWitness { b_cnt, proof_bytes, vk_bytes, param_words },
        })
    }

    pub fn batch_id(&self) -> [u8; 32] {
        use sha2::{Digest, Sha256};
        Sha256::digest(&self.serialize()).into()
    }
}

/// One attested bridge release: chain id, net amount, destination, nullifier and coin slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WireRelease {
    pub chain_id: Word12,
    pub net: u64,
    pub dest: Word12,
    pub nf: Word12,
    pub idx: u32,
}

/// Serializes the release section: a u32 count then each release.
pub fn serialize_releases(releases: &[WireRelease]) -> Vec<u8> {
    let mut o = Vec::new();
    o.extend_from_slice(&(releases.len() as u32).to_le_bytes());
    for r in releases {
        o.extend_from_slice(&word_to_bytes_12(&r.chain_id));
        o.extend_from_slice(&r.net.to_le_bytes());
        o.extend_from_slice(&word_to_bytes_12(&r.dest));
        o.extend_from_slice(&word_to_bytes_12(&r.nf));
        o.extend_from_slice(&r.idx.to_le_bytes());
    }
    o
}

/// Strict inverse of `serialize_releases`; rejects non-canonical Words and trailing bytes.
pub fn deserialize_releases(bytes: &[u8]) -> Result<Vec<WireRelease>, TxError> {
    let mut c = Cur { b: bytes, i: 0 };
    let v = parse_releases(&mut c)?;
    if c.i != bytes.len() { return Err(TxError::Trailing); }
    Ok(v)
}

fn parse_releases(c: &mut Cur) -> Result<Vec<WireRelease>, TxError> {
    let n = c.u32()? as usize;
    // spec: def:relayedextra
    if n > crate::registry_w24::MAX_BRIDGE_PROOFS as usize { return Err(TxError::TooManyReleases); }
    let mut v = Vec::new();
    for _ in 0..n {
        let chain_id = c.word()?;
        let net = c.u64()?;
        // Keeps net + F_FEE within the 32-bit amount domain; a larger gross would be accepted
        // natively but truncate in-circuit and become unprovable.
        if net > A_MAX - crate::state_machine::F_FEE { return Err(TxError::AmountOverflow); }
        let dest = c.word()?;
        let nf = c.word()?;
        let idx = c.u32()?;
        if idx as u64 >= crate::indexed_tree_w24::CAPACITY { return Err(TxError::IndexOutOfRange); }
        v.push(WireRelease { chain_id, net, dest, nf, idx });
    }
    Ok(v)
}

/// Opaque release authorization: wrapped proof bytes, verifying-key bytes and 5 param Words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireReleaseWitness {
    pub proof_bytes: Vec<u8>,
    pub vk_bytes: Vec<u8>,
    pub param_words: [Word12; 5],
}
/// Hard cap on a release proof's declared length (512 KiB, matching MAX_WRAP_PROOF_BYTES).
pub const MAX_RELEASE_PROOF_BYTES: usize = 1 << 19;
/// Hard cap on a release verifying key's declared length, checked before reading it.
pub const MAX_RELEASE_VK_BYTES: usize = 1 << 18;

/// Serializes the release witnesses: a u32 count then each witness.
pub fn serialize_release_witnesses(ws: &[WireReleaseWitness]) -> Vec<u8> {
    let mut o = Vec::new();
    o.extend_from_slice(&(ws.len() as u32).to_le_bytes());
    for w in ws {
        o.extend_from_slice(&(w.proof_bytes.len() as u32).to_le_bytes());
        o.extend_from_slice(&w.proof_bytes);
        o.extend_from_slice(&(w.vk_bytes.len() as u32).to_le_bytes());
        o.extend_from_slice(&w.vk_bytes);
        for pw in &w.param_words { o.extend_from_slice(&word_to_bytes_12(pw)); }
    }
    o
}
fn parse_release_witnesses(c: &mut Cur) -> Result<Vec<WireReleaseWitness>, TxError> {
    let n = c.u32()? as usize;
    if n > crate::registry_w24::MAX_BRIDGE_PROOFS as usize { return Err(TxError::TooManyReleases); }
    let mut v = Vec::new();
    for _ in 0..n {
        let proof_len = c.u32()? as usize;
        if proof_len > MAX_RELEASE_PROOF_BYTES { return Err(TxError::TooLong); }
        let proof_bytes = c.take(proof_len)?.to_vec();
        let vk_len = c.u32()? as usize;
        if vk_len > MAX_RELEASE_VK_BYTES { return Err(TxError::TooLong); }
        let vk_bytes = c.take(vk_len)?.to_vec();
        let mut param_words = [crate::poseidon2_w24::ZERO12; 5];
        for pw in param_words.iter_mut() { *pw = c.word()?; }
        v.push(WireReleaseWitness { proof_bytes, vk_bytes, param_words });
    }
    Ok(v)
}

pub fn serialize_producer_body_with_releases(coinbase: &[(u64, Word12)], txs: &[WireTx], releases: &[WireRelease]) -> Vec<u8> {
    serialize_producer_body_with_releases_v2(coinbase, &[], txs, releases)
}
pub fn serialize_producer_body_with_releases_v2(coinbase: &[(u64, Word12)], matured: &[u32], txs: &[WireTx], releases: &[WireRelease]) -> Vec<u8> {
    let mut o = serialize_producer_body_v2(coinbase, matured, txs);
    if !releases.is_empty() { o.extend_from_slice(&serialize_releases(releases)); }
    o
}

#[allow(clippy::type_complexity)]
pub fn deserialize_producer_body_with_releases(bytes: &[u8]) -> Option<(u64, Vec<(u64, Word12)>, Vec<WireTx>, Vec<WireRelease>)> {
    let (emission, coinbase, txs, releases, _w) = deserialize_producer_body_with_releases_and_witnesses(bytes)?;
    Some((emission, coinbase, txs, releases))
}

#[allow(clippy::type_complexity)]
pub fn deserialize_producer_body_with_releases_and_witnesses(bytes: &[u8]) -> Option<(u64, Vec<(u64, Word12)>, Vec<WireTx>, Vec<WireRelease>, Vec<WireReleaseWitness>)> {
    let (emission, coinbase, _matured, txs, releases, w) = deserialize_producer_body_with_releases_and_witnesses_v2(bytes)?;
    Some((emission, coinbase, txs, releases, w))
}
#[allow(clippy::type_complexity)]
pub fn deserialize_producer_body_with_releases_and_witnesses_v2(bytes: &[u8]) -> Option<(u64, Vec<(u64, Word12)>, Vec<u32>, Vec<WireTx>, Vec<WireRelease>, Vec<WireReleaseWitness>)> {
    let mut c = Cur { b: bytes, i: 0 };
    let emission = c.u64().ok()?;
    if emission > (crate::state_machine::MAXCB as u64) * A_MAX { return None; }
    let n_cb = c.u8().ok()? as usize;
    let mut coinbase = Vec::with_capacity(n_cb);
    for _ in 0..n_cb {
        let amount = c.u64().ok()?;
        if amount > A_MAX { return None; }
        coinbase.push((amount, c.word().ok()?));
    }
    if emission as u128 != coinbase.iter().map(|(a, _)| *a as u128).sum::<u128>() { return None; }
    let matured = parse_matured(&mut c).ok()?;
    let n_tx = c.u32().ok()? as usize;
    let mut txs = Vec::new();
    for _ in 0..n_tx { txs.push(parse_tx(&mut c).ok()?); }
    let releases = if c.i == bytes.len() {
        Vec::new()
    } else {
        let r = parse_releases(&mut c).ok()?;
        if r.is_empty() { return None; }
        r
    };
    let witnesses = if c.i == bytes.len() {
        Vec::new()
    } else {
        let w = parse_release_witnesses(&mut c).ok()?;
        if w.is_empty() { return None; }
        w
    };
    if witnesses.len() != releases.len() { return None; }
    if c.i != bytes.len() { return None; }
    Some((emission, coinbase, matured, txs, releases, witnesses))
}

pub fn serialize_producer_body_full(coinbase: &[(u64, Word12)], txs: &[WireTx], releases: &[WireRelease], witnesses: &[WireReleaseWitness]) -> Vec<u8> {
    serialize_producer_body_full_v2(coinbase, &[], txs, releases, witnesses)
}
pub fn serialize_producer_body_full_v2(coinbase: &[(u64, Word12)], matured: &[u32], txs: &[WireTx], releases: &[WireRelease], witnesses: &[WireReleaseWitness]) -> Vec<u8> {
    debug_assert_eq!(witnesses.len(), releases.len(), "release/witness count mismatch (must be 1:1)");
    let mut o = serialize_producer_body_with_releases_v2(coinbase, matured, txs, releases);
    if !witnesses.is_empty() { o.extend_from_slice(&serialize_release_witnesses(witnesses)); }
    o
}

/// Serializes a producer body with gross releases and batch witnesses.
pub fn serialize_producer_body_batch_v2(
    coinbase: &[(u64, Word12)],
    matured: &[u32],
    txs: &[WireTx],
    releases: &[WireReleaseGross],
    batches: &[WireBatchWitness],
) -> Vec<u8> {
    let covered: usize = batches.iter().map(|b| b.b_cnt as usize).sum();
    debug_assert_eq!(covered, releases.len(), "batch witness coverage must equal releases.len()");
    debug_assert_eq!(releases.is_empty(), batches.is_empty(), "releases and batch witnesses must agree on emptiness");
    let mut o = serialize_producer_body_v2(coinbase, matured, txs);
    if !releases.is_empty() {
        o.extend_from_slice(&serialize_releases_gross(releases));
        o.extend_from_slice(&serialize_batch_witnesses(batches));
    }
    o
}

/// Strict inverse of serialize_producer_body_batch_v2.
#[allow(clippy::type_complexity)]
pub fn deserialize_producer_body_batch_v2(
    bytes: &[u8],
) -> Option<(u64, Vec<(u64, Word12)>, Vec<u32>, Vec<WireTx>, Vec<WireReleaseGross>, Vec<WireBatchWitness>)> {
    let mut c = Cur { b: bytes, i: 0 };
    let emission = c.u64().ok()?;
    if emission > (crate::state_machine::MAXCB as u64) * A_MAX { return None; }
    let n_cb = c.u8().ok()? as usize;
    if n_cb == 0 || n_cb > crate::state_machine::MAXCB { return None; }
    let mut coinbase = Vec::with_capacity(n_cb);
    for _ in 0..n_cb {
        let amount = c.u64().ok()?;
        if amount > A_MAX { return None; }
        coinbase.push((amount, c.word().ok()?));
    }
    if emission as u128 != coinbase.iter().map(|(a, _)| *a as u128).sum::<u128>() { return None; }
    let matured = parse_matured(&mut c).ok()?;
    let n_tx = c.u32().ok()? as usize;
    let mut txs = Vec::new();
    for _ in 0..n_tx { txs.push(parse_tx(&mut c).ok()?); }
    if c.i == bytes.len() {
        return Some((emission, coinbase, matured, txs, Vec::new(), Vec::new()));
    }
    let n_rel = c.u32().ok()? as usize;
    if n_rel == 0 || n_rel > crate::registry_w24::MAX_BRIDGE_PROOFS as usize {
        return None;
    }
    let mut releases = Vec::new();
    for _ in 0..n_rel {
        let chain_id = c.word().ok()?;
        let gross = c.u64().ok()?;
        if gross > crate::state_machine::MAX_RELEASE_AMOUNT { return None; }
        let dest = c.word().ok()?;
        let nf = c.word().ok()?;
        let idx = c.u32().ok()?;
        if idx as u64 >= crate::indexed_tree_w24::CAPACITY { return None; }
        releases.push(WireReleaseGross { chain_id, gross, dest, nf, idx });
    }
    let batches = deserialize_batch_witnesses(&bytes[c.i..], n_rel).ok()?;
    Some((emission, coinbase, matured, txs, releases, batches))
}


/// The transaction's fee: sum of input amounts minus sum of output amounts.
pub fn fee_of(tx: &WireTx) -> Result<u64, TxError> {
    let sin: u128 = tx.inputs.iter().map(|i| i.amount as u128).sum();
    let mut sout: u128 = tx.outputs.iter().map(|o| o.amount as u128).sum();
    if let Some(l) = &tx.lock { sout += l.a_lock as u128; } // spec: def:bridgelock
    if sout > sin { return Err(TxError::FeeUnderflow); }
    Ok((sin - sout) as u64)
}

fn commitments<T, F: Fn(&T) -> (u64, Word12, Word12)>(c: &Consts24, items: &[T], f: F) -> Vec<Word12> {
    items.iter().map(|it| { let (a, o, s) = f(it); commitment_of_12(c, a, &o, &s) }).collect()
}

/// The signed digest of a transaction under a signing domain; independent of signatures.
pub fn dig(c: &Consts24, tx: &WireTx, domain: [u32; 4]) -> Result<Word12, TxError> {
    let c_in = commitments(c, &tx.inputs, |i: &WireInput| (i.amount, i.owner, i.salt));
    let n = tx.outputs.len();
    let mut c_out = Vec::with_capacity(n);
    for (j, o) in tx.outputs.iter().enumerate() {
        let floats = j + 1 == n;
        c_out.push(if floats { digest::change_word(c, &o.owner, &o.salt) }
                   else { commitment_of_12(c, o.amount, &o.owner, &o.salt) });
    }
    if let Some(p) = &tx.reg_params {
        // spec: def:digest, def:registry
        return Ok(digest::seed_register(c, &c_in, &c_out, tx.fee_max, tx.expiry_height, &p.chain_id(c), domain));
    }
    Ok(match &tx.lock {
        Some(l) => digest::seed_lock(c, &c_in, &c_out, tx.fee_max, tx.expiry_height, &l.mint_commitment(c), &l.chain_id, l.a_lock, domain),
        None => digest::seed(c, &c_in, &c_out, tx.fee_max, tx.expiry_height, domain),
    })
}

/// The leaf-effects batch: delete each input commitment, then insert each output commitment.
pub fn effects(c: &Consts24, tx: &WireTx) -> Vec<u8> {
    const TAG_INSERT: u8 = 0x00;
    const TAG_DELETE: u8 = 0x01;
    let n = tx.inputs.len() + tx.outputs.len();
    let mut o = Vec::with_capacity(4 + n * (1 + WORD_BYTES));
    o.extend_from_slice(&(n as u32).to_le_bytes());
    for i in &tx.inputs {
        o.push(TAG_DELETE);
        o.extend_from_slice(&word_to_bytes_12(&commitment_of_12(c, i.amount, &i.owner, &i.salt)));
    }
    for j in &tx.outputs {
        o.push(TAG_INSERT);
        o.extend_from_slice(&word_to_bytes_12(&commitment_of_12(c, j.amount, &j.owner, &j.salt)));
    }
    o
}


/// C ABI: tx bytes in, 48-byte `dig(tx)` out; returns 1 on success, negative on any error.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn specie_tx_digest(tx_bytes: *const u8, len: usize, network_id: u32, height: u64, out_dig: *mut u8) -> i32 {
    if out_dig.is_null() || (tx_bytes.is_null() && len != 0) { return -1; }
    let net = match crate::signing_domain::Network::from_id(network_id) { Some(n) => n, None => return -1 };
    let bytes = if len == 0 { &[][..] } else { unsafe { core::slice::from_raw_parts(tx_bytes, len) } };
    let tx = match deserialize(bytes) { Ok(t) => t, Err(_) => return -1 };
    let d = match dig(consts(), &tx, net.domain_limbs(height)) { Ok(d) => d, Err(_) => return -1 };
    let b = word_to_bytes_12(&d);
    unsafe { core::ptr::copy_nonoverlapping(b.as_ptr(), out_dig, WORD_BYTES) };
    1
}

/// Reference Word whose limb i is base + i, matching the node's KATs.
pub fn wd(base: u8) -> Word12 {
    let mut b = [0u8; WORD_BYTES];
    for i in 0..N2 { b[i * 4] = base.wrapping_add(i as u8); }
    word_from_bytes_12(&b)
}

/// Canonical 2-in/2-out worked-example transaction.
pub fn worked_example() -> WireTx {
    WireTx::v1(
        100,
        WORKED_EXAMPLE_EXPIRY,
        vec![
            WireInput { amount: 50_000, owner: wd(0x10), salt: wd(0x20), idx: 0, sig: vec![0x07; crate::state_machine::WIRE_SIG_LEN as usize] },
            WireInput { amount: 30_000, owner: wd(0x30), salt: wd(0x40), idx: 0, sig: vec![0x08; crate::state_machine::WIRE_SIG_LEN as usize] },
        ],
        vec![
            WireOutput { amount: 34_997, owner: wd(0x50), salt: wd(0x60), idx: 0 },
            WireOutput { amount: 45_000, owner: wd(0x70), salt: wd(0x80), idx: 0 },
        ],
    )
}

/// Worked example with 5 inputs and 3 outputs, beyond the old fixed digest shape.
pub fn worked_example_5in3out() -> WireTx {
    let inputs = (0..5u8)
        .map(|i| WireInput { amount: 30_000, owner: wd(i), salt: wd(64 + i), idx: 0, sig: vec![0x07; crate::state_machine::WIRE_SIG_LEN as usize] })
        .collect();
    let outputs = vec![
        WireOutput { amount: 40_000, owner: wd(128), salt: wd(192), idx: 0 },
        WireOutput { amount: 40_000, owner: wd(129), salt: wd(193), idx: 0 },
        WireOutput { amount: 69_900, owner: wd(130), salt: wd(194), idx: 0 },
    ];
    WireTx::v1(100, WORKED_EXAMPLE_EXPIRY, inputs, outputs)
}

/// Worked example at the maximum shape of 32 inputs and 32 outputs.
pub fn worked_example_32in32out() -> WireTx {
    let inputs = (0..32u8)
        .map(|i| WireInput { amount: 30_000, owner: wd(i), salt: wd(64 + i), idx: 0, sig: vec![0x07; crate::state_machine::WIRE_SIG_LEN as usize] })
        .collect();
    let mut outputs: Vec<WireOutput> = (0..31u8)
        .map(|j| WireOutput { amount: 25_000, owner: wd(128 + j), salt: wd(160 + j), idx: 0 })
        .collect();
    outputs.push(WireOutput { amount: 184_900, owner: wd(223), salt: wd(255), idx: 0 });
    WireTx::v1(100, WORKED_EXAMPLE_EXPIRY, inputs, outputs)
}

// spec: def:bridgelock
/// Canonical worked-example BRIDGE_LOCK (version 2) transaction.
pub fn worked_example_bridge_lock() -> WireTx {
    // spec: def:registry
    let chain_id = wd(0x01);
    WireTx::bridge_lock(
        100,
        WORKED_EXAMPLE_EXPIRY,
        vec![WireInput { amount: 60_000, owner: wd(0x10), salt: wd(0x20), idx: 0, sig: vec![0x07; crate::state_machine::WIRE_SIG_LEN as usize] }],
        vec![WireOutput { amount: 34_998, owner: wd(0x70), salt: wd(0x80), idx: 0 }],
        LockFields { chain_id, a_lock: 25_000, mint_selector: 7, dest: wd(0xA0), nonce: wd(0xB0) },
    )
}

/// Canonical worked-example BRIDGE_REGISTER (version 3) transaction.
pub fn worked_example_bridge_register() -> WireTx {
    let params = RegParams {
        burn_contract: wd(0xD0),
        anchor_genesis: wd(0xD8),
        recovery_rule: ZERO12,
        release_vk_commit: wd(0xE0),
        envelope_version: crate::bridge_verify::ENVELOPE_VERSION_V1,
        staleness_window: 1008,
    };
    WireTx::bridge_register(
        100,
        WORKED_EXAMPLE_EXPIRY,
        vec![WireInput { amount: 60_000, owner: wd(0x10), salt: wd(0x20), idx: 0, sig: vec![0x07; crate::state_machine::WIRE_SIG_LEN as usize] }],
        vec![WireOutput { amount: 59_900, owner: wd(0x70), salt: wd(0x80), idx: 0 }],
        params,
    )
}

pub fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }

#[cfg(test)]
mod v3_wire_tests {
    use super::*;

    #[test]
    fn try_serialize_rejects_inconsistent_version_payload() {
        let mut v2 = worked_example_bridge_lock();
        v2.lock = None;
        assert_eq!(v2.try_serialize(), Err(TxError::BridgeLockInvalidOutputs),
                   "v2 without lock fields must be an Err, not a panic");

        let mut v3 = worked_example_bridge_register();
        v3.reg_params = None;
        assert_eq!(v3.try_serialize(), Err(TxError::RegisterInvalidOutputs),
                   "v3 without reg_params must be an Err, not a panic");

        let ok = worked_example_bridge_lock();
        assert_eq!(ok.try_serialize().unwrap(), ok.serialize(),
                   "consistent tx: try_serialize == serialize");
    }

    #[test]
    fn v3_roundtrip_and_dig() {
        let c = consts();
        let tx = worked_example_bridge_register();
        let bytes = tx.serialize();
        let de = deserialize(&bytes).expect("v3 deserialize");
        assert_eq!(de, tx, "v3 wire round-trips");
        assert_eq!(de.version, TX_VERSION_V3);
        assert_eq!(
            bytes.len() as u64,
            crate::state_machine::vsize(3, tx.inputs.len(), tx.outputs.len()) + 4 * (tx.inputs.len() + tx.outputs.len()) as u64,
            "v3 serialized length == vsize (RegParams blob priced) + 4·(n_in+n_out) placement bytes"
        );
        assert!(
            crate::state_machine::vsize(3, 1, 1)
                == crate::state_machine::vsize(1, 1, 1) + crate::state_machine::WIRE_V3_EXTRA,
            "v3 costs exactly the RegParams blob more than v1 of the same shape"
        );
        let d0 = dig(c, &tx, crate::signing_domain::Network::Mainnet.domain_limbs(0)).expect("dig v3");
        let mut tx2 = tx.clone();
        tx2.reg_params.as_mut().unwrap().envelope_version = 2;
        assert_ne!(d0, dig(c, &tx2, crate::signing_domain::Network::Mainnet.domain_limbs(0)).expect("dig v3'"), "dig binds the registered params");
    }

    #[test]
    fn v3_rejects_wrong_output_count_and_version_isolation() {
        let mut bad = worked_example_bridge_register();
        bad.outputs.push(WireOutput { amount: 1, owner: wd(0x90), salt: wd(0x91), idx: 0 });
        assert_eq!(deserialize(&bad.serialize()), Err(TxError::RegisterInvalidOutputs));
        let mut zero = worked_example_bridge_register();
        zero.outputs.clear();
        assert_eq!(deserialize(&zero.serialize()), Err(TxError::RegisterInvalidOutputs), "0-out v3 register must be rejected");
        let mut v1 = worked_example().serialize();
        v1.extend_from_slice(&vec![0u8; crate::state_machine::WIRE_V3_EXTRA as usize]);
        assert!(matches!(deserialize(&v1), Err(TxError::NonCanonicalWord) | Err(TxError::Trailing) | Err(TxError::Short)));
    }
}

#[cfg(test)]
mod release_codec_tests {
    use super::*;
    use crate::poseidon2::F;
    use p3_field::AbstractField;

    fn w(seed: u32) -> Word12 {
        core::array::from_fn(|i| F::from_canonical_u32(seed.wrapping_mul(2654435761).wrapping_add(i as u32) % P))
    }

    #[test]
    fn release_section_roundtrips() {
        let rels = vec![WireRelease { chain_id: w(0x2718), net: 40_000, dest: w(0x700), nf: w(0x2000), idx: 0 }];
        let bytes = serialize_releases(&rels);
        assert_eq!(bytes.len(), 4 + (48 + 8 + 48 + 48 + 4));
        let back = deserialize_releases(&bytes).expect("release section round-trips");
        assert_eq!(back, rels);

        assert_eq!(deserialize_releases(&serialize_releases(&[])).unwrap(), Vec::<WireRelease>::new());

        let over_k: Vec<WireRelease> = (0..=crate::registry_w24::MAX_BRIDGE_PROOFS)
            .map(|i| WireRelease { chain_id: w(0x2718 + i), net: 40_000, dest: w(0x700 + i), nf: w(0x2000 + i), idx: 0 })
            .collect();
        assert_eq!(deserialize_releases(&serialize_releases(&over_k)), Err(TxError::TooManyReleases),
            "n_releases > K must reject at parse");

        let mut extra = bytes.clone();
        extra.push(0);
        assert!(deserialize_releases(&extra).is_err(), "trailing bytes must be rejected");

        let mut bad = serialize_releases(&[WireRelease { chain_id: w(1), net: 0, dest: w(2), nf: w(3), idx: 0 }]);
        bad[4 + 48..4 + 48 + 8].copy_from_slice(&((A_MAX + 1)).to_le_bytes());
        assert!(deserialize_releases(&bad).is_err(), "net > A_MAX must be rejected");
    }

    #[test]
    fn release_net_capped_so_gross_fits_amount_domain() {
        let f_fee = crate::state_machine::F_FEE;
        let rel = |net: u64| serialize_releases(&[WireRelease { chain_id: w(1), net, dest: w(2), nf: w(3), idx: 0 }]);
        assert!(deserialize_releases(&rel(A_MAX - f_fee)).is_ok(), "net = A_MAX − F_FEE (gross = A_MAX) must parse");
        assert_eq!(deserialize_releases(&rel(A_MAX - f_fee + 1)), Err(TxError::AmountOverflow),
            "net just past A_MAX − F_FEE (gross > A_MAX) must reject — gross would overflow the 2×16-bit debit domain");
        assert_eq!(deserialize_releases(&rel(A_MAX)), Err(TxError::AmountOverflow),
            "net = A_MAX (gross = 2^32+1) must reject — natively valid but unprovable");
    }

    #[test]
    fn producer_body_with_releases_roundtrips() {
        let coinbase = vec![(50u64, w(0xCB))];
        let txs = vec![WireTx::v1(100, 1_000_000, vec![], vec![])];
        let rels = vec![WireRelease { chain_id: w(0x2718), net: 40_000, dest: w(0x700), nf: w(0x2000), idx: 0 }];

        let wit = vec![WireReleaseWitness {
            proof_bytes: (0..64u32).map(|i| i as u8).collect(),
            vk_bytes: (0..32u32).map(|i| (i * 3) as u8).collect(),
            param_words: core::array::from_fn(|k| core::array::from_fn(|i| F::new((k * 12 + i) as u32))),
        }];
        let body = serialize_producer_body_full(&coinbase, &txs, &rels, &wit);
        let (em, cb, tx, rl, ws) = deserialize_producer_body_with_releases_and_witnesses(&body).expect("1:1 body round-trips");
        assert_eq!(em, 50);
        assert_eq!(cb, coinbase);
        assert_eq!(tx.len(), 1);
        assert_eq!(rl, rels);
        assert_eq!(ws, wit);
        let rel_only = serialize_producer_body_with_releases(&coinbase, &txs, &rels);
        assert!(deserialize_producer_body_with_releases_and_witnesses(&rel_only).is_none(),
            "releases with no witness section MUST reject");

        let plain = serialize_producer_body(&coinbase, &txs);
        let with_empty = serialize_producer_body_with_releases(&coinbase, &txs, &[]);
        assert_eq!(with_empty, plain, "empty releases must emit NO section (canonical, byte-identical to plain)");
        let mut degen = plain.clone();
        degen.extend_from_slice(&0u32.to_le_bytes());
        assert!(deserialize_producer_body_with_releases(&degen).is_none(), "explicit n_releases=0 must be rejected");
    }

    #[test]
    fn gross_release_and_unplaced_batch_codec_roundtrip_and_bounds() {
        let rels = vec![
            WireReleaseGross { chain_id: w(1), gross: 21_249, dest: w(2), nf: w(3), idx: 7 },
            WireReleaseGross { chain_id: w(1), gross: 21_250, dest: w(2), nf: w(4), idx: 8 },
        ];
        let enc = serialize_releases_gross(&rels);
        assert_eq!(enc.len(), 4 + 2 * 156);
        assert_eq!(deserialize_releases_gross(&enc).unwrap(), rels);

        let over = vec![WireReleaseGross { chain_id: w(1), gross: crate::state_machine::MAX_RELEASE_AMOUNT + 1, dest: w(2), nf: w(3), idx: 0 }];
        assert_eq!(deserialize_releases_gross(&serialize_releases_gross(&over)), Err(TxError::AmountOverflow));

        let mk_w = |b_cnt: u32| WireBatchWitness {
            b_cnt,
            proof_bytes: vec![0xAA; 16],
            vk_bytes: vec![0xBB; 8],
            param_words: [w(10), w(11), w(12), w(13), w(14)],
        };
        let ws = vec![mk_w(2)];
        assert_eq!(deserialize_batch_witnesses(&serialize_batch_witnesses(&ws), 2).unwrap(), ws);
        assert_eq!(deserialize_batch_witnesses(&serialize_batch_witnesses(&ws), 3), Err(TxError::InvalidReleaseBatch));
        let five = vec![mk_w(1), mk_w(1), mk_w(1), mk_w(1), mk_w(1)];
        assert_eq!(deserialize_batch_witnesses(&serialize_batch_witnesses(&five), 5), Err(TxError::TooManyReleases));
        assert_eq!(batch_release_leaf(&rels[0], &ws[0]).len(), 188);

        let b1 = UnplacedReleaseBatch {
            records: vec![UnplacedBurnRecord { chain_id: w(1), gross: 21_249, dest: w(2), nf: w(3) }],
            witness: mk_w(1),
        };
        let b2 = UnplacedReleaseBatch {
            records: vec![UnplacedBurnRecord { chain_id: w(1), gross: 21_250, dest: w(2), nf: w(3) }],
            witness: mk_w(1),
        };
        assert_eq!(UnplacedReleaseBatch::deserialize(&b1.serialize()).unwrap(), b1);
        assert_ne!(b1.batch_id(), b2.batch_id());
    }

    #[test]
    fn parse_tx_rejects_oversized_signature() {
        let mut tx = worked_example();
        tx.inputs[0].sig = vec![0x07; crate::state_machine::WIRE_SIG_LEN as usize];
        assert!(deserialize(&tx.serialize()).is_ok(), "WIRE_SIG_LEN signature must parse");

        tx.inputs[0].sig.push(0x07);
        assert_eq!(
            deserialize(&tx.serialize()),
            Err(TxError::TooLong),
            "sig_len > WIRE_SIG_LEN must reject"
        );
    }

    #[test]
    fn producer_body_v2_and_batch_v2_enforce_coinbase_count_and_emission_cap() {
        let zero_cb = serialize_producer_body_v2(&[], &[], &[]);
        assert!(deserialize_producer_body_v2(&zero_cb).is_none(), "n_cb == 0 must reject in v2");
        assert!(
            deserialize_producer_body_batch_v2(&zero_cb).is_none(),
            "n_cb == 0 must reject in batch_v2"
        );

        let three_cb = serialize_producer_body_v2(&[(1, w(1)), (1, w(2)), (1, w(3))], &[], &[]);
        assert!(
            deserialize_producer_body_v2(&three_cb).is_none(),
            "n_cb == MAXCB + 1 must reject in v2"
        );
        assert!(
            deserialize_producer_body_batch_v2(&three_cb).is_none(),
            "n_cb == MAXCB + 1 must reject in batch_v2"
        );

        let two_max = serialize_producer_body_v2(&[(A_MAX, w(1)), (A_MAX, w(2))], &[], &[]);
        let (em_v2, cb_v2, _, _) =
            deserialize_producer_body_v2(&two_max).expect("2 * A_MAX must parse in v2");
        assert_eq!(em_v2, 2 * A_MAX);
        assert_eq!(cb_v2.len(), 2);
        let (em_b2, cb_b2, _, _, _, _) =
            deserialize_producer_body_batch_v2(&two_max).expect("2 * A_MAX must parse in batch_v2");
        assert_eq!(em_b2, 2 * A_MAX);
        assert_eq!(cb_b2.len(), 2);
    }
}
