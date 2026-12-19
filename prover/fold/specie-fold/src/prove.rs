//! The reusable aggregate prove pipeline: a cached `FoldProver` plus `prove_step`.
//!
//! It produces what the verify side (`abi::specie_verify_aggregate` and
//! `encoding::{encode,decode}_aggregate`) consumes: a cyclic-IVC fold proof over the classed
//! (class-multiplexer) fold circuit, whose verifier key is the pinned consensus constant.
//! `FoldProver::new` builds the class set as `gen_fold_vk --full` does and keeps the per-class
//! sample proofs and the work wrap proof. `prove_step` assembles the cyclic witness (base or fold
//! step, block proof, class selection, work proof, header PoW words) and proves it. The FRI mode
//! selects the inner STARK config used before wrapping and so changes the wrap shapes and the VK:
//! 0 is production, 1 is the fast development mode.

/// Why a block build refused, recorded per thread so tests can assert the intended failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BuildRefusal {
    Reject { line: u32 },
    Transient { line: u32 },
    TraceUnsatisfied { row: usize, constraint: usize, residual: u32, site_file: &'static str, site_line: u32 },
    Panic { msg: String },
}
thread_local! {
    static LAST_REFUSAL: std::cell::RefCell<Option<BuildRefusal>> = const { std::cell::RefCell::new(None) };
}
fn record_refusal(r: BuildRefusal) { LAST_REFUSAL.with(|c| *c.borrow_mut() = Some(r)); }
/// Takes and clears the last recorded build refusal; tests assert on it instead of on None.
pub fn take_last_refusal() -> Option<BuildRefusal> { LAST_REFUSAL.with(|c| c.borrow_mut().take()) }

#[inline]
fn fold_reject_at(line: u32) {
    record_refusal(BuildRefusal::Reject { line });
    if std::env::var("FOLD_BUILD_WHY").is_ok() {
        eprintln!("FOLD_BUILD_WHY: block build REJECTED at prove.rs:{line}");
    }
}

#[inline]
fn fold_transient_at(line: u32) {
    record_refusal(BuildRefusal::Transient { line });
    if std::env::var("FOLD_BUILD_WHY").is_ok() {
        eprintln!("FOLD_BUILD_WHY: block build TRANSIENT prove error at prove.rs:{line}");
    }
}

use std::cell::RefCell;
use std::collections::HashMap;

use p3_koala_bear::KoalaBear;
use p3_uni_stark::prove_with_challenger as prove;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_data::{CircuitData, CommonCircuitData};
use plonky2::plonk::proof::ProofWithPublicInputs;
use plonky2::recursion::cyclic_recursion::check_cyclic_proof_verifier_data;
use plonky2::recursion::dummy_circuit::cyclic_base_proof;
use specie_prover::header::HEADER_LEN;
use specie_prover::indexed_tree_w24::BlockStateTree;
use specie_prover::poseidon2_w24::Word12;
use specie_prover::ring_w24::{CoinbaseRing, RING_DEPTH};

use crate::*;

const STATE_DEPTH: usize = crate::bundle::STATE_DEPTH;

/// A typed, recoverable failure of a fold step, mapped to ABI return codes by callers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProveError {
    ClassOutOfRange,
    BaseFoldMismatch,
    MissingGenesis,
    ProveFailed,
    ProveFailedTransient,
    BindingFailed,
    ParentTripleMismatch,
    StaleBridgeAgg,
    NetworkMismatch,
    BlockNetworkMismatch,
    UnpinnedGenesis,
}

/// Builds the ring24 slot-transition bundle for a block's coinbase commitments entering the ring.
pub fn ring_wrap_bundle(
    c: &specie_prover::poseidon2_w24::Consts24,
    ring: &CoinbaseRing,
    coinbase_leaves: &[Word12],
    height: u64,
) -> (MembershipBundle, Word12) {
    let slot = ring.slot_of(height);
    let leaf_old = ring.leaf(slot);
    let q = ring.root();
    let sibs = ring.path(slot);
    let bits = ring.key_bits(slot);
    let mut r2 = ring.clone();
    r2.push(slot, coinbase_leaves);
    let q_new = r2.root();
    let new_leaf = r2.leaf(slot);
    let bundle = make_ring24_bundle(c, &leaf_old, &new_leaf, &sibs, &bits, &q, &q_new, slot as u64);
    (bundle, q_new)
}

/// Genesis state root as 12 limbs and the genesis header id, for the base step.
pub type GenesisConstants<'a> = (&'a [KoalaBear], &'a [u8; 32]);

/// Sets the trace-time signing domain for one block build and restores it on every exit.
pub struct TraceDomainGuard([u32; 4]);
impl TraceDomainGuard {
    pub fn set(n: specie_prover::signing_domain::Network, height: u64) -> Self {
        let id = n.network_id();
        let f = specie_prover::air::block_tx24::fork_id_for_trace(id, height);
        Self(specie_prover::signing_domain::set_trace_signing_domain(
            [id & 0xFFFF, id >> 16, f & 0xFFFF, f >> 16],
        ))
    }
}
impl Drop for TraceDomainGuard {
    fn drop(&mut self) {
        specie_prover::signing_domain::set_trace_signing_domain(self.0);
    }
}

/// A cached fold prover: the classed fold circuit plus the producer's running state.
pub struct FoldProver {
    core: crate::fold_core::FoldCore,
    tree: BlockStateTree,
    ring: CoinbaseRing,
    matured_buf: Vec<Vec<(u64, Word12, Word12)>>,
    height: u64,
    poisoned: bool,
    last_aggregate: Option<Vec<u8>>,
    bridge_agg_proof: ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    reg: specie_prover::registry_w24::Registry,
    null: specie_prover::nullifier_w24::Nullifier,
    pending_bridge_agg: Option<ProofWithPublicInputs<KoalaBear, C, D, NHO>>,
    parent_triple: std::sync::Mutex<(u64, u64, u64)>,
    genesis_root: Word12,
}

pub struct TestSnapshot(SavedState);

struct SavedState {
    height: u64,
    tree: BlockStateTree,
    ring: CoinbaseRing,
    matured_buf: Vec<Vec<(u64, Word12, Word12)>>,
    reg: specie_prover::registry_w24::Registry,
    null: specie_prover::nullifier_w24::Nullifier,
    pending_bridge_agg: Option<ProofWithPublicInputs<KoalaBear, C, D, NHO>>,
    bridge_agg_proof: ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    parent_triple: (u64, u64, u64),
    last_aggregate: Option<Vec<u8>>,
}

#[cfg(feature = "fault-injection")]
pub mod fault_injection {
    use std::cell::Cell;
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub enum Fault {
        Off,
        ReturnNone,
        Panic,
    }
    thread_local!(static FAULT: Cell<Fault> = const { Cell::new(Fault::Off) });
    pub fn set_fault(f: Fault) {
        FAULT.with(|c| c.set(f));
    }
    pub(crate) fn take() -> Fault {
        FAULT.with(|c| c.get())
    }
}

/// The release proof, its verifier data and registration params carried in a producer body.
pub struct ReleaseWitness {
    pub burn_vo: plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
    pub burn_proof: ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    pub param_words: [Word12; 5],
}

impl ReleaseWitness {
    /// Serializes the witness to its payload wire form for placement in a block body.
    pub fn to_wire(&self) -> Option<specie_prover::tx_wire::WireReleaseWitness> {
        Some(specie_prover::tx_wire::WireReleaseWitness {
            proof_bytes: self.burn_proof.to_bytes(),
            vk_bytes: self.burn_vo.to_bytes().ok()?,
            param_words: self.param_words,
        })
    }

    pub fn to_batch_wire(&self, b_cnt: u32) -> Option<specie_prover::tx_wire::WireBatchWitness> {
        Some(specie_prover::tx_wire::WireBatchWitness {
            b_cnt,
            proof_bytes: self.burn_proof.to_bytes(),
            vk_bytes: self.burn_vo.to_bytes().ok()?,
            param_words: self.param_words,
        })
    }
}

/// Derives the witness bundle from raw held state without needing a full prover.
pub fn derive_witness_bundle(
    tree: &BlockStateTree,
    ring: &CoinbaseRing,
    matured_buf: &[Vec<(u64, Word12, Word12)>],
    segs: &[specie_prover::air::block_tx24::Seg],
    active: &[bool],
    h: u64,
) -> crate::bundle::WitnessBundle {
    use crate::bundle::{AuthPath, CoinbasePreimage, RingSlot, WitnessBundle};
    let c = specie_prover::poseidon2_w24::Consts24::frozen();

    let sw = specie_prover::air::block_tx24::s_witness_streams(&c, segs, tree.clone(), active);
    let s_paths = sw
        .iter()
        .map(|w| AuthPath { index: w.idx, leaf: w.rprev_leaf, siblings: w.rp_sibs.clone() })
        .collect();

    let ring_depth = ring.depth();
    let slot = (h as usize) % (1usize << ring_depth);
    let ring_slot = RingSlot { index: slot as u32, leaf_old: ring.leaf(slot), siblings: ring.path(slot) };

    let matured = matured_buf[slot]
        .iter()
        .map(|(amount, owner, salt)| CoinbasePreimage { amount: *amount, owner: *owner, salt: *salt })
        .collect();

    WitnessBundle { state_depth: STATE_DEPTH as u8, ring_depth: ring_depth as u8, s_paths, ring_slot, matured, bridge: Vec::new() }
}

pub(crate) struct ParsedBlock {
    pub(crate) emission: u64,
    pub(crate) coinbase: Vec<(u64, Word12)>,
    pub(crate) txs: Vec<specie_prover::tx_wire::WireTx>,
    pub(crate) releases: Vec<specie_prover::tx_wire::WireReleaseGross>,
    pub(crate) segs: Vec<specie_prover::air::block_tx24::Seg>,
    pub(crate) sigmas: Vec<[Word12; specie_prover::wots_w24::CHAINS]>,
    pub(crate) digits: Vec<[u32; specie_prover::wots_w24::CHAINS]>,
    pub(crate) kps: Vec<specie_prover::wots_w24::KpSeed>,
    pub(crate) auths: Vec<Vec<Word12>>,
    pub(crate) leaf_indices: Vec<u32>,
    pub(crate) kp_trees: Vec<specie_prover::xmss_w24::KpSeed>,
    pub(crate) n_real: usize,
    pub(crate) n_real_segs: usize,
    pub(crate) active: Vec<bool>,
    pub(crate) txfe: Vec<(u64, u64)>,
    pub(crate) slots: Vec<u32>,
}

pub(crate) struct TraceSlotsGuard(Option<Vec<u32>>);
impl TraceSlotsGuard {
    pub(crate) fn set(slots: Vec<u32>) -> Self { Self(specie_prover::air::block_tx24::set_trace_slots(Some(slots))) }
}
impl Drop for TraceSlotsGuard {
    fn drop(&mut self) { specie_prover::air::block_tx24::set_trace_slots(self.0.take()); }
}

/// Typed failure from `parse_block_body`, separating wire framing from duplicated consensus rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BodyParseError {
    WireDecode,
    RuleScreen(crate::fold_rc::RuleScreenSub),
}

#[allow(clippy::type_complexity)]
pub(crate) fn parse_block_body(
    c: &specie_prover::poseidon2_w24::Consts24,
    body: &[u8],
    h: u64,
    matured: &[(u64, Word12, Word12)],
    load_class: usize,
) -> Result<ParsedBlock, BodyParseError> {
    use crate::fold_rc::RuleScreenSub;
    use specie_prover::air::block_tx24::{Op, Seg};
    use specie_prover::digest_w24::message_digits;
    use specie_prover::hash::coinbase_salt_12;
    use specie_prover::tx_wire::dig;
    use specie_prover::wots_w24::{KpSeed, CHAINS};
    use specie_prover::xmss_sig;
        let (_coinbase_total, coinbase, matured_slots, txs, releases, batch_witnesses) =
            specie_prover::tx_wire::deserialize_producer_body_batch_v2(body)
                .ok_or(BodyParseError::WireDecode)?;
        let emission = specie_prover::state_machine::emission(h);
        // spec: rule:releaseheight
        if h <= specie_prover::state_machine::AGG_LAG && (!releases.is_empty() || !batch_witnesses.is_empty()) {
            fold_reject_at(line!());
            return Err(BodyParseError::RuleScreen(RuleScreenSub::ReleaseAtRampHeight));
        }

        let mut segs: Vec<Seg> = Vec::new();
        let mut slots: Vec<u32> = Vec::new();
        for (i, (amt, owner)) in coinbase.iter().enumerate() {
            segs.push(Seg {
                op: Op::CoinbaseInsert,
                amount: *amt,
                owner: *owner,
                salt: coinbase_salt_12(&c, h, i as u64),
            });
            slots.push(0);
        }
        if matured_slots.len() != matured.len() {
            fold_reject_at(line!());
            return Err(BodyParseError::RuleScreen(RuleScreenSub::MaturedCountMismatch));
        }
        // spec: def:execroot
        for ((amt, owner, salt), slot) in matured.iter().zip(&matured_slots) {
            segs.push(Seg { op: Op::MaturedCoinbaseInsert, amount: *amt, owner: *owner, salt: *salt });
            slots.push(*slot);
        }
        let mut sigmas: Vec<[Word12; CHAINS]> = Vec::new();
        let mut digits: Vec<[u32; CHAINS]> = Vec::new();
        let mut kps: Vec<KpSeed> = Vec::new();
        let mut auths: Vec<Vec<Word12>> = Vec::new();
        let mut leaf_indices: Vec<u32> = Vec::new();
        let mut kp_trees: Vec<specie_prover::xmss_w24::KpSeed> = Vec::new();
        for tx in &txs {
            let d = dig(&c, tx, specie_prover::signing_domain::trace_signing_domain())
                .map_err(|_| {
                    fold_reject_at(line!());
                    BodyParseError::RuleScreen(RuleScreenSub::TxDigestFailed)
                })?;
            let md = message_digits(&c, &d);
            let del_op = if tx.lock.is_some() { Op::InputDeleteLock } else { Op::InputDelete };
            for inp in &tx.inputs {
                segs.push(Seg { op: del_op, amount: inp.amount, owner: inp.owner, salt: inp.salt });
                slots.push(inp.idx);
            }
            for out in &tx.outputs {
                segs.push(Seg { op: Op::OutputInsert, amount: out.amount, owner: out.owner, salt: out.salt });
                slots.push(out.idx);
            }
            if let Some(lk) = &tx.lock {
                segs.push(Seg { op: Op::BridgeLock, amount: lk.a_lock, owner: lk.mint_commitment(&c), salt: lk.chain_id });
                slots.push(0);
            }
            if let Some(rp) = &tx.reg_params {
                segs.push(Seg { op: Op::BridgeRegister, amount: 0, owner: rp.chain_id(&c), salt: specie_prover::poseidon2_w24::ZERO12 });
                slots.push(0);
            }
            for inp in &tx.inputs {
                let sig = xmss_sig::deserialize(&inp.sig).ok_or_else(|| {
                    fold_reject_at(line!());
                    BodyParseError::RuleScreen(RuleScreenSub::SignatureInvalid)
                })?;
                if !xmss_sig::verify(&c, &inp.owner, &d, &sig) {
                    if std::env::var("FOLD_BUILD_WHY").is_ok() {
                        eprintln!("FOLD_BUILD_WHY: sig verify FAILED  domain={:?} amount={} owner[0]={:?} dig[0..3]={:?}",
                            specie_prover::signing_domain::trace_signing_domain(),
                            inp.amount, inp.owner[0], &d[..3]);
                    }
                    fold_reject_at(line!());
                    return Err(BodyParseError::RuleScreen(RuleScreenSub::SignatureInvalid));
                }
                sigmas.push(sig.wots.sigma);
                kps.push(sig.wots.kp);
                digits.push(md);
                auths.push(sig.auth);
                leaf_indices.push(sig.leaf_index);
                kp_trees.push(sig.kp_tree);
            }
        }
        for r in &releases {
            segs.push(Seg::bridge_release(&c, r.nf, r.gross, h, r.dest));
            slots.push(r.idx);
        }
        debug_assert_eq!(slots.len(), segs.len(), "one recorded slot per real seg");

        let n_real = sigmas.len();
        let n_real_segs = segs.len();
        let Some(max_segs) = load_class.checked_mul(8).and_then(|x| x.checked_sub(1)) else {
            fold_reject_at(line!());
            return Err(BodyParseError::RuleScreen(RuleScreenSub::CapacityClassExceeded));
        };
        if n_real > load_class || n_real_segs > max_segs {
            fold_reject_at(line!());
            return Err(BodyParseError::RuleScreen(RuleScreenSub::CapacityClassExceeded));
        }
        {
            use specie_prover::poseidon2::F;
            use specie_prover::poseidon2_w24::ZERO12;
            use specie_prover::wots_w24::{keygen, sign, KP, L};
            let pad_key = keygen(&c, core::array::from_fn(|i| { let mut w = ZERO12; w[0] = F::new(i as u32 + 1); w }), [F::new(1); KP]);
            let mut pad_digits = [0u32; CHAINS];
            let cs = 128u64 * (L as u64);
            for j in 0..5 { pad_digits[128 + j] = ((cs / 4u64.pow(j as u32)) % 4) as u32; }
            let pad_sigma = sign(&c, &pad_key, &pad_digits).sigma;
            for _ in n_real..load_class {
                sigmas.push(pad_sigma);
                digits.push(pad_digits);
                kps.push(pad_key.kp);
            }
            let mut padc = 0u32;
            let po = |padc: u32, t: u32| -> Word12 { core::array::from_fn(|i| F::new(padc.wrapping_mul(37).wrapping_add(i as u32).wrapping_add(t))) };
            while segs.len() + 2 <= max_segs {
                segs.push(Seg { op: Op::InputDelete, amount: 0, owner: po(padc, 1), salt: po(padc, 2) });
                segs.push(Seg { op: Op::OutputInsert, amount: 0, owner: po(padc, 3), salt: po(padc, 4) });
                padc = padc.wrapping_add(1);
            }
            if segs.len() < max_segs {
                segs.push(Seg { op: Op::InputDelete, amount: 0, owner: po(padc, 1), salt: po(padc, 2) });
            }
        }
        let active: Vec<bool> = (0..segs.len()).map(|si| si < n_real_segs).collect();

        let txfe: Vec<(u64, u64)> = txs.iter().map(|tx| (tx.fee_max, tx.expiry_height)).collect();
    slots.resize(segs.len(), 0);
    Ok(ParsedBlock {
        emission, coinbase, txs, releases, segs, sigmas, digits, kps, auths, leaf_indices, kp_trees,
        n_real, n_real_segs, active, txfe, slots,
    })
}

/// Reference producer placement over an entering state, usable without baking a prover.
pub fn place_body_against(
    tree: &BlockStateTree,
    matured: &[(u64, Word12, Word12)],
    h: u64,
    body: &[u8],
    load_class: usize,
) -> Option<Vec<u8>> {
    use specie_prover::air::block_tx24::policy_slots;
    use specie_prover::hash::commitment_of_12;
    use specie_prover::tx_wire::{deserialize_producer_body_batch_v2, serialize_producer_body_batch_v2};
    let c = specie_prover::poseidon2_w24::Consts24::frozen();
    let (_emission, coinbase, _unplaced_matured, mut txs, mut releases, witnesses) =
        deserialize_producer_body_batch_v2(body)?;
    for tx in &txs {
        for inp in &tx.inputs {
            if !tree.contains(&commitment_of_12(&c, inp.amount, &inp.owner, &inp.salt)) {
                fold_reject_at(line!());
                return None;
            }
        }
    }
    let pre = serialize_producer_body_batch_v2(&coinbase, &vec![0u32; matured.len()], &txs, &releases, &witnesses);
    let parsed = parse_block_body(&c, &pre, h, matured, load_class).ok()?;
    let slots = policy_slots(&c, &parsed.segs, tree, &parsed.active);
    let mut si = coinbase.len();
    let matured_slots: Vec<u32> = (0..matured.len()).map(|k| slots[si + k]).collect();
    si += matured.len();
    for tx in txs.iter_mut() {
        for inp in tx.inputs.iter_mut() { inp.idx = slots[si]; si += 1; }
        for out in tx.outputs.iter_mut() { out.idx = slots[si]; si += 1; }
        if tx.lock.is_some() { si += 1; }
        if tx.reg_params.is_some() { si += 1; }
    }
    for r in releases.iter_mut() { r.idx = slots[si]; si += 1; }
    debug_assert_eq!(si, parsed.n_real_segs, "the walk covers exactly the real segs");
    Some(serialize_producer_body_batch_v2(&coinbase, &matured_slots, &txs, &releases, &witnesses))
}

impl FoldProver {
    /// Builds the fold circuit at the mainnet ring depth; mode 0 is production FRI, 1 is development.
    pub fn new(fri_mode: u32) -> Self {
        Self::new_with_ring_depth(fri_mode, RING_DEPTH)
    }

    /// Builds the fold circuit at an explicit ring depth; each depth bakes its own fold VK.
    pub fn new_with_ring_depth(fri_mode: u32, ring_depth: usize) -> Self {
        let (core, identity_bridge_agg) = crate::fold_core::FoldCore::new(fri_mode, ring_depth);

        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        let tree = BlockStateTree::new(c.clone(), STATE_DEPTH);
        let ring = CoinbaseRing::new_with_depth(c, ring_depth);
        let matured_buf = vec![Vec::new(); 1 << ring_depth];
        let reg = specie_prover::registry_w24::Registry::seeded();
        let null = specie_prover::nullifier_w24::Nullifier::seeded();
        let genesis_root = core.state_genesis;
        Self { core, tree, ring, matured_buf, height: 0, poisoned: false, last_aggregate: None,
            bridge_agg_proof: identity_bridge_agg, reg, null, pending_bridge_agg: None,
            parent_triple: std::sync::Mutex::new((specie_prover::state_machine::BASE_FEE_GENESIS, 0, 0)), genesis_root }
    }

    /// Declares the network whose blocks this prover builds; set before the first block build.
    pub fn set_network(&mut self, n: specie_prover::signing_domain::Network) {
        self.core.network_id = n.network_id();
    }
    /// The network this prover builds blocks for.
    pub fn network(&self) -> specie_prover::signing_domain::Network {
        specie_prover::signing_domain::Network::from_id(self.core.network_id)
            .expect("the core's network_id is always a designated network")
    }

    /// The fold circuit's common data, for decode and shape checks.
    pub fn common(&self) -> &CommonCircuitData<KoalaBear, D, NHO> {
        &self.core.cyc.common
    }

    /// The pinned verifier-key bytes that `specie_verify_aggregate` consumes.
    pub fn vk_bytes(&self) -> Vec<u8> {
        fold_verifier_bytes(&self.core.cyc)
    }

    /// Verifies a fold proof under this circuit.
    pub fn verify(&self, proof: ProofWithPublicInputs<KoalaBear, C, D, NHO>) -> bool {
        self.core.cyc.verify(proof).is_ok()
    }

    /// Decodes a SAGG-encoded aggregate against this circuit's common data.
    pub fn decode_aggregate(
        &self,
        bytes: &[u8],
    ) -> Result<ProofWithPublicInputs<KoalaBear, C, D, NHO>, AggDecodeError> {
        decode_aggregate(bytes, &self.core.cyc.common)
    }

    /// Proves one fold step: base (prev is None) or fold onto the previous aggregate.
    pub fn prove_step(
        &self,
        prev: Option<&ProofWithPublicInputs<KoalaBear, C, D, NHO>>,
        block_wrap_proof: &ProofWithPublicInputs<KoalaBear, C, D, NHO>,
        ring_wrap_proof: &ProofWithPublicInputs<KoalaBear, C, D, NHO>,
        header_pow_words: &[[KoalaBear; 12]],
        class_index: usize,
        genesis: Option<GenesisConstants<'_>>,
    ) -> Result<ProofWithPublicInputs<KoalaBear, C, D, NHO>, ProveError> {
        use p3_field::PrimeField32;
        let expected = self.core.tgts.ring.statement.len();
        let statement = ring_wrap_proof.public_inputs.get(..expected).ok_or(ProveError::ProveFailed)?;
        let slot = statement[expected - 1].as_canonical_u32() as usize;
        if slot >= self.ring.slots() {
            return Err(ProveError::ProveFailed);
        }
        self.prove_step_with_ring_path(prev, block_wrap_proof, statement, &self.ring.path(slot),
            header_pow_words, class_index, genesis)
    }

    pub fn prove_step_with_ring_path(
        &self,
        prev: Option<&ProofWithPublicInputs<KoalaBear, C, D, NHO>>,
        block_wrap_proof: &ProofWithPublicInputs<KoalaBear, C, D, NHO>,
        statement: &[KoalaBear],
        ring_path: &[Word12],
        header_pow_words: &[[KoalaBear; 12]],
        class_index: usize,
        genesis: Option<GenesisConstants<'_>>,
    ) -> Result<ProofWithPublicInputs<KoalaBear, C, D, NHO>, ProveError> {
        use p3_field::PrimeField32;
        let expected = self.core.tgts.ring.statement.len();
        if statement.len() != expected || ring_path.len() != self.ring.depth()
            || statement[expected - 1].as_canonical_u32() as usize >= self.ring.slots() {
            return Err(ProveError::ProveFailed);
        }
        let slot = statement[expected - 1].as_canonical_u32() as u64;
        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        let words = statement[..expected - 1].chunks_exact(12);
        for (leaf, root) in words.clone().take(2).zip(words.skip(2)) {
            let leaf: &Word12 = leaf.try_into().expect("a full word");
            if specie_prover::air::block_tx24::root_from_path(&c, leaf, ring_path, slot) != root {
                return Err(ProveError::ProveFailed);
            }
        }
        let bridge_agg = self.pending_bridge_agg.as_ref().unwrap_or(&self.bridge_agg_proof);
        let proof = self.core.prove_step(
            prev, block_wrap_proof, statement, ring_path, header_pow_words,
            class_index, genesis, bridge_agg, None,
        )?;
        *self.parent_triple.lock().unwrap() = crate::fold_core::parent_triple_of_agg(&proof);
        Ok(proof)
    }


    /// The producer's tip height; the next block built is height + 1.
    pub fn height(&self) -> u64 {
        self.height
    }

    /// The running state tree's current root at the producer tip.
    pub fn tree_root(&self) -> Word12 {
        self.tree.root()
    }

    /// Seeds the running tree with genesis coins and returns the genesis state root.
    pub fn seed_genesis(&mut self, commitments: &[Word12]) -> Word12 {
        for &cm in commitments {
            self.tree.insert(cm);
        }
        self.tree.commit_block();
        let root = self.tree.root();
        self.genesis_root = root;
        root
    }

    /// The current coinbase-ring root, peer of the state root.
    pub fn ring_root(&self) -> Word12 {
        self.ring.root()
    }


    /// Derives the witness bundle for a block from the adapter's held trees.
    pub fn derive_bundle(
        &self,
        segs: &[specie_prover::air::block_tx24::Seg],
        active: &[bool],
        h: u64,
    ) -> crate::bundle::WitnessBundle {
        derive_witness_bundle(&self.tree, &self.ring, &self.matured_buf, segs, active, h)
    }

    /// Derives the witness bundle directly from a producer body.
    pub fn derive_bundle_from_body(&self, body: &[u8], h: u64, load_class: usize) -> Option<crate::bundle::WitnessBundle> {
        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        let mat_slot = self.ring.slot_of(h);
        let ParsedBlock { segs, active, txs, releases, slots, .. } = parse_block_body(&c, body, h, &self.matured_buf[mat_slot], load_class).ok()?;
        specie_prover::air::block_tx24::check_placement(&c, &segs, &self.tree, &active, &slots).ok()?;
        let _slots_guard = TraceSlotsGuard::set(slots);
        let mut bundle = derive_witness_bundle(&self.tree, &self.ring, &self.matured_buf, &segs, &active, h);
        bundle.bridge = self.derive_bridge_witness(&c, &txs, &releases)?;
        Some(bundle)
    }

    fn derive_bridge_witness(
        &self,
        c: &specie_prover::poseidon2_w24::Consts24,
        txs: &[specie_prover::tx_wire::WireTx],
        releases: &[specie_prover::tx_wire::WireReleaseGross],
    ) -> Option<Vec<crate::bundle::BridgeWitness>> {
        use crate::bundle::{BridgeWitness, NullPath, NullSplice, RegEntry, RegPath, RegSplice};
        use specie_prover::nullifier_w24::{nf_key, Leaf};
        use specie_prover::registry_w24::Entry;

        let wire = |e: &Entry| RegEntry {
            chain_id: e.chain_id, anchor_state: e.anchor_state, mono: e.mono,
            balance: e.balance, next_index: e.next_index, next_value: e.next_value,
        };

        let mut reg = self.reg.clone();
        let mut null = self.null.clone();
        let mut out = Vec::new();

        for tx in txs {
            if let Some(lk) = &tx.lock {
                let idx = reg.index_of(&lk.chain_id)?;
                let entry_old = reg.leaves[&idx].clone();
                let siblings = reg.path(c, idx);
                out.push(BridgeWitness::Lock(RegPath { index: idx, entry: wire(&entry_old), siblings }));
                reg.credit(&lk.chain_id, lk.a_lock).ok()?;
            } else if let Some(rp) = &tx.reg_params {
                let chain_id = rp.chain_id(c);
                if reg.contains(&chain_id) { fold_reject_at(line!()); return None; }
                let low_idx = reg.low_leaf(&chain_id);
                let low = reg.leaves[&low_idx].clone();
                let path_low = reg.path(c, low_idx);
                let new_idx = reg.h;
                let mut low_spliced = low.clone();
                low_spliced.next_index = new_idx;
                low_spliced.next_value = chain_id;
                reg.leaves.insert(low_idx, low_spliced);
                let path_h = reg.path(c, new_idx);
                let prev_idx = new_idx.checked_sub(1)?;
                let prev = crate::bundle::reg_slot_opening(c, &reg, prev_idx);
                reg.leaves.insert(new_idx, Entry {
                    chain_id,
                    anchor_state: rp.anchor_genesis,
                    mono: 0,
                    balance: 0,
                    next_index: low.next_index,
                    next_value: low.next_value,
                });
                reg.h += 1;
                out.push(BridgeWitness::Register(RegSplice {
                    low: RegPath { index: low_idx, entry: wire(&low), siblings: path_low },
                    new_index: new_idx,
                    new_siblings: path_h,
                    prev,
                }));
            }
        }

        for rel in releases {
            let idx = reg.index_of(&rel.chain_id)?;
            let entry_old = reg.leaves[&idx].clone();
            if entry_old.balance < rel.gross { fold_reject_at(line!()); return None; }
            let reg_sibs = reg.path(c, idx);
            let reg_path = RegPath { index: idx, entry: wire(&entry_old), siblings: reg_sibs };
            reg.debit(&rel.chain_id, rel.gross).ok()?;

            let v = nf_key(c, &rel.chain_id, &rel.nf);
            if null.contains_key(&v) { fold_reject_at(line!()); return None; }
            let low_idx = null.low_leaf(&v);
            let low = null.leaves[&low_idx].clone();
            let path_low = null.path(c, low_idx);
            let new_idx = null.h;
            let low_spliced = Leaf { v: low.v, next_index: new_idx, next_value: v };
            null.leaves.insert(low_idx, low_spliced);
            let path_h = null.path(c, new_idx);
            let prev_idx = new_idx.checked_sub(1)?;
            let prev = crate::bundle::null_slot_opening(c, &null, prev_idx);
            null.leaves.insert(new_idx, Leaf { v, next_index: low.next_index, next_value: low.next_value });
            null.h += 1;
            let null_splice = NullSplice {
                low: NullPath {
                    low_index: low_idx,
                    low_key: low.v,
                    low_next_value: low.next_value,
                    low_next_index: low.next_index,
                    siblings: path_low,
                },
                new_index: new_idx,
                new_siblings: path_h,
                prev,
            };
            out.push(BridgeWitness::Release { reg: reg_path, null: null_splice });
        }

        Some(out)
    }

    /// Node-fed fold entry: proves one block from a supplied previous aggregate, with no held tree.
    pub fn fold_stateless(
        &self,
        prev_agg: Option<&ProofWithPublicInputs<KoalaBear, C, D, NHO>>,
        header: &[u8; HEADER_LEN],
        body: &[u8],
        bundle: &crate::bundle::WitnessBundle,
        load_class: usize,
    ) -> Result<ProofWithPublicInputs<KoalaBear, C, D, NHO>, crate::fold_rc::FoldFailReason> {
        let r_genesis = if prev_agg.is_none() { Some(self.genesis_root) } else { None };
        self.core.fold(prev_agg, header, body, bundle, load_class, r_genesis)
    }

    /// The running bridge registry root.
    pub fn reg_root(&self) -> Word12 {
        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        self.reg.root(&c)
    }
    /// The running bridge nullifier root.
    pub fn null_root(&self) -> Word12 {
        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        self.null.root(&c)
    }

    #[cfg(feature = "fault-injection")]
    pub fn bridge_agg_fingerprint(&self) -> (Option<Vec<KoalaBear>>, Vec<KoalaBear>) {
        (
            self.pending_bridge_agg.as_ref().map(|p| p.public_inputs.clone()),
            self.bridge_agg_proof.public_inputs.clone(),
        )
    }

    /// Read-only view of the producer's bridge registry.
    pub fn registry(&self) -> &specie_prover::registry_w24::Registry {
        &self.reg
    }
    /// Read-only view of the producer's bridge nullifier set.
    pub fn nullifier(&self) -> &specie_prover::nullifier_w24::Nullifier {
        &self.null
    }

    /// The cached frozen-envelope burn circuit data that release proofs are verified against.
    pub fn burn_common(&self) -> &plonky2::plonk::circuit_data::CommonCircuitData<KoalaBear, D, NHO> {
        &self.core.burn_common
    }

    /// Whether a commitment is live in the producer's state tree.
    pub fn tree_contains(&self, commitment: &Word12) -> bool {
        self.tree.contains(commitment)
    }

    /// Pre-seeds a ring slot with pending coinbase preimages so a later block matures them.
    pub fn seed_ring_slot(&mut self, slot: usize, coinbases: &[(u64, Word12, Word12)]) {
        use specie_prover::hash::commitment_of_12;
        use specie_prover::poseidon2_w24::Consts24;
        let c = Consts24::frozen();
        let leaves: Vec<Word12> = coinbases.iter().map(|(a, o, s)| commitment_of_12(&c, *a, o, s)).collect();
        self.ring.push(slot, &leaves);
        self.matured_buf[slot] = coinbases.to_vec();
    }

    pub fn tree_leaf_at_for_test(&self, slot: u64) -> Word12 { self.tree.leaf_at(slot) }
    pub fn snapshot_for_test(&self) -> TestSnapshot { TestSnapshot(self.save_state()) }
    pub fn restore_for_test(&mut self, s: TestSnapshot) { self.restore_state(s.0) }
    #[cfg(feature = "test-seams")]
    pub fn forge_matured_buf_for_test(&mut self, slot: usize, coinbases: &[(u64, Word12, Word12)]) { self.matured_buf[slot] = coinbases.to_vec(); }

    fn save_state(&self) -> SavedState {
        SavedState {
            height: self.height,
            tree: self.tree.clone(),
            ring: self.ring.clone(),
            matured_buf: self.matured_buf.clone(),
            reg: self.reg.clone(),
            null: self.null.clone(),
            pending_bridge_agg: self.pending_bridge_agg.clone(),
            bridge_agg_proof: self.bridge_agg_proof.clone(),
            parent_triple: *self.parent_triple.lock().unwrap(),
            last_aggregate: self.last_aggregate.clone(),
        }
    }

    fn restore_state(&mut self, s: SavedState) {
        self.height = s.height;
        self.tree = s.tree;
        self.ring = s.ring;
        self.matured_buf = s.matured_buf;
        self.reg = s.reg;
        self.null = s.null;
        self.pending_bridge_agg = s.pending_bridge_agg;
        self.bridge_agg_proof = s.bridge_agg_proof;
        *self.parent_triple.lock().unwrap() = s.parent_triple;
        self.last_aggregate = s.last_aggregate;
    }

    // spec: def:placement
    /// Reference producer placement: fills a body's slot fields against the held state.
    pub fn place_body(&self, body: &[u8], load_class: usize) -> Option<Vec<u8>> {
        let h = self.height + 1;
        place_body_against(&self.tree, &self.matured_buf[self.ring.slot_of(h)], h, body, load_class)
    }

    /// Wraps the block proof for a producer body and advances the running tree by one block.
    pub fn build_block_from_body(
        &mut self,
        header: &[u8; HEADER_LEN],
        body: &[u8],
        load_class: usize,
    ) -> Option<(ProofWithPublicInputs<KoalaBear, C, D, NHO>, ProofWithPublicInputs<KoalaBear, C, D, NHO>)> {
        let _dom = TraceDomainGuard::set(self.network(), self.height + 1);
        // spec: def:payload
        let (_em, _cb, _mat, body_txs, releases, wire_batches) = match specie_prover::tx_wire::deserialize_producer_body_batch_v2(body) {
            Some(x) => x,
            None => { fold_reject_at(line!()); return None }
        };
        let common = &self.core.burn_common;
        let mut witnesses: Vec<(u32, ReleaseWitness)> = Vec::new();
        if self.height + 1 <= specie_prover::state_machine::AGG_LAG {
            if !releases.is_empty() || !wire_batches.is_empty() {
                fold_reject_at(line!());
                return None;
            }
        } else {
            if wire_batches.len() > specie_prover::air::bridge_block24::MAX_BATCHES {
                fold_reject_at(line!());
                return None;
            }
            for wb in &wire_batches {
                let rw = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let burn_vo = crate::vk::decode_verifier_only_canonical(&wb.vk_bytes)?;
                    let burn_proof = crate::encoding::decode_proof_canonical(&wb.proof_bytes, common)?;
                    Some(ReleaseWitness { burn_vo, burn_proof, param_words: wb.param_words })
                })).ok().flatten()?;
                if !crate::vk::verify_proof_against_vo(&rw.burn_vo, &rw.burn_proof, common) {
                    fold_reject_at(line!());
                    return None;
                }
                witnesses.push((wb.b_cnt, rw));
            }
            let c = specie_prover::poseidon2_w24::Consts24::frozen();
            let mut cursor = 0usize;
            for wb in &wire_batches {
                let end = cursor + wb.b_cnt as usize;
                let Some(slice) = releases.get(cursor..end) else {
                    fold_reject_at(line!());
                    return None;
                };
                cursor = end;
                let cid = slice[0].chain_id;
                let Some(anchor_state) = self.reg.anchor(&cid).map(|(a, _)| a).or_else(|| {
                    body_txs.iter().find_map(|t| {
                        t.reg_params
                            .as_ref()
                            .filter(|rp| rp.chain_id(&c) == cid)
                            .map(|rp| rp.anchor_genesis)
                    })
                }) else {
                    fold_reject_at(line!());
                    return None;
                };
                if crate::screen::accept_batch_release_self_cert(
                    &c,
                    common,
                    self.network(),
                    self.height + 1,
                    slice,
                    wb,
                    &anchor_state,
                ) != crate::screen::ReleaseScreenVerdict::Foldable
                {
                    fold_reject_at(line!());
                    return None;
                }
            }
        }
        self.build_block_from_body_with_batch_witnesses(header, body, load_class, &witnesses)
    }

    pub fn build_block_from_body_with_batch_witnesses(
        &mut self,
        header: &[u8; HEADER_LEN],
        body: &[u8],
        load_class: usize,
        batch_witnesses: &[(u32, ReleaseWitness)],
    ) -> Option<(ProofWithPublicInputs<KoalaBear, C, D, NHO>, ProofWithPublicInputs<KoalaBear, C, D, NHO>)> {
        if !SIG_CLASSES.contains(&load_class) {
            fold_reject_at(line!());
            return None;
        }
        let _dom = TraceDomainGuard::set(self.network(), self.height + 1);
        let saved = self.save_state();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            self.try_build_block_with_batch_witnesses(header, body, load_class, batch_witnesses)
        }));
        match result {
            Ok(Some(built)) => Some(built),
            Ok(None) => {
                self.restore_state(saved);
                None
            }
            Err(_panic) => {
                let m = _panic.downcast_ref::<String>().cloned()
                    .or_else(|| _panic.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "<non-string panic>".to_string());
                record_refusal(BuildRefusal::Panic { msg: m.clone() });
                if std::env::var("FOLD_BUILD_WHY").is_ok() {
                    eprintln!("FOLD_BUILD_WHY: block build PANICKED: {m}");
                }
                self.restore_state(saved);
                None
            }
        }
    }

    /// Block build taking release witnesses directly; a release without a witness is refused.
    pub fn build_block_from_body_with_release_witnesses(
        &mut self,
        header: &[u8; HEADER_LEN],
        body: &[u8],
        load_class: usize,
        release_witnesses: &[ReleaseWitness],
    ) -> Option<(ProofWithPublicInputs<KoalaBear, C, D, NHO>, ProofWithPublicInputs<KoalaBear, C, D, NHO>)> {
        let batches: Vec<(u32, ReleaseWitness)> = release_witnesses
            .iter()
            .map(|rw| (1u32, ReleaseWitness { burn_vo: rw.burn_vo.clone(), burn_proof: rw.burn_proof.clone(), param_words: rw.param_words }))
            .collect();
        self.build_block_from_body_with_batch_witnesses(header, body, load_class, &batches)
    }

    fn try_build_block_with_batch_witnesses(
        &mut self,
        header: &[u8; HEADER_LEN],
        body: &[u8],
        load_class: usize,
        release_batches: &[(u32, ReleaseWitness)],
    ) -> Option<(ProofWithPublicInputs<KoalaBear, C, D, NHO>, ProofWithPublicInputs<KoalaBear, C, D, NHO>)> {
        use specie_prover::air::block_tx24::{public_inputs_fee_msgs_active, Op, Seg};
        use specie_prover::air::block_tx24::BlockAir;
        use specie_prover::air::block_wots24::{build_trace_wots_from_witnesses, BlockWotsAir, WOTS_WIDTH};
        use specie_prover::air::multi_wots_batch24 as mb;
        use specie_prover::digest_w24::message_digits;
        use specie_prover::hash::{coinbase_salt_12, commitment_of_12};
        use specie_prover::poseidon2_w24::Consts24;
        use specie_prover::xmss_sig;
        use specie_prover::tx_wire::{deserialize_producer_body, dig};
        use specie_prover::wots_w24::{KpSeed, CHAINS};

        let c = Consts24::frozen();
        let h = self.height + 1;

        let mat_slot = self.ring.slot_of(h);
        let ParsedBlock {
            emission, coinbase, txs, releases, segs, sigmas, digits, kps, auths, leaf_indices, kp_trees,
            n_real, n_real_segs: _, active, txfe, slots,
        } = match parse_block_body(&c, body, h, &self.matured_buf[mat_slot], load_class) {
            Ok(x) => x,
            Err(_) => { fold_reject_at(line!()); return None }
        };
        if let Err(e) = specie_prover::air::block_tx24::check_placement(&c, &segs, &self.tree, &active, &slots) {
            if std::env::var("SPECIE_FOLD_DEBUG").is_ok() {
                eprintln!("[build_block_from_body] block {h}: recorded placement invalid ({e:?}) — rejected before witness generation");
            }
            return { fold_reject_at(line!()); None };
        }
        let slots_rec = slots.clone();
        let _slots_guard = TraceSlotsGuard::set(slots);
        let n_sigs = sigmas.len();
        let xw = specie_prover::air::block_wots24::XmssWitness {
            auths: &auths,
            leaf_indices: &leaf_indices,
            kps: &kp_trees,
        };
        let block_height = h;
        let bundle = derive_witness_bundle(&self.tree, &self.ring, &self.matured_buf, &segs, &active, h);
        let paths: Vec<(u64, Word12, Vec<Word12>)> =
            bundle.s_paths.iter().map(|p| (p.index, p.leaf, p.siblings.clone())).collect();
        let witnesses: Vec<specie_prover::air::block_tx24::SegWitness> =
            match specie_prover::air::block_tx24::reconstruct_live_sibs(&c, STATE_DEPTH, &segs, &active, &paths, None) {
                Ok((live, _implied_r_new)) => paths
                    .iter()
                    .zip(live)
                    .map(|((idx, leaf, rp), ls)| specie_prover::air::block_tx24::SegWitness {
                        idx: *idx,
                        rprev_leaf: *leaf,
                        rp_sibs: rp.clone(),
                        live_sibs: ls,
                    })
                    .collect(),
                Err(e) => {
                    if std::env::var("SPECIE_FOLD_DEBUG").is_ok() {
                        eprintln!("[build_block_from_body] block {h}: live-sibling reconstruction failed ({e:?}) — rejected before proving");
                    }
                    return { fold_reject_at(line!()); None };
                }
            };
        let (r_old, r_new) = specie_prover::air::block_tx24::block_roots(&c, &segs, &self.tree, &active);
        let block_base_fee = specie_prover::header::Header::deserialize(header).base_fee;
        let prev_trace_bf = specie_prover::air::block_tx24::set_trace_base_fee(block_base_fee);
        let (p_bf, p_pl, p_ld) = *self.parent_triple.lock().unwrap();
        let prev_trace_parent = specie_prover::air::block_tx24::set_trace_parent_triple(p_bf, p_pl, p_ld);
        let (trace, _ro, _rn) = build_trace_wots_from_witnesses(
            &c, STATE_DEPTH, emission, &segs, &sigmas, &digits, &kps, n_real, &active, Some(&xw), &txfe,
            block_height, &witnesses, r_old, r_new,
        );
        if r_old != self.tree.root() {
            if std::env::var("SPECIE_FOLD_DEBUG").is_ok() {
                eprintln!("[build_block_from_body] block {h}: derived r_old != held tree root (desync) — rejected");
            }
            return { fold_reject_at(line!()); None };
        }

        let n_locks = txs.iter().filter(|t| t.lock.is_some()).count();
        let n_regs = txs.iter().filter(|t| t.reg_params.is_some()).count();
        let n_bridge_ops = specie_prover::registry_w24::bridge_op_count(n_locks, n_regs, releases.len());
        if !specie_prover::registry_w24::within_bridge_op_ceiling(n_locks, n_regs, releases.len()) {
            return { fold_reject_at(line!()); None };
        }
        if n_bridge_ops > 0 {
            use specie_prover::air::bridge_block24::MAX_BATCHES;
            use specie_prover::bridge_verify::{
                batch_statement_digest, BurnItem, BATCH_NUM_PIS, BATCH_PI_ANCHOR, BATCH_PI_BURN,
                BATCH_PI_CHAIN, BATCH_PI_COUNT, BATCH_PI_DIGEST,
            };
            use specie_prover::nullifier_w24::nf_key;
            use specie_prover::state_machine::{release_fee, FLOOR, MAX_RELEASE_AMOUNT};

            let mut reg_sim = self.reg.clone();
            let mut null_sim = self.null.clone();

            for tx in &txs {
                if let Some(lk) = &tx.lock {
                    let Some(idx) = reg_sim.index_of(&lk.chain_id) else {
                        return { fold_reject_at(line!()); None };
                    };
                    if reg_sim.leaves[&idx].balance.checked_add(lk.a_lock).is_none() {
                        return { fold_reject_at(line!()); None };
                    }
                    let _ = reg_sim.credit(&lk.chain_id, lk.a_lock);
                } else if let Some(rp) = &tx.reg_params {
                    let cid = rp.chain_id(&c);
                    if reg_sim.register(&cid, &rp.anchor_genesis).is_err() {
                        return { fold_reject_at(line!()); None };
                    }
                }
            }

            if !releases.is_empty() {
                if release_batches.is_empty() || release_batches.len() > MAX_BATCHES {
                    return { fold_reject_at(line!()); None };
                }
                let total_covered: usize = release_batches.iter().map(|(cnt, _)| *cnt as usize).sum();
                if total_covered != releases.len() {
                    return { fold_reject_at(line!()); None };
                }
                let d_release = crate::pipeline::batch_release_preproc_commitment();
                let mut cursor = 0usize;
                for (b_cnt, w) in release_batches {
                    if *b_cnt == 0 {
                        return { fold_reject_at(line!()); None };
                    }
                    let end = cursor + *b_cnt as usize;
                    let slice = &releases[cursor..end];
                    cursor = end;
                    let chain_id = slice[0].chain_id;
                    if slice.iter().any(|r| r.chain_id != chain_id) {
                        return { fold_reject_at(line!()); None };
                    }
                    if specie_prover::bridge_register::chain_id_12(&c, &w.param_words) != chain_id {
                        return { fold_reject_at(line!()); None };
                    }
                    if crate::vk::verifier_only_commit_field(&w.burn_vo)
                        != w.param_words[specie_prover::tx_wire::pw::RELEASE_VK_COMMIT]
                    {
                        return { fold_reject_at(line!()); None };
                    }
                    if !crate::vk::verify_proof_against_vo(&w.burn_vo, &w.burn_proof, &self.core.burn_common) {
                        return { fold_reject_at(line!()); None };
                    }
                    let pis = &w.burn_proof.public_inputs;
                    if pis.len() != BATCH_NUM_PIS + d_release.len() {
                        return { fold_reject_at(line!()); None };
                    }
                    if !d_release.iter().enumerate().all(|(k, &limb)| pis[BATCH_NUM_PIS + k] == limb) {
                        return { fold_reject_at(line!()); None };
                    }
                    let eq = |off: usize, want: &Word12| (0..12).all(|i| pis[off + i] == want[i]);
                    let Some((anchor, _)) = reg_sim.anchor(&chain_id) else {
                        return { fold_reject_at(line!()); None };
                    };
                    let entries: Vec<BurnItem> = slice
                        .iter()
                        .map(|r| BurnItem { gross_amount: r.gross, dest_owner: r.dest, nf: r.nf })
                        .collect();
                    let want_digest = batch_statement_digest(&c, &entries, self.network().domain_limbs(h));
                    if !(pis[BATCH_PI_COUNT] == specie_prover::poseidon2::F::new(*b_cnt)
                        && eq(BATCH_PI_CHAIN, &chain_id)
                        && eq(BATCH_PI_ANCHOR, &anchor)
                        && eq(BATCH_PI_BURN, &w.param_words[specie_prover::tx_wire::pw::BURN_CONTRACT])
                        && eq(BATCH_PI_DIGEST, &want_digest))
                    {
                        return { fold_reject_at(line!()); None };
                    }
                    for r in slice {
                        if r.gross > MAX_RELEASE_AMOUNT {
                            return { fold_reject_at(line!()); None };
                        }
                        let fee = release_fee(h, r.gross);
                        match r.gross.checked_sub(fee) {
                            Some(net) if net >= FLOOR => {}
                            _ => return { fold_reject_at(line!()); None },
                        }
                        if reg_sim.balance(&r.chain_id) < r.gross {
                            return { fold_reject_at(line!()); None };
                        }
                        let v = nf_key(&c, &r.chain_id, &r.nf);
                        if null_sim.contains_key(&v) {
                            return { fold_reject_at(line!()); None };
                        }
                        let _ = reg_sim.debit(&r.chain_id, r.gross);
                        if null_sim.insert(&c, &r.chain_id, &r.nf).is_err() {
                            return { fold_reject_at(line!()); None };
                        }
                    }
                }
            }
        }

        let depth = trace.values.len() / WOTS_WIDTH;
        let ops: Vec<Op> = segs.iter().enumerate()
            .map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op }).collect();
        let air = BlockWotsAir {
            inner: BlockAir { c: c.clone(), depth: STATE_DEPTH, segs: segs.len(), ops, economics: true, derive_emission: true, height: h },
            n_tx: n_sigs,
        };
        let msgs: Vec<Word12> = digits.iter().take(n_real).map(|d| mb::sig_message(&c, d)).collect();
        let base_fee = specie_prover::header::Header::deserialize(header).base_fee;
        let mut pis = public_inputs_fee_msgs_active(&c, &r_old, &r_new, emission, base_fee, &segs, &msgs, &active);
        specie_prover::air::block_tx24::set_height_pi(&mut pis, h);
        let restore = || {
            specie_prover::air::block_tx24::set_trace_base_fee(prev_trace_bf);
            specie_prover::air::block_tx24::set_trace_parent_triple(prev_trace_parent.0, prev_trace_parent.1, prev_trace_parent.2);
        };
        if let Err(v) = crate::trace_check::check_trace(&air, &trace, &pis) {
            if std::env::var("SPECIE_FOLD_DEBUG").is_ok() {
                eprintln!("[build_block_from_body] block {h}: trace UNSATISFIABLE at row {} (constraint #{}, residual {}, {}:{}) — rejected before proving",
                    v.row, v.constraint, v.residual, v.site_file, v.site_line);
            }
            restore();
            record_refusal(BuildRefusal::TraceUnsatisfied {
                row: v.row, constraint: v.constraint, residual: v.residual,
                site_file: v.site_file, site_line: v.site_line,
            });
            return None;
        }
        let config = make_config2();
        let mut ch = Challenger2::new(SpeciePerm16);
        let proof = prove(&config, &air, &mut ch, trace, &pis);
        let bundle = MembershipBundle { proof, pis, depth };
        let wrap = match crate::pipeline::try_wrap_wots_class_cached_with_reason(load_class, &bundle) {
            Ok(w) => w,
            Err(crate::pipeline::WrapProveError::Transient) => {
                restore();
                fold_transient_at(line!());
                return None;
            }
            Err(_) => {
                restore();
                fold_reject_at(line!());
                return None;
            }
        };
        restore();

        if coinbase.is_empty() || coinbase.len() > specie_prover::state_machine::MAXCB {
            return { fold_reject_at(line!()); None };
        }
        let cb_commits: Vec<Word12> = (0..coinbase.len())
            .map(|i| commitment_of_12(&c, segs[i].amount, &segs[i].owner, &segs[i].salt))
            .collect();
        let (ring_bundle, q_new) = ring_wrap_bundle(&c, &self.ring, &cb_commits, h);
        let (_rwd, ring_wrap) = match crate::pipeline::try_wrap_real_ring24(&ring_bundle) {
            Ok(v) => v,
            Err(crate::pipeline::WrapProveError::Transient) => {
                fold_transient_at(line!());
                return None;
            }
            Err(_) => {
                fold_reject_at(line!());
                return None;
            }
        };

        for (si, seg) in segs.iter().enumerate() {
            if !active[si] { continue; }
            let cm = commitment_of_12(&c, seg.amount, &seg.owner, &seg.salt);
            let slot = slots_rec[si] as u64;
            match seg.op {
                Op::InputDelete | Op::InputDeleteLock => self.tree.remove_at(slot, &cm),
                Op::CoinbaseInsert => {}
                Op::BridgeLock | Op::BridgeRegister => {}
                Op::BridgeRelease(nf, _) => {
                    self.tree.insert_at(slot, specie_prover::hash::bridge_released_coin_12(&c, seg.amount, &seg.owner, &nf));
                }
                Op::MaturedCoinbaseInsert => { self.tree.insert_at(slot, cm); }
                _ => {
                    self.tree.insert_at(slot, cm);
                }
            }
        }
        self.tree.commit_block();
        self.ring.push(mat_slot, &cb_commits);
        self.matured_buf[mat_slot] = coinbase.iter().enumerate()
            .map(|(i, (amt, owner))| (*amt, *owner, coinbase_salt_12(&c, h, i as u64)))
            .collect();
        if self.tree.root() != r_new || self.ring.root() != q_new {
            if std::env::var("SPECIE_FOLD_DEBUG").is_ok() {
                eprintln!("[build_block_from_body] block {h}: native apply did not reproduce the proven roots (S: {}, ring: {}) — rejected",
                    if self.tree.root() != r_new { "MISMATCH" } else { "ok" }, if self.ring.root() != q_new { "MISMATCH" } else { "ok" });
            }
            return { fold_reject_at(line!()); None };
        }
        self.height = h;
        self.pending_bridge_agg = if n_bridge_ops > 0 {
            Some(self.build_batched_bridge_aggregate(&txs, &releases, release_batches, h)?)
        } else {
            None
        };
        #[cfg(feature = "fault-injection")]
        match fault_injection::take() {
            fault_injection::Fault::ReturnNone => return { fold_reject_at(line!()); None },
            fault_injection::Fault::Panic => panic!("fault-injection: post-mutation sequential panic (rollback test)"),
            fault_injection::Fault::Off => {}
        }

        Some((wrap, ring_wrap))
    }

    fn build_batched_bridge_aggregate(
        &mut self,
        txs: &[specie_prover::tx_wire::WireTx],
        releases: &[specie_prover::tx_wire::WireReleaseGross],
        release_batches: &[(u32, ReleaseWitness)],
        height: u64,
    ) -> Option<ProofWithPublicInputs<KoalaBear, C, D, NHO>> {
        use crate::pipeline::{wrap_bridge_block_compressed_cached, ReleaseBatchSlot};
        use specie_prover::air::bridge_block24::{
            BridgeBlockWitness, BridgeLockWitness, BridgeOpWitness, BridgeRegisterWitness,
            BridgeReleaseWitness,
        };
        use specie_prover::nullifier_w24::{nf_key, Leaf};
        use specie_prover::poseidon2_w24::{Consts24, ZERO12};
        use specie_prover::registry_w24::Entry as RegEntry;
        use specie_prover::state_machine::release_net;

        let c = Consts24::frozen();
        let reg_in = self.reg.root(&c);
        let null_in = self.null.root(&c);
        let bits_of = |idx: u64| -> Vec<bool> { (0..STATE_DEPTH).map(|l| ((idx >> l) & 1) == 1).collect() };

        let mut ops = Vec::new();
        for (i, tx) in txs.iter().enumerate() {
            let txi = (i as u32) + 1;
            if let Some(lk) = &tx.lock {
                let idx = self.reg.index_of(&lk.chain_id)?;
                let entry_old = self.reg.leaves[&idx].clone();
                let reg_sibs = self.reg.path(&c, idx);
                let mut entry_new = entry_old.clone();
                entry_new.balance = entry_old.balance.checked_add(lk.a_lock)?;
                self.reg.credit(&lk.chain_id, lk.a_lock).ok()?;
                ops.push(BridgeOpWitness::Lock(BridgeLockWitness {
                    tx_index: txi,
                    a_lock: lk.a_lock,
                    mint_selector: lk.mint_selector,
                    dest: lk.dest,
                    nonce: lk.nonce,
                    entry_old,
                    entry_new,
                    reg_sibs,
                    reg_bits: bits_of(idx),
                }));
            } else if let Some(rp) = &tx.reg_params {
                let chain_id = rp.chain_id(&c);
                if self.reg.contains(&chain_id) {
                    fold_reject_at(line!()); return None;
                }
                let low_idx = self.reg.low_leaf(&chain_id);
                let low_old = self.reg.leaves[&low_idx].clone();
                let low_sibs = self.reg.path(&c, low_idx);
                let alloc_idx = self.reg.h;
                let mut low_spliced = low_old.clone();
                low_spliced.next_index = alloc_idx;
                low_spliced.next_value = chain_id;
                self.reg.leaves.insert(low_idx, low_spliced);
                let app_sibs = self.reg.path(&c, alloc_idx);
                let prev_idx = alloc_idx.checked_sub(1)?;
                let prev = crate::bundle::reg_slot_opening(&c, &self.reg, prev_idx);
                self.reg.leaves.insert(
                    alloc_idx,
                    RegEntry {
                        chain_id,
                        anchor_state: rp.anchor_genesis,
                        mono: 0,
                        balance: 0,
                        next_index: low_old.next_index,
                        next_value: low_old.next_value,
                    },
                );
                self.reg.h += 1;
                let pw: [Word12; 5] = rp.param_words().try_into().ok()?;
                ops.push(BridgeOpWitness::Register(BridgeRegisterWitness {
                    tx_index: txi,
                    param_words: pw,
                    low_old,
                    low_sibs,
                    low_bits: bits_of(low_idx),
                    alloc_idx: alloc_idx as u32,
                    app_sibs,
                    app_bits: bits_of(alloc_idx),
                    prev_leaf: prev.leaf,
                    prev_sibs: prev.siblings,
                }));
            }
        }

        let rel_txi = txs.len() as u32;
        let mut rel_to_batch = Vec::with_capacity(releases.len());
        for (m, (cnt, _)) in release_batches.iter().enumerate() {
            for _ in 0..*cnt {
                rel_to_batch.push(m);
            }
        }
        if rel_to_batch.len() != releases.len() {
            fold_reject_at(line!()); return None;
        }

        for (j, r) in releases.iter().enumerate() {
            let m = rel_to_batch[j];
            let reg_idx = self.reg.index_of(&r.chain_id)?;
            let reg_old = self.reg.leaves[&reg_idx].clone();
            let reg_sibs = self.reg.path(&c, reg_idx);
            let mut reg_new = reg_old.clone();
            reg_new.balance = reg_old.balance.checked_sub(r.gross)?;
            self.reg.debit(&r.chain_id, r.gross).ok()?;

            let v = nf_key(&c, &r.chain_id, &r.nf);
            if self.null.contains_key(&v) {
                fold_reject_at(line!()); return None;
            }
            let low_idx = self.null.low_leaf(&v);
            let low_old = self.null.leaves[&low_idx].clone();
            let null_low_sibs = self.null.path(&c, low_idx);
            let alloc_idx = self.null.h;
            self.null.leaves.insert(
                low_idx,
                Leaf { v: low_old.v, next_index: alloc_idx, next_value: v },
            );
            let null_app_sibs = self.null.path(&c, alloc_idx);
            let prev_idx = alloc_idx.checked_sub(1)?;
            let null_prev = crate::bundle::null_slot_opening(&c, &self.null, prev_idx);
            self.null.leaves.insert(
                alloc_idx,
                Leaf { v, next_index: low_old.next_index, next_value: low_old.next_value },
            );
            self.null.h += 1;

            let net = release_net(height, r.gross)?;
            ops.push(BridgeOpWitness::Release(BridgeReleaseWitness {
                tx_index: rel_txi,
                coin_slot: r.idx,
                gross_amount: r.gross,
                net_amount: net,
                dest: r.dest,
                nf: r.nf,
                batch_slot: m,
                param_words: release_batches[m].1.param_words,
                reg_old,
                reg_new,
                reg_sibs,
                reg_bits: bits_of(reg_idx),
                null_low_v: low_old.v,
                null_low_next_val: low_old.next_value,
                null_low_next_idx: low_old.next_index as u32,
                null_low_sibs,
                null_low_bits: bits_of(low_idx),
                null_alloc_idx: alloc_idx as u32,
                null_app_sibs,
                null_app_bits: bits_of(alloc_idx),
                null_prev_leaf: null_prev.leaf,
                null_prev_sibs: null_prev.siblings,
            }));
        }

        let wit = BridgeBlockWitness { height, reg_in, null_in, bd_in: ZERO12, ops };
        let slots: [Option<ReleaseBatchSlot<'_>>; 4] = core::array::from_fn(|m| {
            release_batches.get(m).map(|(_, rw)| ReleaseBatchSlot {
                verifier_only: &rw.burn_vo,
                proof: &rw.burn_proof,
            })
        });
        let (_data, proof) = match wrap_bridge_block_compressed_cached(&wit, &slots) {
            Ok(v) => v,
            Err(e) if e.starts_with("TRANSIENT:") => {
                fold_transient_at(line!());
                return None;
            }
            Err(_) => {
                fold_reject_at(line!());
                return None;
            }
        };
        Some(proof)
    }

    fn refresh_identity_bridge_agg(&mut self) {
        self.bridge_agg_proof = self.core.dummy_bridge_agg();
    }

    /// The coinbase-ring depth this handle was baked with; it selects the circuit and VK.
    pub fn ring_depth(&self) -> u32 {
        self.ring.depth() as u32
    }

    /// sha256 of the fold verifier bytes: the VK this handle actually baked.
    pub fn vk_digest(&self) -> [u8; 32] {
        crate::vk::fold_vk_digest(&self.core.cyc)
    }

    /// Hard-resets running state to genesis over the given commitments and clears the poison flag.
    pub fn reset_to_genesis_with(&mut self, commitments: &[Word12]) -> Word12 {
        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        let depth = self.ring.depth();
        self.tree = BlockStateTree::new(c.clone(), STATE_DEPTH);
        self.ring = CoinbaseRing::new_with_depth(c, depth);
        self.matured_buf = vec![Vec::new(); 1 << depth];
        self.reg = specie_prover::registry_w24::Registry::seeded();
        self.null = specie_prover::nullifier_w24::Nullifier::seeded();
        self.height = 0;
        *self.parent_triple.lock().unwrap() = (specie_prover::state_machine::BASE_FEE_GENESIS, 0, 0);
        self.poisoned = false;
        self.last_aggregate = None;
        self.refresh_identity_bridge_agg();
        self.seed_genesis(commitments)
    }

    /// Resets to the empty genesis state.
    pub fn reset_to_empty_genesis(&mut self) -> Word12 {
        self.reset_to_genesis_with(&[])
    }

    /// True once a prove call was caught unwinding, until a reset clears it.
    pub fn is_poisoned(&self) -> bool {
        self.poisoned
    }

    pub(crate) fn hold_aggregate(&mut self, bytes: Vec<u8>) {
        self.last_aggregate = Some(bytes);
    }

    pub(crate) fn held_aggregate_len(&self) -> usize {
        self.last_aggregate.as_ref().map_or(0, |b| b.len())
    }

    pub(crate) fn take_held_aggregate(&mut self) -> Option<Vec<u8>> {
        self.last_aggregate.take()
    }

    pub fn poison(&mut self) {
        self.poisoned = true;
    }
}

#[cfg(test)]
mod coinbase_subsidy_tests {
    #[test]
    fn body_coinbase_total_is_not_the_air_subsidy() {
        use specie_prover::poseidon2_w24::Consts24;
        use specie_prover::state_machine::{emission, realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, HALVING_INTERVAL};
        use specie_prover::tx_wire::{self, WireTx};
        use crate::testkit::{signed_spend, Sm};

        let c = Consts24::frozen();
        for height in [1, 7 * HALVING_INTERVAL, 26 * HALVING_INTERVAL] {
            let _domain = crate::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, height);
            let mut rng = Sm(0xCB50_B51D ^ height);
            let gross = 50_000;
            let realized = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
            let security = sec_fee(height, gross);
            assert!(security > 0, "wire total and subsidy must differ in this regression");
            let (_, tx) = signed_spend(&c, &mut rng, gross, gross - realized - security, |_, input, output| {
                WireTx::v1(realized + security, height + 1000, vec![input], vec![output])
            });
            let total = emission(height) + security;
            let body = tx_wire::serialize_producer_body(&[(total, rng.word())], &[tx.clone()]);
            let parsed = super::parse_block_body(&c, &body, height, &[], 128).expect("fee-bearing body parses");
            assert_eq!(parsed.coinbase.iter().map(|(a, _)| a).sum::<u64>(), total);
            assert_eq!(parsed.emission, emission(height), "the AIR adds fees to its scheduled-subsidy input");

            let mut bad_total = body.clone();
            bad_total[..8].copy_from_slice(&(total + 1).to_le_bytes());
            assert_eq!(super::parse_block_body(&c, &bad_total, height, &[], 128).err(), Some(super::BodyParseError::WireDecode));

            // Matured count mismatch is a typed RuleScreen error, not WireDecode.
            let dummy_matured = [(100u64, rng.word(), rng.word())];
            assert_eq!(
                super::parse_block_body(&c, &body, height, &dummy_matured, 128).err(),
                Some(super::BodyParseError::RuleScreen(crate::fold_rc::RuleScreenSub::MaturedCountMismatch)),
            );

            // Capacity class exceeded (load_class = 0 for a 1-sig block) is a typed RuleScreen error.
            assert_eq!(
                super::parse_block_body(&c, &body, height, &[], 0).err(),
                Some(super::BodyParseError::RuleScreen(crate::fold_rc::RuleScreenSub::CapacityClassExceeded)),
            );

            // Signature corruption is a typed RuleScreen error, not WireDecode.
            let mut bad_sig_tx = tx.clone();
            bad_sig_tx.inputs[0].sig[0] ^= 0x01;
            let bad_sig_body = tx_wire::serialize_producer_body(&[(total, rng.word())], &[bad_sig_tx]);
            assert_eq!(
                super::parse_block_body(&c, &bad_sig_body, height, &[], 128).err(),
                Some(super::BodyParseError::RuleScreen(crate::fold_rc::RuleScreenSub::SignatureInvalid)),
            );
        }
    }
}

#[cfg(test)]
mod cv6_exec_prodpath {
    use specie_prover::air::block_tx24::{public_inputs_fee_msgs_active_slots, Op};
    use specie_prover::air::multi_wots_batch24 as mb;
    use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
    use specie_prover::tx_wire::{self, LockFields, RegParams, WireInput, WireOutput, WireTx};
    use specie_prover::wots_w24::{keygen, Keypair, CHAINS, KP};
    use crate::testkit::{xmss_fixture_owner, xmss_fixture_sig, Sm};

    fn wh(x: &Word12) -> String {
        use p3_field::PrimeField32;
        x.iter().map(|l| format!("{:08x}", l.as_canonical_u32())).collect()
    }

    fn op_name(o: &Op) -> &'static str {
        match o {
            Op::InputDelete => "InputDelete",
            Op::InputDeleteLock => "InputDeleteLock",
            Op::OutputInsert => "OutputInsert",
            Op::CoinbaseInsert => "CoinbaseInsert",
            Op::MaturedCoinbaseInsert => "MaturedCoinbaseInsert",
            Op::BridgeLock => "BridgeLock",
            Op::BridgeRelease(..) => "BridgeRelease",
            Op::BridgeRegister => "BridgeRegister",
        }
    }

    fn op_type_of(o: &Op) -> i32 {
        match o {
            Op::InputDelete | Op::InputDeleteLock => 0,
            Op::OutputInsert => 1,
            Op::MaturedCoinbaseInsert => 2,
            Op::BridgeLock => 3,
            Op::BridgeRelease(..) => 4,
            Op::BridgeRegister => 5,
            Op::CoinbaseInsert => -1,
        }
    }

    fn signed(
        c: &Consts24,
        r: &mut Sm,
        a_in: u64,
        in_slot: u32,
        outs: &[(u64, u32)],
        mk: impl FnOnce(Vec<WireInput>, Vec<WireOutput>) -> WireTx,
    ) -> WireTx {
        use specie_prover::poseidon2::F;
        let sk: [Word12; CHAINS] = core::array::from_fn(|_| r.word());
        let kp: [F; KP] = core::array::from_fn(|_| F::new(r.u32()));
        let key: Keypair = keygen(c, sk, kp);
        let kp_tree: specie_prover::xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.u32()));
        let fx = xmss_fixture_owner(c, &key, r.u32(), || r.word(), kp_tree);
        let inp = WireInput { amount: a_in, owner: fx.owner, salt: r.word(), idx: in_slot, sig: Vec::new() };
        let outputs: Vec<WireOutput> = outs
            .iter()
            .map(|&(amount, idx)| WireOutput { amount, owner: r.word(), salt: r.word(), idx })
            .collect();
        let mut tx = mk(vec![inp], outputs);
        let d = tx_wire::dig(c, &tx, specie_prover::signing_domain::trace_signing_domain()).expect("dig(tx)");
        let digits = specie_prover::digest_w24::message_digits(c, &d);
        tx.inputs[0].sig = xmss_fixture_sig(c, &fx, &key, &digits);
        tx
    }

    #[test]
    fn export_production_body_to_pi_digest() {
        use p3_field::PrimeField32;
        use specie_prover::ring_w24::RING_SLOTS;
        use specie_prover::state_machine::EMISSION_INITIAL;
        let c = Consts24::frozen();
        let mut r = Sm(0x6EEC_6001);

        let tx1 = signed(&c, &mut r, 50_000, 5, &[(24_999, 11), (24_999, 12)], |i, o| {
            WireTx::v1(100, 1_000_000, i, o)
        });
        let chain_id = tx_wire::wd(0x01);
        let tx2 = signed(&c, &mut r, 60_000, 6, &[(34_998, 13)], |i, o| {
            WireTx::bridge_lock(
                100,
                1_000_000,
                i,
                o,
                LockFields { chain_id, a_lock: 25_000, mint_selector: 7, dest: tx_wire::wd(0xA0), nonce: tx_wire::wd(0xB0) },
            )
        });
        let tx3 = signed(&c, &mut r, 60_000, 7, &[(59_900, 14)], |i, o| {
            use specie_prover::bridge_verify::ENVELOPE_VERSION_V1;
            WireTx::bridge_register(
                100,
                1_000_000,
                i,
                o,
                RegParams {
                    burn_contract: tx_wire::wd(0xD0),
                    anchor_genesis: tx_wire::wd(0xD8),
                    recovery_rule: ZERO12,
                    release_vk_commit: tx_wire::wd(0xE0),
                    envelope_version: ENVELOPE_VERSION_V1,
                    staleness_window: 1008,
                },
            )
        });
        let txs = vec![tx1, tx2, tx3];

        let h: u64 = 200;
        let coinbase = vec![(EMISSION_INITIAL, r.word())];
        let mat_slot: u32 = 777;
        let matured = vec![(
            EMISSION_INITIAL,
            r.word(),
            specie_prover::hash::coinbase_salt_12(&c, h - RING_SLOTS as u64, 0),
        )];
        let body = tx_wire::serialize_producer_body_v2(&coinbase, &[mat_slot], &txs);

        let load_class = 128usize;
        let p = super::parse_block_body(&c, &body, h, &matured, load_class)
            .expect("production parse_block_body accepts this body");

        let msgs: Vec<Word12> =
            p.digits.iter().take(p.n_real).map(|d| mb::sig_message(&c, d)).collect();
        assert_eq!(p.slots.len(), p.segs.len(), "one recorded slot per segment");
        let pis = public_inputs_fee_msgs_active_slots(
            &c, &ZERO12, &ZERO12, p.emission, 21_000, &p.segs, &msgs, &p.active, &p.slots,
        );

        const OFF: usize = 3 * 12 + 6;
        let digest: Word12 = core::array::from_fn(|i| pis[OFF + i]);

        let segs_json = p.segs[..p.n_real_segs]
            .iter()
            .enumerate()
            .map(|(i, s)| {
                format!(
                    "{{ \"i\": {i}, \"op\": \"{}\", \"op_type\": {}, \"slot\": {}, \"active\": {}, \"amount\": {}, \"owner\": \"{}\", \"salt\": \"{}\" }}",
                    op_name(&s.op),
                    op_type_of(&s.op),
                    p.slots[i],
                    p.active.is_empty() || p.active[i],
                    s.amount,
                    wh(&s.owner),
                    wh(&s.salt)
                )
            })
            .collect::<Vec<_>>()
            .join(",\n    ");

        let txs_json = p
            .txs
            .iter()
            .map(|t| {
                let ins = t
                    .inputs
                    .iter()
                    .map(|i| format!("{{ \"amount\": {}, \"owner\": \"{}\", \"salt\": \"{}\", \"idx\": {} }}", i.amount, wh(&i.owner), wh(&i.salt), i.idx))
                    .collect::<Vec<_>>()
                    .join(", ");
                let outs = t
                    .outputs
                    .iter()
                    .map(|o| format!("{{ \"amount\": {}, \"owner\": \"{}\", \"salt\": \"{}\", \"idx\": {} }}", o.amount, wh(&o.owner), wh(&o.salt), o.idx))
                    .collect::<Vec<_>>()
                    .join(", ");
                let tail = match (&t.lock, &t.reg_params) {
                    (Some(lk), _) => format!(
                        ", \"a_lock\": {}, \"chain_id\": \"{}\", \"mint_selector\": {}, \"dest\": \"{}\", \"nonce\": \"{}\", \"mint_commitment\": \"{}\"",
                        lk.a_lock, wh(&lk.chain_id), lk.mint_selector, wh(&lk.dest), wh(&lk.nonce), wh(&lk.mint_commitment(&c))
                    ),
                    (_, Some(rp)) => format!(
                        ", \"reg_chain_id\": \"{}\", \"param_words\": [{}]",
                        wh(&rp.chain_id(&c)),
                        rp.param_words().iter().map(|w| format!("\"{}\"", wh(w))).collect::<Vec<_>>().join(", ")
                    ),
                    _ => String::new(),
                };
                format!("{{ \"version\": {}, \"inputs\": [{ins}], \"outputs\": [{outs}]{tail} }}", t.version)
            })
            .collect::<Vec<_>>()
            .join(",\n    ");

        let matured_json = matured
            .iter()
            .map(|(a, o, s)| {
                format!(
                    "{{ \"slot\": {mat_slot}, \"commitment\": \"{}\", \"amount\": {a}, \"owner\": \"{}\", \"salt\": \"{}\" }}",
                    wh(&specie_prover::hash::commitment_of_12(&c, *a, o, s)),
                    wh(o),
                    wh(s)
                )
            })
            .collect::<Vec<_>>()
            .join(",\n    ");

        let out = format!(
            "{{\n  \"_comment\": \"PRODUCTION body -> segments -> executionRoot PUBLIC INPUT. parse_block_body ordered the segments and recorded the slots; public_inputs_fee_msgs_active_slots folded them into PI[3N+6..4N+6]. Nothing here is ordered by this export: the order IS production's. Generated by the #[cfg(test)] module cv6_exec_prodpath in fold/specie-fold/src/prove.rs.\",\n  \
\"height\": {h},\n  \"load_class\": {lc},\n  \"emission\": {em},\n  \"n_real\": {nr},\n  \"n_real_segs\": {ns},\n  \"n_padded_segs\": {np},\n  \
\"coinbase\": [{{ \"amount\": {cba}, \"owner\": \"{cbo}\" }}],\n  \"matured\": [\n    {mj}\n  ],\n  \"txs\": [\n    {tj}\n  ],\n  \
\"segs\": [\n    {segs}\n  ],\n  \"execution_root_pi\": \"{d}\",\n  \"body_hex\": \"{bh}\"\n}}\n",
            h = h, lc = load_class, em = p.emission, nr = p.n_real, ns = p.n_real_segs, np = p.segs.len(),
            cba = coinbase[0].0, cbo = wh(&coinbase[0].1), mj = matured_json, tj = txs_json,
            segs = segs_json, d = wh(&digest), bh = tx_wire::hex(&body),
        );
        let dst = format!("{}/../../../formal/kat/exec_prodpath.json", env!("CARGO_MANIFEST_DIR"));
        std::fs::write(&dst, out).unwrap();

        assert_eq!(p.n_real_segs, 11, "the real seg count of this body");
        assert_eq!(p.n_real, 3, "three really-signed inputs");
        assert!(matches!(p.segs[0].op, Op::CoinbaseInsert), "seg 0 is the own coinbase");
        assert!(matches!(p.segs[1].op, Op::MaturedCoinbaseInsert), "the matured insert precedes the txs");
        assert!(matches!(p.segs[5].op, Op::InputDeleteLock), "the v2 delete run is lock-bound");
        assert!(p.segs[..p.n_real_segs].iter().any(|s| matches!(s.op, Op::BridgeLock)), "op-3 seg present");
        assert!(p.segs[..p.n_real_segs].iter().any(|s| matches!(s.op, Op::BridgeRegister)), "op-5 seg present");
        assert!(p.active[..p.n_real_segs].iter().all(|a| *a), "every real seg is active");
        assert!(digest.iter().any(|l| l.as_canonical_u32() != 0), "the digest must not be ZERO12");
        println!("wrote {dst}");
    }
}

#[cfg(test)]
mod op_stream_diff_export {
    use specie_prover::air::block_tx24::{bridge_op_digest_of_slots, public_inputs_fee_msgs_active_slots, Op};
    use specie_prover::air::multi_wots_batch24 as mb;
    use specie_prover::hash::commitment_of_12;
    use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
    use specie_prover::tx_wire::{self, LockFields, RegParams, WireInput, WireOutput, WireTx};
    use specie_prover::wots_w24::{keygen, Keypair, CHAINS, KP};
    use crate::testkit::{xmss_fixture_owner, xmss_fixture_sig, Sm};

    fn wh(x: &Word12) -> String {
        use p3_field::PrimeField32;
        x.iter().map(|l| format!("{:08x}", l.as_canonical_u32())).collect()
    }

    fn op_type_of(o: &Op) -> i32 {
        match o {
            Op::InputDelete | Op::InputDeleteLock => 0,
            Op::OutputInsert => 1,
            Op::MaturedCoinbaseInsert => 2,
            Op::BridgeLock => 3,
            Op::BridgeRelease(..) => 4,
            Op::BridgeRegister => 5,
            Op::CoinbaseInsert => -1,
        }
    }

    fn signed(
        c: &Consts24,
        r: &mut Sm,
        a_in: u64,
        in_slot: u32,
        outs: &[(u64, u32)],
        mk: impl FnOnce(Vec<WireInput>, Vec<WireOutput>) -> WireTx,
    ) -> WireTx {
        use specie_prover::poseidon2::F;
        let sk: [Word12; CHAINS] = core::array::from_fn(|_| r.word());
        let kp: [F; KP] = core::array::from_fn(|_| F::new(r.u32()));
        let key: Keypair = keygen(c, sk, kp);
        let kp_tree: specie_prover::xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.u32()));
        let fx = xmss_fixture_owner(c, &key, r.u32(), || r.word(), kp_tree);
        let inp = WireInput { amount: a_in, owner: fx.owner, salt: r.word(), idx: in_slot, sig: Vec::new() };
        let outputs: Vec<WireOutput> =
            outs.iter().map(|&(amount, idx)| WireOutput { amount, owner: r.word(), salt: r.word(), idx }).collect();
        let mut tx = mk(vec![inp], outputs);
        let d = tx_wire::dig(c, &tx, specie_prover::signing_domain::trace_signing_domain()).expect("dig(tx)");
        let digits = specie_prover::digest_w24::message_digits(c, &d);
        tx.inputs[0].sig = xmss_fixture_sig(c, &fx, &key, &digits);
        tx
    }

    fn relayed_body(
        coinbase: &[(u64, Word12)],
        matured_slots: &[u32],
        txs: &[WireTx],
        releases: &[tx_wire::WireReleaseGross],
        witnesses: &[tx_wire::WireBatchWitness],
    ) -> Vec<u8> {
        let mut o = tx_wire::coinbase_leaf(coinbase);
        o.extend_from_slice(&(matured_slots.len() as u32).to_le_bytes());
        for s in matured_slots { o.extend_from_slice(&s.to_le_bytes()); }
        o.extend_from_slice(&(txs.len() as u32).to_le_bytes());
        for tx in txs {
            let s = tx.serialize();
            o.extend_from_slice(&(s.len() as u32).to_le_bytes());
            o.extend_from_slice(&s);
        }
        if !releases.is_empty() {
            o.extend_from_slice(&tx_wire::serialize_releases_gross(releases));
            o.extend_from_slice(&tx_wire::serialize_batch_witnesses(witnesses));
        }
        o
    }

    #[allow(clippy::too_many_arguments)]
    fn vector_json(
        c: &Consts24,
        name: &str,
        h: u64,
        load_class: usize,
        coinbase: &[(u64, Word12)],
        matured_slots: &[u32],
        matured: &[(u64, Word12, Word12)],
        txs: &[WireTx],
        releases: &[tx_wire::WireReleaseGross],
        witnesses: &[tx_wire::WireBatchWitness],
        expect_nonzero_exec: bool,
        admissible: bool,
        reason: Option<&str>,
    ) -> String {
        use p3_field::PrimeField32;
        let producer = tx_wire::serialize_producer_body_batch_v2(coinbase, matured_slots, txs, releases, witnesses);
        let p = super::parse_block_body(c, &producer, h, matured, load_class)
            .unwrap_or_else(|e| panic!("production parse_block_body rejected vector {name}: {e:?}"));

        let msgs: Vec<Word12> = p.digits.iter().take(p.n_real).map(|d| mb::sig_message(c, d)).collect();
        assert_eq!(p.slots.len(), p.segs.len(), "{name}: one recorded slot per segment");
        let pis = public_inputs_fee_msgs_active_slots(
            c, &ZERO12, &ZERO12, p.emission, 21_000, &p.segs, &msgs, &p.active, &p.slots,
        );
        const OFF: usize = 3 * 12 + 6;
        let exec_root: Word12 = core::array::from_fn(|i| pis[OFF + i]);
        let bridge_digest = bridge_op_digest_of_slots(c, &p.segs, &p.active, &p.slots);

        if expect_nonzero_exec {
            assert!(exec_root.iter().any(|l| l.as_canonical_u32() != 0), "{name}: exec_root must not be ZERO12");
        }

        let mut txidx = vec![-1i64; p.n_real_segs];
        {
            let mut si = 0usize;
            if si < p.n_real_segs && matches!(p.segs[si].op, Op::CoinbaseInsert) { si += 1; }
            while si < p.n_real_segs && matches!(p.segs[si].op, Op::MaturedCoinbaseInsert) { txidx[si] = 0; si += 1; }
            for (ti, tx) in p.txs.iter().enumerate() {
                let n = tx.inputs.len() + tx.outputs.len() + usize::from(tx.lock.is_some() || tx.reg_params.is_some());
                for _ in 0..n { if si < p.n_real_segs { txidx[si] = (ti + 1) as i64; si += 1; } }
            }
            while si < p.n_real_segs { txidx[si] = p.txs.len() as i64; si += 1; }
        }

        let ops_json = p.segs[..p.n_real_segs]
            .iter()
            .enumerate()
            .filter(|(_, s)| op_type_of(&s.op) >= 0)
            .map(|(i, s)| {
                let ot = op_type_of(&s.op);
                let commitment = if ot <= 2 { wh(&commitment_of_12(c, s.amount, &s.owner, &s.salt)) } else { String::new() };
                let mint = match &s.op {
                    Op::BridgeLock => wh(&s.owner),
                    Op::BridgeRelease(nf, _) => wh(nf),
                    Op::BridgeRegister => wh(&s.owner),
                    _ => String::new(),
                };
                format!(
                    "{{ \"i\": {i}, \"op_type\": {ot}, \"tx_index\": {}, \"slot\": {}, \"commitment\": \"{commitment}\", \"mint\": \"{mint}\" }}",
                    txidx[i], p.slots[i]
                )
            })
            .collect::<Vec<_>>()
            .join(",\n      ");

        let matured_json = matured
            .iter()
            .zip(matured_slots.iter())
            .map(|((a, o, s), slot)| {
                format!("{{ \"slot\": {slot}, \"commitment\": \"{}\" }}", wh(&commitment_of_12(c, *a, o, s)))
            })
            .collect::<Vec<_>>()
            .join(", ");
        let effects_json = p.segs[..p.n_real_segs]
            .iter()
            .enumerate()
            .filter(|(_, s)| matches!(op_type_of(&s.op), 0 | 1 | 2 | 4))
            .map(|(i, s)| {
                let tag = if op_type_of(&s.op) == 0 { 1 } else { 0 };
                format!(
                    "{{ \"tag\": {tag}, \"commitment\": \"{}\", \"index\": {} }}",
                    wh(&commitment_of_12(c, s.amount, &s.owner, &s.salt)),
                    p.slots[i]
                )
            })
            .collect::<Vec<_>>()
            .join(",\n      ");

        let _ = coinbase;
        let reason_json = match reason {
            Some(s) => format!("\"{s}\""),
            None => "null".to_string(),
        };

        format!(
            "{{\n    \"name\": \"{name}\",\n    \"admissible\": {admissible},\n    \"inadmissible_reason\": {reason_json},\n    \
\"height\": {h},\n    \"load_class\": {load_class},\n    \"n_real_segs\": {ns},\n    \
\"matured\": [{matured_json}],\n    \"ops\": [\n      {ops_json}\n    ],\n    \
\"effects\": [\n      {effects_json}\n    ],\n    \
\"exec_root\": \"{er}\",\n    \"bridge_op_digest\": \"{bd}\",\n    \"body_hex\": \"{bh}\"\n  }}",
            ns = p.n_real_segs,
            er = wh(&exec_root),
            bd = wh(&bridge_digest),
            bh = tx_wire::hex(&relayed_body(coinbase, matured_slots, txs, releases, witnesses)),
        )
    }

    #[test]
    fn export_op_stream_differential_corpus() {
        use specie_prover::ring_w24::RING_SLOTS;
        use specie_prover::state_machine::EMISSION_INITIAL;
        let c = Consts24::frozen();
        let load_class = 128usize;
        let mut vectors: Vec<String> = Vec::new();

        {
            let mut r = Sm(0x05D1_FF01);
            let h: u64 = 200;
            let _domain = crate::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, h);
            let tx = signed(&c, &mut r, 50_000, 5, &[(49_998, 11)], |i, o| WireTx::v1(100, 1_000_000, i, o));
            let coinbase = vec![(EMISSION_INITIAL, r.word())];
            vectors.push(vector_json(&c, "single_v1_spend", h, load_class, &coinbase, &[], &[], &[tx], &[], &[], true, true, None));
        }

        {
            let mut r = Sm(0x6EEC_6001);
            let h: u64 = 200;
            let _domain = crate::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, h);
            let tx1 = signed(&c, &mut r, 50_000, 5, &[(24_999, 11), (24_999, 12)], |i, o| WireTx::v1(100, 1_000_000, i, o));
            let chain_id = tx_wire::wd(0x01);
            let tx2 = signed(&c, &mut r, 60_000, 6, &[(34_998, 13)], |i, o| {
                WireTx::bridge_lock(100, 1_000_000, i, o, LockFields { chain_id, a_lock: 25_000, mint_selector: 7, dest: tx_wire::wd(0xA0), nonce: tx_wire::wd(0xB0) })
            });
            let tx3 = signed(&c, &mut r, 60_000, 7, &[(59_900, 14)], |i, o| {
                use specie_prover::bridge_verify::ENVELOPE_VERSION_V1;
                WireTx::bridge_register(100, 1_000_000, i, o, RegParams {
                    burn_contract: tx_wire::wd(0xD0), anchor_genesis: tx_wire::wd(0xD8), recovery_rule: ZERO12,
                    release_vk_commit: tx_wire::wd(0xE0), envelope_version: ENVELOPE_VERSION_V1, staleness_window: 1008,
                })
            });
            let coinbase = vec![(EMISSION_INITIAL, r.word())];
            let mat_slot: u32 = 777;
            let matured = vec![(EMISSION_INITIAL, r.word(), specie_prover::hash::coinbase_salt_12(&c, h - RING_SLOTS as u64, 0))];
            vectors.push(vector_json(&c, "multi_tx_v1_v2_v3", h, load_class, &coinbase, &[mat_slot], &matured, &[tx1, tx2, tx3], &[], &[], true, false, Some("MultipleBridgeOps/BridgeTxNotLast")));
        }

        {
            let mut r = Sm(0x4E1_EA5E0);
            let h: u64 = 200;
            let _domain = crate::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, h);
            let tx = signed(&c, &mut r, 50_000, 5, &[(49_998, 11)], |i, o| WireTx::v1(100, 1_000_000, i, o));
            let release = tx_wire::WireReleaseGross { chain_id: tx_wire::wd(0x01), gross: 500_000, dest: tx_wire::wd(0xC0), nf: tx_wire::wd(0xF0), idx: 20 };
            let witness = tx_wire::WireBatchWitness { b_cnt: 1, proof_bytes: vec![0u8; 8], vk_bytes: vec![0u8; 8], param_words: core::array::from_fn(|_| ZERO12) };
            let coinbase = vec![(EMISSION_INITIAL, r.word())];
            vectors.push(vector_json(&c, "bridge_release_valid", h, load_class, &coinbase, &[], &[], &[tx], &[release], &[witness], true, true, None));
        }

        {
            let mut r = Sm(0x4E1_EA5E4);
            let h: u64 = 3;
            let _domain = crate::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, h);
            let tx = signed(&c, &mut r, 50_000, 5, &[(49_998, 11)], |i, o| WireTx::v1(100, 1_000_000, i, o));
            let release = tx_wire::WireReleaseGross { chain_id: tx_wire::wd(0x01), gross: 500_000, dest: tx_wire::wd(0xC0), nf: tx_wire::wd(0xF0), idx: 20 };
            let witness = tx_wire::WireBatchWitness { b_cnt: 1, proof_bytes: vec![0u8; 8], vk_bytes: vec![0u8; 8], param_words: core::array::from_fn(|_| ZERO12) };
            let coinbase = vec![(EMISSION_INITIAL, r.word())];
            let producer = tx_wire::serialize_producer_body_batch_v2(&coinbase, &[], &[tx], &[release], &[witness]);
            assert!(
                super::parse_block_body(&c, &producer, h, &[], load_class).err()
                    == Some(super::BodyParseError::RuleScreen(crate::fold_rc::RuleScreenSub::ReleaseAtRampHeight)),
                "ramp-height body carrying releases must be rejected, not silently suppressed",
            );
        }

        {
            let mut r = Sm(0x_7A75_0105);
            let h: u64 = 321;
            let _domain = crate::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, h);
            let txs: Vec<WireTx> = (0..5u32)
                .map(|k| signed(&c, &mut r, 40_000, 10 + k, &[(39_998, 50 + k)], |i, o| WireTx::v1(100, h + 1_000, i, o)))
                .collect();
            let coinbase = vec![(EMISSION_INITIAL, r.word())];
            vectors.push(vector_json(&c, "many_txs_5", h, load_class, &coinbase, &[], &[], &txs, &[], &[], true, true, None));
        }

        {
            let mut r = Sm(0x_A7_ED_0106);
            let h: u64 = 240;
            let _domain = crate::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, h);
            let tx = signed(&c, &mut r, 45_000, 9, &[(22_499, 31), (22_499, 32)], |i, o| WireTx::v1(100, h + 1_000, i, o));
            let coinbase = vec![(EMISSION_INITIAL, r.word())];
            let mat_slot: u32 = 333;
            let matured = vec![(EMISSION_INITIAL, r.word(), specie_prover::hash::coinbase_salt_12(&c, h - RING_SLOTS as u64, 0))];
            vectors.push(vector_json(&c, "matured_plus_spend", h, load_class, &coinbase, &[mat_slot], &matured, &[tx], &[], &[], true, true, None));
        }

        {
            let mut r = Sm(0xF0_02_B1A5);
            for k in 0..4u32 {
                let h: u64 = 50 + (r.u32() as u64 % 400);
                let _domain = crate::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, h);
                let n_out = 1 + (r.u32() % 3) as usize;
                let a_in = 40_000 + (r.u32() as u64 % 20_000);
                let per = (a_in - 100) / n_out as u64;
                let in_slot = 2 + (r.u32() % 50);
                let outs: Vec<(u64, u32)> = (0..n_out).map(|j| (per, 100 + k * 10 + j as u32)).collect();
                let tx = signed(&c, &mut r, a_in, in_slot, &outs, |i, o| WireTx::v1(100, h + 1_000, i, o));
                let coinbase = vec![(EMISSION_INITIAL, r.word())];
                vectors.push(vector_json(&c, &format!("fuzz_v1_{k}"), h, load_class, &coinbase, &[], &[], &[tx], &[], &[], true, true, None));
            }
        }

        let out = format!(
            "{{\n  \"_comment\": \"PRODUCTION Rust parse_block_body -> ordered op stream -> executionRoot + bridge_op_digest. The node-side op_stream_differential_tests.cpp decodes the SAME body_hex and must reproduce every field. Generated by op_stream_diff_export in prover/fold/specie-fold/src/prove.rs; regenerate with: cargo test -p specie-fold --features test-seams export_op_stream_differential_corpus.\",\n  \"vectors\": [\n  {}\n  ]\n}}\n",
            vectors.join(",\n  ")
        );
        let dst = format!("{}/../../../formal/kat/op_stream_kats.json", env!("CARGO_MANIFEST_DIR"));
        std::fs::write(&dst, out).unwrap();
        println!("wrote {dst} ({} vectors)", vectors.len());
    }
}
