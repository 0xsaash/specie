//! The stateless fold core: the chain-independent half of the recursive-IVC fold prover.
//!
//! `FoldCore` holds only constants that are a pure function of the bake (ring depth, FRI mode, circuit
//! code): the classed cyclic fold circuit, sample proofs, bridge samples and genesis roots. It never
//! holds the running state trees; the stateful adapter (`FoldProver` in `prove.rs`) keeps those and
//! hands the core a `WitnessBundle`.
//! `FoldCore::new` performs the one-time bake and derives the fold VK, which is a consensus constant
//! pinned by `fold_vk_pin`. `FoldCore::fold` proves one block from a previous aggregate, a header,
//! a body and a bundle. The module is not named `core`, to avoid shadowing the `core` crate.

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
use specie_prover::poseidon2_w24::Word12;
use specie_prover::ring_w24::CoinbaseRing;

use crate::bundle::{BundleDecodeError, WitnessBundle, STATE_DEPTH};
use crate::fold_rc::FoldFailReason;
use crate::prove::{GenesisConstants, ParsedBlock, ProveError};

use crate::*;

/// Chain-independent constants of the fold prover, derived once from the bake inputs.
pub struct FoldCore {
    pub(crate) cyc: CircuitData<KoalaBear, C, D, NHO>,
    pub(crate) tgts: CycCanonClassedTargets,
    pub(crate) class_sample_proofs: Vec<ProofWithPublicInputs<KoalaBear, C, D, NHO>>,
    pub(crate) work_proofs: RefCell<HashMap<u32, ProofWithPublicInputs<KoalaBear, C, D, NHO>>>,
    pub(crate) dummy_bridge_agg: ProofWithPublicInputs<KoalaBear, C, D, NHO>,
    pub(crate) reg_genesis: Word12,
    pub(crate) null_genesis: Word12,
    pub(crate) network_id: u32,
    pub(crate) state_genesis: Word12,
    pub(crate) burn_common: CommonCircuitData<KoalaBear, D, NHO>,
    pub(crate) ring_depth: usize,
}

const AGG_RW: usize = 12;
const AGG_GW: usize = 16;
const AGG_QI_OFF: usize = 2 * AGG_RW + 3 * AGG_GW + 1;
const AGG_R_LATEST: usize = AGG_RW;
const AGG_ID_LATEST: usize = 2 * AGG_RW + AGG_GW;
const AGG_Q_LATEST: usize = AGG_QI_OFF + AGG_RW;
pub const AGG_REG_LATEST: usize = AGG_QI_OFF + 3 * AGG_RW;
const AGG_NULL_LATEST: usize = AGG_QI_OFF + 5 * AGG_RW;
/// Minimum public-input count of a well-shaped aggregate; callers must check it before indexing.
pub const AGG_MIN_PIS: usize = AGG_NULL_LATEST + AGG_RW;


// plonky2 `prove` does not re-check the native welds, so an inconsistent witness would yield an
// invalid aggregate with a success code; these checks reject it before proving.
fn precheck_header_canonicity(
    c: &specie_prover::poseidon2_w24::Consts24,
    prev_pis: Option<&[KoalaBear]>,
    hdr: &specie_prover::header::Header,
    bundle: &WitnessBundle,
) -> Result<(), FoldFailReason> {
    use crate::fold_rc::HeaderCanonSub;
    use specie_prover::air::block_tx24::root_from_path;
    let hashpow = hdr.pow_hash(c).ok_or(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::Pow))?;
    let target =
        specie_prover::header::target_from_nbits(hdr.n_bits).ok_or(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::Pow))?;
    if !specie_prover::header::meets_target(&hashpow, &target) {
        return Err(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::Pow));
    }
    if let Some(pis) = prev_pis {
        if pis.len() < AGG_MIN_PIS {
            return Err(FoldFailReason::SRootMismatch);
        }
        let hp = crate::pipeline::id_groups_kb(&hdr.hash_prev);
        let prev_id_latest: [KoalaBear; AGG_GW] = core::array::from_fn(|g| pis[AGG_ID_LATEST + g]);
        if hp != prev_id_latest {
            return Err(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::HashPrev));
        }
        let slot = bundle.ring_slot.index as u64;
        let q_old = root_from_path(c, &bundle.ring_slot.leaf_old, &bundle.ring_slot.siblings, slot);
        let prev_q_latest: Word12 = core::array::from_fn(|i| pis[AGG_Q_LATEST + i]);
        if q_old != prev_q_latest {
            return Err(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::RingQEntry));
        }
    }
    Ok(())
}

pub(crate) fn agg_latest_roots(prev_pis: &[KoalaBear]) -> Option<(Word12, Word12, Word12)> {
    if prev_pis.len() < AGG_MIN_PIS {
        return None;
    }
    let w = |off: usize| -> Word12 { core::array::from_fn(|i| prev_pis[off + i]) };
    Some((w(AGG_R_LATEST), w(AGG_REG_LATEST), w(AGG_NULL_LATEST)))
}

pub(crate) fn witnesses_from_bundle(
    c: &specie_prover::poseidon2_w24::Consts24,
    depth: usize,
    segs: &[specie_prover::air::block_tx24::Seg],
    active: &[bool],
    s_paths: &[crate::bundle::AuthPath],
    r_old: Word12,
    r_new_claim: Word12,
) -> Result<Vec<specie_prover::air::block_tx24::SegWitness>, crate::fold_rc::FoldFailReason> {
    use crate::fold_rc::FoldFailReason;
    use specie_prover::air::block_tx24::{reconstruct_live_sibs, SegWitness};
    use p3_field::PrimeField32;

    let dbg = std::env::var("SPECIE_FOLD_DEBUG").is_ok();
    let hx = |w: &Word12| -> String { w.iter().map(|x| format!("{:08x}", x.as_canonical_u32())).collect() };

    if s_paths.len() != segs.len() {
        if dbg {
            eprintln!(
                "[fold_bundle rc-10] BundleDecode(CountExceedsBound): S-stream SHAPE mismatch — s_paths.len()={} != segs.len()={} \
                 (the bundle is CLASS-PADDED: one S_entry per seg, segs.len() == MAX_SEGS = 8·load_class−1, incl. the \
                 coinbase seg[0] + inactive padding). r_old={} r_new_claim(header.stateRoot)={}",
                s_paths.len(), segs.len(), hx(&r_old), hx(&r_new_claim)
            );
        }
        return Err(FoldFailReason::BundleDecode(BundleDecodeError::CountExceedsBound));
    }
    let paths: Vec<(u64, Word12, Vec<Word12>)> =
        s_paths.iter().map(|p| (p.index, p.leaf, p.siblings.clone())).collect();
    let (live, implied) = match reconstruct_live_sibs(c, depth, segs, active, &paths, Some(r_old)) {
        Ok(v) => v,
        Err(e) => {
            if dbg {
                eprintln!("[fold_bundle rc13] StateRootUnreachable: reconstruct_live_sibs failed ({e:?}) — an S-entry \
                           path is inconsistent with r_old={} (bundle S-stream not anchored on the entering root?)", hx(&r_old));
            }
            return Err(FoldFailReason::StateRootUnreachable);
        }
    };
    let implied_r_new = implied.unwrap_or(r_old);
    if implied_r_new != r_new_claim {
        if dbg {
            eprintln!(
                "[fold_bundle rc13] StateRootUnreachable: implied R′ != header.stateRoot.\n  \
                 r_old(entering)      = {}\n  implied R′(reconstructed) = {}\n  header.stateRoot     = {}\n  \
                 ⇒ for an empty-S block implied R′ == r_old, so this means r_old (the daemon base genesis = the \
                 FoldProver.genesis_root pin) diverges from the node's R_GENESIS, OR a state op changed R′ unexpectedly.",
                hx(&r_old), hx(&implied_r_new), hx(&r_new_claim)
            );
        }
        return Err(FoldFailReason::StateRootUnreachable);
    }
    Ok(paths
        .iter()
        .zip(live)
        .map(|((idx, leaf, rp), ls)| SegWitness {
            idx: *idx,
            rprev_leaf: *leaf,
            rp_sibs: rp.clone(),
            live_sibs: ls,
        })
        .collect())
}

pub(crate) fn ring_statement_from_slot(
    c: &specie_prover::poseidon2_w24::Consts24,
    ring_slot: &crate::bundle::RingSlot,
    coinbase_leaf: &Word12,
) -> (Vec<KoalaBear>, Word12) {
    use specie_prover::air::block_tx24::root_from_path;
    let slot = ring_slot.index as u64;
    let sibs = &ring_slot.siblings;
    let q = root_from_path(c, &ring_slot.leaf_old, sibs, slot);
    let q_new = root_from_path(c, coinbase_leaf, sibs, slot);
    let statement = specie_prover::air::ring24::public_inputs(&ring_slot.leaf_old, coinbase_leaf, &q, &q_new, slot);
    (statement, q_new)
}

pub(crate) fn entering_height(prev_agg: Option<&ProofWithPublicInputs<KoalaBear, C, D, NHO>>) -> u64 {
    use p3_field::PrimeField32;
    match prev_agg {
        Some(prev) => prev.public_inputs[2 * AGG_RW + 3 * AGG_GW].as_canonical_u32() as u64 + 1,
        None => 1,
    }
}

pub fn nbits_from_pow_words(words: &[[KoalaBear; 12]]) -> u32 {
    use p3_field::PrimeField32;
    use specie_prover::header::PW_OFF_NBITS;
    let lo = words[PW_OFF_NBITS / 12][PW_OFF_NBITS % 12].as_canonical_u32();
    let hi = words[(PW_OFF_NBITS + 1) / 12][(PW_OFF_NBITS + 1) % 12].as_canonical_u32();
    lo | (hi << 16)
}

pub fn set_ring_witness(
    pw: &mut PartialWitness<KoalaBear>,
    t: &crate::canonicity::BenchRingTargets,
    ring_pis: &[KoalaBear],
    sibs: &[Word12],
) {
    const RW: usize = 12;
    assert!(ring_pis.len() >= t.statement.len(),
        "ring wrap exposes {} PIs, fewer than the {} the statement needs", ring_pis.len(), t.statement.len());
    assert_eq!(t.siblings.len(), RW * sibs.len(), "sibling count is not the circuit's depth");
    for (&tg, &v) in t.statement.iter().zip(ring_pis.iter()) { pw.set_target(tg, v); }
    for (&tg, &v) in t.siblings.iter().zip(sibs.iter().flatten()) { pw.set_target(tg, v); }
}

pub fn set_work_witness(
    pw: &mut PartialWitness<KoalaBear>,
    t: &crate::work_inline_lab::WorkTargets,
    n_bits: u32,
) {
    use specie_prover::air::work24;
    let target = specie_prover::header::target_from_nbits(n_bits)
        .expect("the header's nBits must decode to a target");
    let work = specie_prover::mmr::work_from_target(&target);
    let trace = work24::build_trace(&target, &work, 1);
    let values = work24::public_inputs(&target, &work);
    assert_eq!((t.row.len(), t.statement.len()), (trace.values.len(), values.len()),
        "the inline work row/statement do not match the AIR's trace and PIs");
    for (&tg, &v) in t.row.iter().zip(&trace.values) { pw.set_target(tg, v); }
    for (&tg, &v) in t.statement.iter().zip(&values) { pw.set_target(tg, v); }
}

/// Wrapper row-count bound: 23 challenges give 137.74 bits at 2^19 rows (the
/// soundness analysis computes the wrapper terms at the block wrapper's real
/// row count), so no wrapper or component circuit the fold verifies may exceed
/// it. Asserted at key build.
pub const MAX_WRAPPER_ROWS_LOG2: usize = 19;

pub(crate) fn assert_wrapper_rows_bounded(label: &str, degree_bits: usize) {
    assert!(
        degree_bits <= MAX_WRAPPER_ROWS_LOG2,
        "{label} wrapper has 2^{degree_bits} rows, above the 2^{MAX_WRAPPER_ROWS_LOG2} bound the 137.74-bit term is computed at"
    );
}

impl FoldCore {
    /// Bakes the core and returns it with the genesis-rooted identity bridge aggregate.
    pub fn new(fri_mode: u32, ring_depth: usize) -> (Self, ProofWithPublicInputs<KoalaBear, C, D, NHO>) {
        if let Err(existing) = set_fri_mode(fri_mode) {
            panic!(
                "FoldCore::new requested fri_mode={fri_mode}, but FRI mode is already frozen to {existing}"
            );
        }

        let _bake_dom = crate::TraceDomainGuard::set(specie_prover::signing_domain::Network::Mainnet, 1);

        let classes = SIG_CLASSES;
        let mut class_commons = Vec::with_capacity(classes.len());
        let mut block_wrap_vds = Vec::with_capacity(classes.len());
        let mut class_sample_proofs = Vec::with_capacity(classes.len());
        let mut canonical_preproc: Vec<[KoalaBear; 8]> = Vec::with_capacity(classes.len());
        for &segs in &classes {
            let sample = crate::sample_cache::load_class(segs, fri_mode, ring_depth);
            canonical_preproc.push(sample.preprocessed_commitment());
            class_commons.push(sample.common);
            block_wrap_vds.push(sample.verifier);
            class_sample_proofs.push(sample.proof);
        }
        let work_bundle = make_work24_bundle(HP_NBITS);
        let (work_data, work_proof) = wrap_real_work24(&work_bundle);

        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        let (ring_data, _ring_sample, ring_canonical_preproc) = {
            let sample_leaf: Word12 = core::array::from_fn(|i| specie_prover::poseidon2::F::new(i as u32 + 1));
            let (bundle, _q_new) = ring_wrap_bundle(&c, &CoinbaseRing::new_with_depth(c.clone(), ring_depth), core::slice::from_ref(&sample_leaf), 0);
            let rcp: [KoalaBear; 8] = bundle.proof.commitments.preprocessed.into();
            let (rd, rs) = wrap_real_ring24(&bundle);
            (rd, rs, rcp)
        };

        let class_set = ClassSet {
            block_wrap_vds,
            work_wrap_vd: work_data.verifier_only.clone(),
            ring_wrap_vd: ring_data.verifier_only.clone(),
            canonical_preproc,
            ring_canonical_preproc,
        };

        let reg_genesis = specie_prover::registry_w24::Registry::seeded().root(&c);
        let null_genesis = specie_prover::nullifier_w24::Nullifier::seeded().root(&c);
        let state_genesis = specie_prover::indexed_tree_w24::BlockStateTree::new(c.clone(), STATE_DEPTH).root();
        let burn_common = crate::pipeline::canonical_batch_burn_common();
        let uniform_bridge = crate::pipeline::bridge_block_compressed_circuit();
        let dummy_bridge_agg = crate::pipeline::dummy_bridge_block_compressed_proof().clone();
        let bridge = crate::canonicity::BridgeClassedInputs {
            agg_common: &uniform_bridge.data.common,
            agg_vd: &uniform_bridge.data.verifier_only,
            reg_genesis,
            null_genesis,
        };

        let mut dummy_candidates = class_commons.clone();
        dummy_candidates.push(work_data.common.clone());
        dummy_candidates.push(ring_data.common.clone());
        dummy_candidates.push(uniform_bridge.data.common.clone());
        for (i, common) in class_commons.iter().enumerate() {
            assert_wrapper_rows_bounded(&format!("block-wrap class {}", classes[i]), common.degree_bits());
        }
        assert_wrapper_rows_bounded("work wrap", work_data.common.degree_bits());
        assert_wrapper_rows_bounded("ring wrap", ring_data.common.degree_bits());
        assert_wrapper_rows_bounded("bridge block wrap", uniform_bridge.data.common.degree_bits());
        assert_wrapper_rows_bounded("batch burn", burn_common.degree_bits());
        let (cyc, tgts) = crate::fold_cache::load_or_bake_fixed_point(fri_mode, ring_depth, dummy_candidates, || {
            derive_fold_fixed_point_classed(&class_commons, &work_data.common, &ring_data.common, &class_set, ring_depth, Some(&bridge))
        });

        let mut work_proofs = HashMap::new();
        work_proofs.insert(HP_NBITS, work_proof);
        let core = FoldCore {
            cyc, tgts, class_sample_proofs, work_proofs: RefCell::new(work_proofs),
            dummy_bridge_agg: dummy_bridge_agg.clone(),
            reg_genesis, null_genesis, state_genesis, burn_common, ring_depth,
            network_id: specie_prover::signing_domain::Network::Regtest.network_id(),
        };
        (core, dummy_bridge_agg)
    }

    pub(crate) fn work_proof_for(&self, n_bits: u32) -> Result<ProofWithPublicInputs<KoalaBear, C, D, NHO>, ProveError> {
        if let Some(p) = self.work_proofs.borrow().get(&n_bits) {
            return Ok(p.clone());
        }
        let (_data, proof) = crate::pipeline::try_wrap_real_work24(&make_work24_bundle(n_bits)).map_err(|e| {
            match e {
                crate::pipeline::WrapProveError::Transient => ProveError::ProveFailedTransient,
                crate::pipeline::WrapProveError::OodMismatch | crate::pipeline::WrapProveError::Failed => {
                    ProveError::ProveFailed
                }
            }
        })?;
        self.work_proofs.borrow_mut().insert(n_bits, proof.clone());
        Ok(proof)
    }

    pub(crate) fn dummy_bridge_agg(&self) -> ProofWithPublicInputs<KoalaBear, C, D, NHO> {
        self.dummy_bridge_agg.clone()
    }

    fn build_real_bridge_aggregate(
        &self,
        bws: &[crate::bundle::BridgeWitness],
        txs: &[specie_prover::tx_wire::WireTx],
        body: &[u8],
        height: u64,
        reg_in: &Word12,
        null_in: &Word12,
    ) -> Result<ProofWithPublicInputs<KoalaBear, C, D, NHO>, FoldFailReason> {
        use crate::bundle::BridgeWitness;
        use crate::pipeline::{wrap_bridge_block_compressed_cached, ReleaseBatchSlot};
        use specie_prover::air::bridge_block24::{
            BridgeBlockWitness, BridgeLockWitness, BridgeOpWitness, BridgeRegisterWitness,
            BridgeReleaseWitness, MAX_BATCHES,
        };
        use specie_prover::poseidon2_w24::ZERO12;
        use specie_prover::registry_w24::Entry as RegEntry;

        let unreach = || FoldFailReason::StateRootUnreachable;
        let mismatch = || FoldFailReason::BundleDecode(BundleDecodeError::BridgeWitnessMismatch);
        let to_entry = |e: &crate::bundle::RegEntry| RegEntry {
            chain_id: e.chain_id,
            anchor_state: e.anchor_state,
            mono: e.mono,
            balance: e.balance,
            next_index: e.next_index,
            next_value: e.next_value,
        };
        let bits_of = |idx: u64| -> Vec<bool> { (0..STATE_DEPTH).map(|l| ((idx >> l) & 1) == 1).collect() };

        let (.., wire_releases, wire_batches) =
            specie_prover::tx_wire::deserialize_producer_body_batch_v2(body).ok_or_else(mismatch)?;
        if height <= specie_prover::state_machine::AGG_LAG && (!wire_releases.is_empty() || !wire_batches.is_empty()) {
            return Err(mismatch());
        }
        if wire_batches.len() > MAX_BATCHES {
            return Err(mismatch());
        }

        let mut decoded_batches: Vec<(
            plonky2::plonk::circuit_data::VerifierOnlyCircuitData<C, D, NHO>,
            ProofWithPublicInputs<KoalaBear, C, D, NHO>,
            [Word12; 5],
        )> = Vec::with_capacity(wire_batches.len());
        let mut rel_to_batch: Vec<usize> = Vec::with_capacity(wire_releases.len());
        for (m, wb) in wire_batches.iter().enumerate() {
            let (vo, pf) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let vo = crate::vk::decode_verifier_only_canonical(&wb.vk_bytes)?;
                let pf = crate::encoding::decode_proof_canonical(&wb.proof_bytes, &self.burn_common)?;
                Some((vo, pf))
            }))
            .ok()
            .flatten()
            .ok_or_else(unreach)?;
            decoded_batches.push((vo, pf, wb.param_words));
            for _ in 0..wb.b_cnt {
                rel_to_batch.push(m);
            }
        }
        if rel_to_batch.len() != wire_releases.len() {
            return Err(mismatch());
        }

        let mut ops: Vec<BridgeOpWitness> = Vec::with_capacity(bws.len());
        let mut bw_iter = bws.iter();

        for (i, tx) in txs.iter().enumerate() {
            let txi = (i as u32) + 1;
            if let Some(lk) = &tx.lock {
                let BridgeWitness::Lock(rp) = bw_iter.next().ok_or_else(mismatch)? else {
                    return Err(mismatch());
                };
                if rp.entry.chain_id != lk.chain_id {
                    return Err(mismatch());
                }
                let entry_old = to_entry(&rp.entry);
                let mut entry_new = entry_old.clone();
                entry_new.balance = entry_old.balance.checked_add(lk.a_lock).ok_or_else(unreach)?;
                ops.push(BridgeOpWitness::Lock(BridgeLockWitness {
                    tx_index: txi,
                    a_lock: lk.a_lock,
                    mint_selector: lk.mint_selector,
                    dest: lk.dest,
                    nonce: lk.nonce,
                    entry_old,
                    entry_new,
                    reg_sibs: rp.siblings.clone(),
                    reg_bits: bits_of(rp.index),
                }));
            } else if let Some(rp) = &tx.reg_params {
                let BridgeWitness::Register(sp) = bw_iter.next().ok_or_else(mismatch)? else {
                    return Err(mismatch());
                };
                let pw: [Word12; 5] = rp.param_words().try_into().map_err(|_| mismatch())?;
                ops.push(BridgeOpWitness::Register(BridgeRegisterWitness {
                    tx_index: txi,
                    param_words: pw,
                    low_old: to_entry(&sp.low.entry),
                    low_sibs: sp.low.siblings.clone(),
                    low_bits: bits_of(sp.low.index),
                    alloc_idx: sp.new_index as u32,
                    app_sibs: sp.new_siblings.clone(),
                    app_bits: bits_of(sp.new_index),
                    prev_leaf: sp.prev.leaf,
                    prev_sibs: sp.prev.siblings.clone(),
                }));
            }
        }

        let rel_txi = txs.len() as u32;
        for (j, rel) in wire_releases.iter().enumerate() {
            let BridgeWitness::Release { reg, null } = bw_iter.next().ok_or_else(mismatch)? else {
                return Err(mismatch());
            };
            if reg.entry.chain_id != rel.chain_id {
                return Err(mismatch());
            }
            let net = specie_prover::state_machine::release_net(height, rel.gross).ok_or_else(unreach)?;
            let reg_old = to_entry(&reg.entry);
            let mut reg_new = reg_old.clone();
            reg_new.balance = reg_old.balance.checked_sub(rel.gross).ok_or_else(unreach)?;
            let m = rel_to_batch[j];
            ops.push(BridgeOpWitness::Release(BridgeReleaseWitness {
                tx_index: rel_txi,
                coin_slot: rel.idx,
                gross_amount: rel.gross,
                net_amount: net,
                dest: rel.dest,
                nf: rel.nf,
                batch_slot: m,
                param_words: decoded_batches[m].2,
                reg_old,
                reg_new,
                reg_sibs: reg.siblings.clone(),
                reg_bits: bits_of(reg.index),
                null_low_v: null.low.low_key,
                null_low_next_val: null.low.low_next_value,
                null_low_next_idx: null.low.low_next_index as u32,
                null_low_sibs: null.low.siblings.clone(),
                null_low_bits: bits_of(null.low.low_index),
                null_alloc_idx: null.new_index as u32,
                null_app_sibs: null.new_siblings.clone(),
                null_app_bits: bits_of(null.new_index),
                null_prev_leaf: null.prev.leaf,
                null_prev_sibs: null.prev.siblings.clone(),
            }));
        }

        if bw_iter.next().is_some() {
            return Err(mismatch());
        }

        let wit = BridgeBlockWitness { height,
            reg_in: *reg_in,
            null_in: *null_in,
            bd_in: ZERO12,
            ops,
        };
        let slots: [Option<ReleaseBatchSlot<'_>>; 4] = core::array::from_fn(|m| {
            decoded_batches.get(m).map(|(vo, pf, _)| ReleaseBatchSlot {
                verifier_only: vo,
                proof: pf,
            })
        });
        let (_data, proof) = wrap_bridge_block_compressed_cached(&wit, &slots).map_err(|e| {
            if e.starts_with("TRANSIENT:") {
                FoldFailReason::ProveFailedTransient
            } else {
                unreach()
            }
        })?;
        Ok(proof)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn prove_step(
        &self,
        prev: Option<&ProofWithPublicInputs<KoalaBear, C, D, NHO>>,
        block_wrap_proof: &ProofWithPublicInputs<KoalaBear, C, D, NHO>,
        ring_statement: &[KoalaBear],
        ring_path: &[Word12],
        header_pow_words: &[[KoalaBear; 12]],
        class_index: usize,
        genesis: Option<GenesisConstants<'_>>,
        bridge_agg: &ProofWithPublicInputs<KoalaBear, C, D, NHO>,
        identity_guard: Option<(Word12, Word12)>,
    ) -> Result<ProofWithPublicInputs<KoalaBear, C, D, NHO>, ProveError> {
        use specie_prover::state_machine::BASE_FEE_GENESIS;
        const RW: usize = 12;
        const GW: usize = 16;
        let qi_off = 2 * RW + 3 * GW + 1;
        let bf_inner_off = qi_off + 6 * RW;
        let q_genesis = specie_prover::ring_w24::q_genesis_at(
            &specie_prover::poseidon2_w24::Consts24::frozen(),
            self.ring_depth,
        );
        if class_index >= self.tgts.class_sel.len() {
            return Err(ProveError::ClassOutOfRange);
        }
        if prev.is_none() != genesis.is_some() {
            return Err(ProveError::BaseFoldMismatch);
        }

        let gid_groups: [KoalaBear; GW] = match (prev, genesis) {
            (None, Some((_, genesis_id))) => id_groups_kb(genesis_id),
            (Some(p), None) => core::array::from_fn(|g| p.public_inputs[2 * RW + g]),
            _ => return Err(ProveError::BaseFoldMismatch),
        };
        let net_rows: Vec<(u32, [KoalaBear; GW])> = crate::network_pins::genesis_network_table()
            .into_iter()
            .filter_map(|(n, h)| {
                let id: [u8; 32] = crate::network_pins::dehex(h?).try_into().expect("a 32-byte pin");
                Some((n.network_id(), id_groups_kb(&id)))
            })
            .collect();
        let net_row = net_rows
            .iter()
            .position(|(_, g)| *g == gid_groups)
            .ok_or(ProveError::UnpinnedGenesis)?;
        let net_id = net_rows[net_row].0;
        if net_id != self.network_id {
            return Err(ProveError::NetworkMismatch);
        }
        if block_network_id(&block_wrap_proof.public_inputs) != Some(net_id) {
            return Err(ProveError::BlockNetworkMismatch);
        }

        let t = &self.tgts;
        let mut pw = PartialWitness::<KoalaBear>::new();

        match prev {
            None => {
                let (genesis_root, genesis_id) = genesis.ok_or(ProveError::MissingGenesis)?;
                let gid_groups = id_groups_kb(genesis_id);
                pw.set_bool_target(t.condition, false);
                pw.set_proof_with_pis_target::<C, D, NHO>(
                    &t.inner,
                    &cyclic_base_proof(
                        &t.common,
                        &self.cyc.verifier_only,
                        (0..RW)
                            .map(|i| (i, genesis_root[i]))
                            .chain((0..GW).map(|g| (2 * RW + g, gid_groups[g])))
                            .chain((0..RW).map(|i| (qi_off + i, q_genesis[i])))
                            .chain((0..RW).map(|i| (qi_off + 2 * RW + i, self.reg_genesis[i])))
                            .chain((0..RW).map(|i| (qi_off + 4 * RW + i, self.null_genesis[i])))
                            .chain(std::iter::once((bf_inner_off, {
                                use p3_field::AbstractField;
                                KoalaBear::from_canonical_u64(BASE_FEE_GENESIS)
                            })))
                            .chain((0..crate::canonicity::NET_LIMBS).map(|l| {
                                use p3_field::AbstractField;
                                let v = if l == 0 { net_id & 0xffff } else { net_id >> 16 };
                                (crate::canonicity::NET_OFF_CLASSED + l, KoalaBear::from_canonical_u32(v))
                            }))
                            .collect(),
                    ),
                );
            }
            Some(prev_proof) => {
                pw.set_bool_target(t.condition, true);
                pw.set_proof_with_pis_target(&t.inner, prev_proof);
            }
        }
        pw.set_verifier_data_target(&t.verifier_data_target, &self.cyc.verifier_only);

        set_ring_witness(
            &mut pw, &t.ring, ring_statement,
            ring_path,
        );

        if let Some(ba) = &t.bridge_agg {
            let _ = identity_guard;
            pw.set_proof_with_pis_target(ba, bridge_agg);
        }

        for (i, s) in t.class_sel.iter().enumerate() {
            pw.set_bool_target(*s, i == class_index);
        }
        for (i, s) in t.net_sel.iter().enumerate() {
            pw.set_bool_target(*s, i == net_row);
        }
        for (i, slot) in t.class_blocks.iter().enumerate() {
            if i == class_index {
                pw.set_proof_with_pis_target(slot, block_wrap_proof);
            }
        }

        use p3_field::PrimeField32;
        use specie_prover::header::PW_OFF_NBITS;
        let n_bits = nbits_from_pow_words(header_pow_words);
        set_work_witness(&mut pw, &t.work, n_bits);
        for (i, wd12) in header_pow_words.iter().enumerate() {
            for (k, &limb) in wd12.iter().enumerate() {
                pw.set_target(t.pow_words[i * 12 + k], limb);
            }
        }

        {
            use p3_field::PrimeField32;
            use specie_prover::air::block_tx24::{PI_PARENT_BF, PI_PARENT_LD, PI_PARENT_PL};
            let expect = match prev { None => (BASE_FEE_GENESIS, 0u64, 0u64), Some(p) => parent_triple_of_agg(p) };
            let pis = &block_wrap_proof.public_inputs;
            let got = (
                pis[PI_PARENT_BF].as_canonical_u32() as u64 | ((pis[PI_PARENT_BF + 1].as_canonical_u32() as u64) << 16),
                pis[PI_PARENT_PL].as_canonical_u32() as u64,
                pis[PI_PARENT_LD].as_canonical_u32() as u64,
            );
            if got != expect {
                return Err(ProveError::ParentTripleMismatch);
            }
        }

        let proof = self.cyc.prove(pw).map_err(|e| {
            if crate::is_transient_prover_err!(e) {
                ProveError::ProveFailedTransient
            } else {
                ProveError::ProveFailed
            }
        })?;
        check_cyclic_proof_verifier_data(&proof, &self.cyc.verifier_only, &self.cyc.common)
            .map_err(|_| ProveError::BindingFailed)?;
        Ok(proof)
    }

    /// Proves and folds one block from a node-supplied previous aggregate, header, body and bundle.
    #[allow(clippy::too_many_arguments)]
    pub fn fold(
        &self,
        prev_agg: Option<&ProofWithPublicInputs<KoalaBear, C, D, NHO>>,
        header: &[u8; HEADER_LEN],
        body: &[u8],
        bundle: &WitnessBundle,
        load_class: usize,
        r_genesis: Option<Word12>,
    ) -> Result<ProofWithPublicInputs<KoalaBear, C, D, NHO>, FoldFailReason> {
        use p3_field::PrimeField32;
        use specie_prover::air::block_tx24::{public_inputs_fee_msgs_active, BlockAir, Op};
        use specie_prover::air::block_wots24::{build_trace_wots_from_witnesses, BlockWotsAir, XmssWitness, WOTS_WIDTH};
        use specie_prover::air::multi_wots_batch24 as mb;
        use specie_prover::hash::commitment_of_12;

        let net = specie_prover::signing_domain::Network::from_id(self.network_id)
            .ok_or(FoldFailReason::ProveFailedDeterministic)?;
        let _dom = crate::TraceDomainGuard::set(net, entering_height(prev_agg));

        let c = specie_prover::poseidon2_w24::Consts24::frozen();
        let noncanon = || FoldFailReason::BundleDecode(BundleDecodeError::NonCanonical);

        let (r_old, reg_latest, null_latest, h, genesis_id) = match prev_agg {
            Some(prev) => {
                let (r_old, reg_latest, null_latest) =
                    agg_latest_roots(&prev.public_inputs).ok_or(FoldFailReason::SRootMismatch)?;
                let h = entering_height(prev_agg);
                (r_old, reg_latest, null_latest, h, None)
            }
            None => {
                let r_gen = r_genesis.ok_or(FoldFailReason::SRootMismatch)?;
                let gid: [u8; 32] = header[4..36].try_into().map_err(|_| noncanon())?;
                if std::env::var("SPECIE_FOLD_DEBUG").is_ok() {
                    use p3_field::PrimeField32;
                    let hx: String = r_gen.iter().map(|x| format!("{:08x}", x.as_canonical_u32())).collect();
                    eprintln!("[fold_bundle BASE] entering genesis r_old(genesis_root pin)={hx} reg_genesis/null_genesis carried; must == the node RGenesisStateRootBytes()");
                }
                (r_gen, self.reg_genesis, self.null_genesis, 1u64, Some(gid))
            }
        };

        let hdr = specie_prover::header::Header::deserialize(header);
        let r_new_claim = specie_prover::tx_wire::word_from_bytes_checked_12(&hdr.state_root).ok_or_else(noncanon)?;
        let q_new_claim = specie_prover::tx_wire::word_from_bytes_checked_12(&hdr.ring_root).ok_or_else(noncanon)?;
        let pow_words = hdr.pow_words().ok_or_else(noncanon)?;
        let base_fee = hdr.base_fee;

        precheck_header_canonicity(&c, prev_agg.map(|p| p.public_inputs.as_slice()), &hdr, bundle)?;

        let class_index = SIG_CLASSES
            .iter()
            .position(|&cl| cl == load_class)
            .ok_or(FoldFailReason::RuleScreenDisagreement(crate::fold_rc::RuleScreenSub::LoadClassInvalid))?;

        let matured: Vec<(u64, Word12, Word12)> =
            bundle.matured.iter().map(|m| (m.amount, m.owner, m.salt)).collect();
        let ParsedBlock {
            emission, coinbase, txs, releases, segs, sigmas, digits, kps, auths, leaf_indices, kp_trees,
            n_real, n_real_segs: _, active, txfe, slots,
        } = crate::prove::parse_block_body(&c, body, h, &matured, load_class).map_err(|e| match e {
            crate::prove::BodyParseError::WireDecode => FoldFailReason::BundleDecode(BundleDecodeError::Truncated),
            crate::prove::BodyParseError::RuleScreen(sub) => FoldFailReason::RuleScreenDisagreement(sub),
        })?;

        if coinbase.is_empty() || coinbase.len() > specie_prover::state_machine::MAXCB {
            return Err(FoldFailReason::RuleScreenDisagreement(
                crate::fold_rc::RuleScreenSub::CoinbaseCountOutOfRange,
            ));
        }

        let n_locks = txs.iter().filter(|t| t.lock.is_some()).count();
        let n_regs = txs.iter().filter(|t| t.reg_params.is_some()).count();
        let n_bridge_ops = specie_prover::registry_w24::bridge_op_count(n_locks, n_regs, releases.len());
        if !specie_prover::registry_w24::within_bridge_op_ceiling(n_locks, n_regs, releases.len()) {
            return Err(FoldFailReason::RuleScreenDisagreement(
                crate::fold_rc::RuleScreenSub::BridgeOpCeilingExceeded,
            ));
        }
        if n_bridge_ops != bundle.bridge.len() {
            return Err(FoldFailReason::BundleDecode(BundleDecodeError::BridgeWitnessMismatch));
        }
        let mut bw_idx = 0usize;
        for tx in &txs {
            if let Some(lk) = &tx.lock {
                if !matches!(&bundle.bridge[bw_idx], crate::bundle::BridgeWitness::Lock(rp) if rp.entry.chain_id == lk.chain_id) {
                    return Err(FoldFailReason::BundleDecode(BundleDecodeError::BridgeWitnessMismatch));
                }
                bw_idx += 1;
            } else if tx.reg_params.is_some() {
                if !matches!(&bundle.bridge[bw_idx], crate::bundle::BridgeWitness::Register(_)) {
                    return Err(FoldFailReason::BundleDecode(BundleDecodeError::BridgeWitnessMismatch));
                }
                bw_idx += 1;
            }
        }
        for rel in &releases {
            if !matches!(&bundle.bridge[bw_idx], crate::bundle::BridgeWitness::Release { reg, .. } if reg.entry.chain_id == rel.chain_id) {
                return Err(FoldFailReason::BundleDecode(BundleDecodeError::BridgeWitnessMismatch));
            }
            bw_idx += 1;
        }
        if !bundle.bridge.is_empty() {
            precheck_sequential_bridge_witness(&c, &reg_latest, &null_latest, &txs, &releases, &bundle.bridge, h)?;
        }

        if !releases.is_empty() {
            let decode = || FoldFailReason::BundleDecode(BundleDecodeError::BridgeWitnessMismatch);
            let (.., rels, batches) =
                specie_prover::tx_wire::deserialize_producer_body_batch_v2(body).ok_or_else(decode)?;
            let rel_bw_base = n_locks + n_regs;
            let mut cursor = 0usize;
            for wb in &batches {
                let end = cursor + wb.b_cnt as usize;
                let slice = rels.get(cursor..end).ok_or_else(decode)?;
                let anchor_state = match bundle.bridge.get(rel_bw_base + cursor) {
                    Some(crate::bundle::BridgeWitness::Release { reg, .. }) => reg.entry.anchor_state,
                    _ => return Err(decode()),
                };
                cursor = end;
                if crate::screen::accept_batch_release_self_cert(
                    &c,
                    &self.burn_common,
                    net,
                    h,
                    slice,
                    wb,
                    &anchor_state,
                ) != crate::screen::ReleaseScreenVerdict::Foldable
                {
                    return Err(FoldFailReason::StateRootUnreachable);
                }
            }
        }

        if bundle.s_paths.len() == segs.len() {
            for (si, s) in segs.iter().enumerate() {
                let is_active = active.is_empty() || active[si];
                let s_op = is_active && matches!(s.op, Op::InputDelete | Op::InputDeleteLock | Op::OutputInsert | Op::MaturedCoinbaseInsert | Op::BridgeRelease(..));
                if s_op && bundle.s_paths[si].index != slots[si] as u64 {
                    if std::env::var("SPECIE_FOLD_DEBUG").is_ok() {
                        eprintln!("[fold_bundle rc-13] seg {si}: bundle path index {} != recorded slot {} (placement slot placement)", bundle.s_paths[si].index, slots[si]);
                    }
                    return Err(FoldFailReason::StateRootUnreachable);
                }
            }
        }
        let _slots_guard = crate::prove::TraceSlotsGuard::set(slots);
        let witnesses =
            witnesses_from_bundle(&c, STATE_DEPTH, &segs, &active, &bundle.s_paths, r_old, r_new_claim)?;
        let n_sigs = sigmas.len();
        let xw = XmssWitness { auths: &auths, leaf_indices: &leaf_indices, kps: &kp_trees };
        let prev_trace_bf = specie_prover::air::block_tx24::set_trace_base_fee(base_fee);
        let (p_bf, p_pl, p_ld) = match prev_agg { None => (specie_prover::state_machine::BASE_FEE_GENESIS, 0, 0), Some(p) => parent_triple_of_agg(p) };
        let prev_trace_parent = specie_prover::air::block_tx24::set_trace_parent_triple(p_bf, p_pl, p_ld);
        let (trace, _ro, _rn) = build_trace_wots_from_witnesses(
            &c, STATE_DEPTH, emission, &segs, &sigmas, &digits, &kps, n_real, &active, Some(&xw), &txfe, h,
            &witnesses, r_old, r_new_claim,
        );

        let depth = trace.values.len() / WOTS_WIDTH;
        let ops: Vec<Op> = segs.iter().enumerate()
            .map(|(i, s)| if i >= 1 && s.op == Op::CoinbaseInsert { Op::OutputInsert } else { s.op }).collect();
        let air = BlockWotsAir {
            inner: BlockAir { c: c.clone(), depth: STATE_DEPTH, segs: segs.len(), ops, economics: true, derive_emission: true, height: h },
            n_tx: n_sigs,
        };
        let msgs: Vec<Word12> = digits.iter().take(n_real).map(|d| mb::sig_message(&c, d)).collect();
        let mut pis =
            public_inputs_fee_msgs_active(&c, &r_old, &r_new_claim, emission, base_fee, &segs, &msgs, &active);
        specie_prover::air::block_tx24::set_height_pi(&mut pis, h);
        let restore = || {
            specie_prover::air::block_tx24::set_trace_base_fee(prev_trace_bf);
            specie_prover::air::block_tx24::set_trace_parent_triple(prev_trace_parent.0, prev_trace_parent.1, prev_trace_parent.2);
        };
        if let Err(v) = crate::trace_check::check_trace(&air, &trace, &pis) {
            restore();
            eprintln!(
                "specie-fold: unsatisfied block trace at height {h}, row {}, constraint {} ({}:{})",
                v.row, v.constraint, v.site_file, v.site_line,
            );
            return Err(FoldFailReason::BlockTraceUnsatisfiable { row: v.row as u32 });
        }
        let config = make_config2();
        let mut ch = Challenger2::new(SpeciePerm16);
        let proof = prove(&config, &air, &mut ch, trace, &pis);
        let mbundle = MembershipBundle { proof, pis, depth };
        let block_wrap = match crate::pipeline::try_wrap_wots_class_cached_with_reason(load_class, &mbundle) {
            Ok(w) => w,
            Err(crate::pipeline::WrapProveError::OodMismatch) => {
                restore();
                return Err(FoldFailReason::BlockWrapOodMismatch);
            }
            Err(crate::pipeline::WrapProveError::Transient) => {
                restore();
                return Err(FoldFailReason::ProveFailedTransient);
            }
            Err(crate::pipeline::WrapProveError::Failed) => {
                restore();
                return Err(FoldFailReason::ProveFailedDeterministic);
            }
        };
        restore();

        let cb_commits: Vec<Word12> = (0..coinbase.len())
            .map(|i| commitment_of_12(&c, segs[i].amount, &segs[i].owner, &segs[i].salt))
            .collect();
        let coinbase_leaf = specie_prover::ring_w24::CoinbaseRing::leaf_of(&c, &cb_commits);
        let (ring_statement, q_new) = ring_statement_from_slot(&c, &bundle.ring_slot, &coinbase_leaf);
        if q_new != q_new_claim {
            return Err(FoldFailReason::StateRootUnreachable);
        }

        let (bridge_agg_proof, reg_out, null_out) = if bundle.bridge.is_empty() {
            (self.dummy_bridge_agg(), reg_latest, null_latest)
        } else {
            let _t = std::time::Instant::now();
            let agg = self.build_real_bridge_aggregate(&bundle.bridge, &txs, body, h, &reg_latest, &null_latest)?;
            if std::env::var("SPECIE_RELEASE_PROFILE").is_ok() {
                eprintln!("[release-profile] build_real_bridge_aggregate (batched K<=32): {:.2}s", _t.elapsed().as_secs_f64());
            }
            let ap = &agg.public_inputs;
            let r_out: Word12 = core::array::from_fn(|i| ap[36 + i]);
            let n_out: Word12 = core::array::from_fn(|i| ap[48 + i]);
            (agg, r_out, n_out)
        };
        let identity_guard: Option<(Word12, Word12)> = None;
        {
            let op_digest: Word12 = core::array::from_fn(|i| block_wrap.public_inputs[specie_prover::air::block_tx24::PI_BRIDGE_OP_DIGEST + i]);
            let expected = specie_prover::hash::bridge_root_12(&c, &reg_out, &null_out, &op_digest);
            let claimed = specie_prover::tx_wire::word_from_bytes_checked_12(&hdr.bridge_root).ok_or_else(noncanon)?;
            if claimed != expected {
                return Err(FoldFailReason::HeaderCanonUnmet(crate::fold_rc::HeaderCanonSub::BridgeRoot));
            }
        }

        let genesis = genesis_id.as_ref().map(|gid| (&r_old[..], gid));
        let _tf = std::time::Instant::now();
        let r = self.prove_step(
            prev_agg, &block_wrap, &ring_statement, &bundle.ring_slot.siblings, &pow_words, class_index,
            genesis, &bridge_agg_proof, identity_guard,
        )
        .map_err(FoldFailReason::from);
        if std::env::var("SPECIE_RELEASE_PROFILE").is_ok() {
            eprintln!("[release-profile] prove_step (fold/recursive-verify; empty blocks pay this too): {:.2}s", _tf.elapsed().as_secs_f64());
        }
        r
    }
}

pub use crate::canonicity::{HIST_OFF_CLASSED, HIST_OFF_CLASSED_NO_BRIDGE, HIST_OFF_DIRECT};
/// Reads the history frontier from aggregate public inputs, checking bounds before indexing.
#[cfg(feature = "history")]
pub(crate) fn hist_frontier_of_pis(
    pis: &[KoalaBear],
    hist_off: usize,
) -> Result<specie_prover::history_w24::Frontier, specie_prover::history_w24::HistError> {
    use p3_field::PrimeField32;
    use specie_prover::history_w24::{Frontier, HistError, HIST_PEAKS};
    const HEIGHT_IDX: usize = 2 * 12 + 3 * 16;
    let need = hist_off.checked_add(12 + 12 * HIST_PEAKS).ok_or(HistError::OutOfRange)?;
    if pis.len() <= HEIGHT_IDX || pis.len() < need {
        return Err(HistError::OutOfRange);
    }
    let height = pis[HEIGHT_IDX].as_canonical_u32() as u64;
    let peaks: [[KoalaBear; 12]; HIST_PEAKS] =
        core::array::from_fn(|s| core::array::from_fn(|i| pis[hist_off + 12 + s * 12 + i]));
    Frontier::from_authenticated(peaks, height + 1)
}

/// Reads the history frontier an aggregate attests; pass only verified aggregates.
#[cfg(feature = "history")]
pub fn hist_frontier_of_agg(p: &ProofWithPublicInputs<KoalaBear, C, D, NHO>, hist_off: usize) -> Result<specie_prover::history_w24::Frontier, specie_prover::history_w24::HistError> {
    hist_frontier_of_pis(&p.public_inputs, hist_off)
}

pub(crate) fn block_network_id(pis: &[KoalaBear]) -> Option<u32> {
    use p3_field::PrimeField32;
    use specie_prover::air::block_tx24::PI_NETWORK;
    let lo = pis.get(PI_NETWORK)?.as_canonical_u32();
    let hi = pis.get(PI_NETWORK + 1)?.as_canonical_u32();
    (lo <= 0xffff && hi <= 0xffff).then_some(lo | (hi << 16))
}

/// Returns the (baseFee, payload_len, load) triple the next block must be built against.
pub fn parent_triple_of_agg(p: &ProofWithPublicInputs<KoalaBear, C, D, NHO>) -> (u64, u64, u64) {
    use p3_field::PrimeField32;
    const RW: usize = 12;
    const GW: usize = 16;
    let bf_inner_off = (2 * RW + 3 * GW + 1) + 6 * RW;
    let lo = p.public_inputs[bf_inner_off].as_canonical_u32() as u64;
    let hi = p.public_inputs[bf_inner_off + 1].as_canonical_u32() as u64;
    let pl = p.public_inputs[bf_inner_off + 2].as_canonical_u32() as u64;
    let ld = p.public_inputs[bf_inner_off + 3].as_canonical_u32() as u64;
    (lo | (hi << 16), pl, ld)
}

pub(crate) fn precheck_sequential_bridge_witness(
    c: &specie_prover::poseidon2_w24::Consts24,
    reg_in: &Word12,
    null_in: &Word12,
    txs: &[specie_prover::tx_wire::WireTx],
    releases: &[specie_prover::tx_wire::WireReleaseGross],
    bws: &[crate::bundle::BridgeWitness],
    height: u64,
) -> Result<(), FoldFailReason> {
    use crate::bundle::{BridgeWitness, STATE_DEPTH};
    use specie_prover::air::block_tx24::root_from_path;
    use specie_prover::nullifier_w24::{leaf_hash as null_leaf_hash, nf_key, word_lt_12, Leaf as NullLeaf};
    use specie_prover::poseidon2_w24::ZERO12;
    use specie_prover::registry_w24::{leaf_hash as reg_leaf_hash, Entry as RegEntry};
    use specie_prover::state_machine::release_net;
    use std::collections::HashSet;

    let unreach = || FoldFailReason::StateRootUnreachable;
    let mismatch = || FoldFailReason::BundleDecode(BundleDecodeError::BridgeWitnessMismatch);
    let to_entry = |e: &crate::bundle::RegEntry| RegEntry {
        chain_id: e.chain_id,
        anchor_state: e.anchor_state,
        mono: e.mono,
        balance: e.balance,
        next_index: e.next_index,
        next_value: e.next_value,
    };

    let mut cur_reg = *reg_in;
    let mut cur_null = *null_in;
    let mut bw_iter = bws.iter();

    for tx in txs {
        if let Some(lk) = &tx.lock {
            let BridgeWitness::Lock(rp) = bw_iter.next().ok_or_else(mismatch)? else {
                return Err(mismatch());
            };
            if rp.siblings.len() != STATE_DEPTH || rp.entry.chain_id != lk.chain_id {
                return Err(mismatch());
            }
            let e_old = to_entry(&rp.entry);
            if root_from_path(c, &reg_leaf_hash(c, &e_old), &rp.siblings, rp.index) != cur_reg {
                return Err(unreach());
            }
            let mut e_new = e_old;
            e_new.balance = e_new.balance.checked_add(lk.a_lock).ok_or_else(unreach)?;
            cur_reg = root_from_path(c, &reg_leaf_hash(c, &e_new), &rp.siblings, rp.index);
        } else if let Some(rp) = &tx.reg_params {
            let BridgeWitness::Register(sp) = bw_iter.next().ok_or_else(mismatch)? else {
                return Err(mismatch());
            };
            if sp.low.siblings.len() != STATE_DEPTH
                || sp.new_siblings.len() != STATE_DEPTH
                || sp.prev.siblings.len() != STATE_DEPTH
            {
                return Err(mismatch());
            }
            let prev_idx = sp.new_index.checked_sub(1).ok_or_else(unreach)?;
            let chain_id = rp.chain_id(c);
            let low_old = to_entry(&sp.low.entry);
            if root_from_path(c, &reg_leaf_hash(c, &low_old), &sp.low.siblings, sp.low.index) != cur_reg {
                return Err(unreach());
            }
            if !word_lt_12(&low_old.chain_id, &chain_id)
                || (low_old.next_value != ZERO12 && !word_lt_12(&chain_id, &low_old.next_value))
            {
                return Err(unreach());
            }
            let mut low_spliced = low_old.clone();
            low_spliced.next_index = sp.new_index;
            low_spliced.next_value = chain_id;
            let r1 = root_from_path(c, &reg_leaf_hash(c, &low_spliced), &sp.low.siblings, sp.low.index);
            if root_from_path(c, &ZERO12, &sp.new_siblings, sp.new_index) != r1 {
                return Err(unreach());
            }
            if sp.prev.leaf == ZERO12
                || root_from_path(c, &sp.prev.leaf, &sp.prev.siblings, prev_idx) != r1
            {
                return Err(unreach());
            }
            let new_entry = RegEntry {
                chain_id,
                anchor_state: rp.anchor_genesis,
                mono: 0,
                balance: 0,
                next_index: low_old.next_index,
                next_value: low_old.next_value,
            };
            cur_reg = root_from_path(c, &reg_leaf_hash(c, &new_entry), &sp.new_siblings, sp.new_index);
        }
    }

    let mut seen_nf: HashSet<Word12> = HashSet::with_capacity(releases.len());
    for rel in releases {
        let BridgeWitness::Release { reg, null } = bw_iter.next().ok_or_else(mismatch)? else {
            return Err(mismatch());
        };
        if reg.siblings.len() != STATE_DEPTH
            || null.low.siblings.len() != STATE_DEPTH
            || null.new_siblings.len() != STATE_DEPTH
            || null.prev.siblings.len() != STATE_DEPTH
            || reg.entry.chain_id != rel.chain_id
        {
            return Err(mismatch());
        }
        let _net = release_net(height, rel.gross).ok_or_else(unreach)?;

        let v = nf_key(c, &rel.chain_id, &rel.nf);
        if !seen_nf.insert(v) {
            return Err(unreach());
        }

        let r_old = to_entry(&reg.entry);
        if root_from_path(c, &reg_leaf_hash(c, &r_old), &reg.siblings, reg.index) != cur_reg {
            return Err(unreach());
        }
        let mut r_new = r_old;
        r_new.balance = r_new.balance.checked_sub(rel.gross).ok_or_else(unreach)?;
        cur_reg = root_from_path(c, &reg_leaf_hash(c, &r_new), &reg.siblings, reg.index);

        let prev_idx = null.new_index.checked_sub(1).ok_or_else(unreach)?;
        let low_old = NullLeaf {
            v: null.low.low_key,
            next_index: null.low.low_next_index,
            next_value: null.low.low_next_value,
        };
        if root_from_path(c, &null_leaf_hash(c, &low_old), &null.low.siblings, null.low.low_index) != cur_null {
            return Err(unreach());
        }
        if !word_lt_12(&low_old.v, &v)
            || (low_old.next_value != ZERO12 && !word_lt_12(&v, &low_old.next_value))
        {
            return Err(unreach());
        }
        let low_spliced = NullLeaf { v: low_old.v, next_index: null.new_index, next_value: v };
        let n1 = root_from_path(c, &null_leaf_hash(c, &low_spliced), &null.low.siblings, null.low.low_index);
        if root_from_path(c, &ZERO12, &null.new_siblings, null.new_index) != n1 {
            return Err(unreach());
        }
        if null.prev.leaf == ZERO12
            || root_from_path(c, &null.prev.leaf, &null.prev.siblings, prev_idx) != n1
        {
            return Err(unreach());
        }
        let new_null = NullLeaf { v, next_index: low_old.next_index, next_value: low_old.next_value };
        cur_null = root_from_path(c, &null_leaf_hash(c, &new_null), &null.new_siblings, null.new_index);
    }

    if bw_iter.next().is_some() {
        return Err(mismatch());
    }
    Ok(())
}


#[cfg(test)]
mod wrapper_row_bound_tests {
    use super::{assert_wrapper_rows_bounded, MAX_WRAPPER_ROWS_LOG2};

    #[test]
    fn bound_accepts_2_pow_19_and_refuses_2_pow_20() {
        assert_wrapper_rows_bounded("2^19 circuit", MAX_WRAPPER_ROWS_LOG2);
        let refused = std::panic::catch_unwind(|| {
            assert_wrapper_rows_bounded("2^20 circuit", MAX_WRAPPER_ROWS_LOG2 + 1)
        });
        assert!(refused.is_err(), "a circuit of 2^20 rows must be refused");
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use p3_field::AbstractField;

    #[test]
    #[ignore]
    fn enumerate_bake_generators_and_gates() {
        use plonky2::gates::gate::AnyGate;
        use plonky2::iop::generator::WitnessGenerator;
        use std::collections::BTreeSet;
        let (core, _agg) = FoldCore::new(1, 3);
        let gens: BTreeSet<String> =
            core.cyc.prover_only.generators.iter().map(|g| WitnessGenerator::id(&*g.0)).collect();
        let gates: BTreeSet<String> = core.cyc.common.gates.iter().map(|g| g.0.id()).collect();
        println!("=== FOLD GENERATOR IDS ({}) ===", gens.len());
        for id in &gens {
            println!("GEN: {id}");
        }
        println!("=== FOLD GATE IDS ({}) ===", gates.len());
        for id in &gates {
            println!("GATE: {id}");
        }
    }

    #[test]
    fn block_network_id_decodes_the_pi_limbs() {
        use specie_prover::air::block_tx24::{NUM_PIS, PI_NETWORK};
        use specie_prover::signing_domain::Network;
        let pis_for = |lo: u32, hi: u32| {
            let mut pis = vec![KoalaBear::zero(); NUM_PIS];
            pis[PI_NETWORK] = KoalaBear::from_canonical_u32(lo);
            pis[PI_NETWORK + 1] = KoalaBear::from_canonical_u32(hi);
            pis
        };
        let regtest = Network::Regtest.network_id();
        let mainnet = Network::Mainnet.network_id();
        assert_ne!(regtest, mainnet);
        for id in [regtest, mainnet, 0x0001_0002] {
            assert_eq!(block_network_id(&pis_for(id & 0xffff, id >> 16)), Some(id));
        }
        assert_ne!(block_network_id(&pis_for(mainnet & 0xffff, mainnet >> 16)), Some(regtest));
        assert_eq!(block_network_id(&pis_for(0, 1)), Some(0x0001_0000));
        assert_eq!(block_network_id(&pis_for(0x1_0000, 0)), None);
        assert_eq!(block_network_id(&pis_for(0, 0x1_0000)), None);
        assert_eq!(block_network_id(&pis_for(regtest, 0)[..PI_NETWORK + 1]), None);
    }

    #[test]
    fn agg_latest_roots_reads_the_pinned_offsets() {
        assert_eq!(AGG_QI_OFF, 73);
        assert_eq!(2 * AGG_RW + 3 * AGG_GW, 72, "height index");
        assert_eq!(AGG_R_LATEST, 12);
        assert_eq!(AGG_ID_LATEST, 40, "id_latest (hashPrev welds to this)");
        assert_eq!(AGG_Q_LATEST, 85, "q_latest (ring entering-Q welds to this)");
        assert_eq!(AGG_REG_LATEST, 109);
        assert_eq!(AGG_NULL_LATEST, 133);
        assert_eq!(AGG_MIN_PIS, 145);

        let pis: Vec<KoalaBear> = (0..AGG_MIN_PIS as u32).map(KoalaBear::from_canonical_u32).collect();
        let (r_old, reg_latest, null_latest) = agg_latest_roots(&pis).expect("full-length aggregate decodes");
        let want = |off: u32| -> Word12 { core::array::from_fn(|i| KoalaBear::from_canonical_u32(off + i as u32)) };
        assert_eq!(r_old, want(12), "R_latest slice");
        assert_eq!(reg_latest, want(109), "reg_latest slice");
        assert_eq!(null_latest, want(133), "null_latest slice");

        assert!(agg_latest_roots(&pis[..AGG_MIN_PIS - 1]).is_none());
        assert!(agg_latest_roots(&[]).is_none());
    }

    #[test]
    fn precheck_header_canonicity_gates_the_three_welds() {
        use crate::bundle::{RingSlot, WitnessBundle};
        use crate::fold_rc::{FoldFailReason, HeaderCanonSub};
        use crate::pipeline::{id_groups_kb, mine_canonicity_header};
        use specie_prover::air::block_tx24::root_from_path;
        use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
        let c = Consts24::frozen();

        let ring_slot = RingSlot { index: 1, leaf_old: ZERO12, siblings: vec![ZERO12, ZERO12, ZERO12] };
        let bundle = WitnessBundle {
            state_depth: 30, ring_depth: 3, s_paths: vec![], ring_slot: ring_slot.clone(), matured: vec![], bridge: Vec::new(),
        };
        let q_old = root_from_path(&c, &ring_slot.leaf_old, &ring_slot.siblings, ring_slot.index as u64);

        let hdr = mine_canonicity_header([7u8; 32], [0u8; 48], [0u8; 48], 0);
        let hp = id_groups_kb(&hdr.hash_prev);
        let bump = |mut w: Word12| -> Word12 { w[0] = w[0] + KoalaBear::from_canonical_u32(1); w };

        let make_prev = |id_latest: [KoalaBear; 16], q_latest: Word12| -> Vec<KoalaBear> {
            let mut pis = vec![KoalaBear::from_canonical_u32(0); AGG_MIN_PIS];
            pis[AGG_ID_LATEST..AGG_ID_LATEST + 16].copy_from_slice(&id_latest);
            pis[AGG_Q_LATEST..AGG_Q_LATEST + 12].copy_from_slice(&q_latest);
            pis
        };

        assert!(precheck_header_canonicity(&c, None, &hdr, &bundle).is_ok(), "valid-PoW base passes");
        let good = make_prev(hp, q_old);
        assert!(precheck_header_canonicity(&c, Some(&good), &hdr, &bundle).is_ok(), "matching prev passes");

        let mut hard = hdr.clone();
        hard.n_bits = 0x0300_0001;
        assert_eq!(
            precheck_header_canonicity(&c, Some(&good), &hard, &bundle),
            Err(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::Pow))
        );
        let mut noncanon = hdr.clone();
        noncanon.n_bits = 0x0080_0000;
        assert_eq!(
            precheck_header_canonicity(&c, Some(&good), &noncanon, &bundle),
            Err(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::Pow))
        );
        assert_eq!(
            precheck_header_canonicity(&c, Some(&make_prev(bump_id(hp), q_old)), &hdr, &bundle),
            Err(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::HashPrev))
        );
        assert_eq!(
            precheck_header_canonicity(&c, Some(&make_prev(hp, bump(q_old))), &hdr, &bundle),
            Err(FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::RingQEntry))
        );
        assert_eq!(
            precheck_header_canonicity(&c, Some(&good[..AGG_MIN_PIS - 1]), &hdr, &bundle),
            Err(FoldFailReason::SRootMismatch)
        );
    }

    fn bump_id(mut g: [KoalaBear; 16]) -> [KoalaBear; 16] {
        g[0] = g[0] + KoalaBear::from_canonical_u32(1);
        g
    }

    #[test]
    fn witnesses_from_bundle_assembles_and_rejects_unreachable_r_new() {
        use crate::fold_rc::FoldFailReason;
        use specie_prover::air::block_tx24::{roots_and_witnesses, Op, Seg};
        use specie_prover::hash::commitment_of_12;
        use specie_prover::indexed_tree_w24::BlockStateTree;
        use specie_prover::poseidon2_w24::{Consts24, F, ZERO12};
        use specie_prover::ring_w24::CoinbaseRing;

        let c = Consts24::frozen();
        let depth = 30usize;
        let w0 = |v: u32| -> Word12 {
            let mut w = ZERO12;
            w[0] = F::new(v);
            w
        };
        let mut tree = BlockStateTree::new(c.clone(), depth);
        tree.insert(commitment_of_12(&c, 100, &w0(7), &w0(7)));
        tree.commit_block();
        let segs = vec![
            Seg { op: Op::OutputInsert, amount: 10, owner: w0(1), salt: w0(1) },
            Seg { op: Op::OutputInsert, amount: 20, owner: w0(2), salt: w0(2) },
            Seg { op: Op::InputDelete, amount: 100, owner: w0(7), salt: w0(7) },
        ];
        let active = vec![true; segs.len()];

        let (native_wit, r_old, r_new) = roots_and_witnesses(&c, &segs, &tree, &active);
        let ring = CoinbaseRing::new_with_depth(c.clone(), 3);
        let matured_buf = vec![Vec::new(); 8];
        let bundle = crate::prove::derive_witness_bundle(&tree, &ring, &matured_buf, &segs, &active, 3);

        let wit = witnesses_from_bundle(&c, depth, &segs, &active, &bundle.s_paths, r_old, r_new)
            .expect("reachable r_new ⇒ Ok");
        assert_eq!(wit.len(), native_wit.len());
        for (a, b) in wit.iter().zip(native_wit.iter()) {
            assert_eq!(a.idx, b.idx, "idx");
            assert_eq!(a.rprev_leaf, b.rprev_leaf, "rprev_leaf");
            assert_eq!(a.rp_sibs, b.rp_sibs, "rp_sibs");
            assert_eq!(a.live_sibs, b.live_sibs, "live_sibs (reconstructed)");
        }

        let mut bad = r_new;
        bad[0] = r_new[0] + F::new(1);
        assert_eq!(
            witnesses_from_bundle(&c, depth, &segs, &active, &bundle.s_paths, r_old, bad).unwrap_err(),
            FoldFailReason::StateRootUnreachable
        );
    }

    #[test]
    fn ring_statement_from_slot_matches_the_held_ring() {
        use crate::bundle::RingSlot;
        use specie_prover::hash::commitment_of_12;
        use specie_prover::poseidon2_w24::{Consts24, F, ZERO12};
        use specie_prover::ring_w24::CoinbaseRing;

        let c = Consts24::frozen();
        let w0 = |v: u32| -> Word12 {
            let mut w = ZERO12;
            w[0] = F::new(v);
            w
        };
        let mut ring = CoinbaseRing::new_with_depth(c.clone(), 3);
        ring.push(1, core::slice::from_ref(&commitment_of_12(&c, 11, &w0(1), &w0(1))));
        ring.push(4, core::slice::from_ref(&commitment_of_12(&c, 44, &w0(4), &w0(4))));
        let h = 9u64;
        let slot = ring.slot_of(h);
        let coinbase_leaf = commitment_of_12(&c, 50, &w0(9), &w0(9));

        let (_adapter_bundle, adapter_q_new) = crate::prove::ring_wrap_bundle(&c, &ring, core::slice::from_ref(&coinbase_leaf), h);
        let ring_slot = RingSlot { index: slot as u32, leaf_old: ring.leaf(slot), siblings: ring.path(slot) };
        let slot_leaf = CoinbaseRing::leaf_of(&c, core::slice::from_ref(&coinbase_leaf));
        let (_slot_bundle, slot_q_new) = ring_statement_from_slot(&c, &ring_slot, &slot_leaf);

        assert_eq!(slot_q_new, adapter_q_new, "q_new (new ringRoot) diverged between the two paths");

        assert_ne!(slot_leaf, coinbase_leaf, "leaf_of([c0]) must not be the bare c0");
        let (_raw_bundle, raw_q_new) = ring_statement_from_slot(&c, &ring_slot, &coinbase_leaf);
        assert_ne!(
            raw_q_new, adapter_q_new,
            "a bare commitment folded as the slot leaf must NOT match the held ring — the arity binding              would not be load-bearing on the node-fed path"
        );
        use specie_prover::air::block_tx24::root_from_path;
        assert_eq!(
            root_from_path(&c, &ring_slot.leaf_old, &ring_slot.siblings, slot as u64),
            ring.root(),
            "reconstructed q (old ringRoot) != ring.root()"
        );
    }

    #[test]
    fn precheck_sequential_bridge_witness_gates_chaining_underflow_and_dup_nf() {
        use crate::bundle::{
            null_slot_opening, reg_slot_opening, BridgeWitness, NullPath, NullSplice, RegEntry, RegPath, RegSplice,
        };
        use specie_prover::bridge_verify::ENVELOPE_VERSION_V1;
        use specie_prover::nullifier_w24::{nf_key, Leaf as NullLeaf, Nullifier};
        use specie_prover::poseidon2_w24::{Consts24, ZERO12};
        use specie_prover::registry_w24::{Entry, Registry};
        use specie_prover::tx_wire::{self, LockFields, RegParams, WireReleaseGross, WireTx};

        let c = Consts24::frozen();
        let wire = |e: &Entry| RegEntry {
            chain_id: e.chain_id,
            anchor_state: e.anchor_state,
            mono: e.mono,
            balance: e.balance,
            next_index: e.next_index,
            next_value: e.next_value,
        };

        let mut reg = Registry::seeded();
        let mut null = Nullifier::seeded();
        let reg_in = reg.root(&c);
        let null_in = null.root(&c);

        let rp = RegParams {
            burn_contract: tx_wire::wd(0x11),
            anchor_genesis: tx_wire::wd(0x22),
            recovery_rule: ZERO12,
            release_vk_commit: tx_wire::wd(0x33),
            envelope_version: ENVELOPE_VERSION_V1,
            staleness_window: 1008,
        };
        let cid = rp.chain_id(&c);
        let low_idx = reg.low_leaf(&cid);
        let low_old = reg.leaves[&low_idx].clone();
        let low_sibs = reg.path(&c, low_idx);
        let new_idx = reg.h;
        let mut low_spliced = low_old.clone();
        low_spliced.next_index = new_idx;
        low_spliced.next_value = cid;
        reg.leaves.insert(low_idx, low_spliced);
        let new_sibs = reg.path(&c, new_idx);
        let prev = reg_slot_opening(&c, &reg, new_idx - 1);
        reg.leaves.insert(
            new_idx,
            Entry {
                chain_id: cid,
                anchor_state: rp.anchor_genesis,
                mono: 0,
                balance: 0,
                next_index: low_old.next_index,
                next_value: low_old.next_value,
            },
        );
        reg.h += 1;
        let bw_reg = BridgeWitness::Register(RegSplice {
            low: RegPath { index: low_idx, entry: wire(&low_old), siblings: low_sibs },
            new_index: new_idx,
            new_siblings: new_sibs,
            prev,
        });

        let lk_idx = reg.index_of(&cid).unwrap();
        let lk_old = reg.leaves[&lk_idx].clone();
        let lk_sibs = reg.path(&c, lk_idx);
        let bw_lock = BridgeWitness::Lock(RegPath { index: lk_idx, entry: wire(&lk_old), siblings: lk_sibs });
        reg.credit(&cid, 100_000).unwrap();

        let bw_rel_stale_reg = {
            let mut r_pre = reg.clone();
            r_pre.debit(&cid, 100_000).unwrap();
            RegPath { index: lk_idx, entry: wire(&r_pre.leaves[&lk_idx]), siblings: r_pre.path(&c, lk_idx) }
        };

        let mk_rel = |reg: &mut Registry, null: &mut Nullifier, gross: u64, nf: Word12| -> (WireReleaseGross, BridgeWitness) {
            let idx = reg.index_of(&cid).unwrap();
            let r_old = reg.leaves[&idx].clone();
            let r_sibs = reg.path(&c, idx);
            reg.debit(&cid, gross).unwrap();
            let v = nf_key(&c, &cid, &nf);
            let nl_idx = null.low_leaf(&v);
            let nl_old = null.leaves[&nl_idx].clone();
            let nl_sibs = null.path(&c, nl_idx);
            let n_new_idx = null.h;
            null.leaves.insert(nl_idx, NullLeaf { v: nl_old.v, next_index: n_new_idx, next_value: v });
            let n_new_sibs = null.path(&c, n_new_idx);
            let n_prev = null_slot_opening(&c, null, n_new_idx - 1);
            null.leaves.insert(n_new_idx, NullLeaf { v, next_index: nl_old.next_index, next_value: nl_old.next_value });
            null.h += 1;
            let rel = WireReleaseGross { chain_id: cid, gross, dest: tx_wire::wd(0x55), nf, idx: 9 };
            let bw = BridgeWitness::Release {
                reg: RegPath { index: idx, entry: wire(&r_old), siblings: r_sibs },
                null: NullSplice {
                    low: NullPath {
                        low_index: nl_idx,
                        low_key: nl_old.v,
                        low_next_value: nl_old.next_value,
                        low_next_index: nl_old.next_index,
                        siblings: nl_sibs,
                    },
                    new_index: n_new_idx,
                    new_siblings: n_new_sibs,
                    prev: n_prev,
                },
            };
            (rel, bw)
        };

        let (rel1, bw_rel1) = mk_rel(&mut reg, &mut null, 40_000, tx_wire::wd(0xA1));
        let (rel2, bw_rel2) = mk_rel(&mut reg, &mut null, 40_000, tx_wire::wd(0xA2));

        let tx_reg = WireTx::bridge_register(100, 1000, vec![], vec![], rp);
        let tx_lock = WireTx::bridge_lock(
            100,
            1000,
            vec![],
            vec![],
            LockFields { chain_id: cid, a_lock: 100_000, mint_selector: 0, dest: tx_wire::wd(0x44), nonce: tx_wire::wd(0x66) },
        );

        let txs = vec![tx_reg.clone(), tx_lock.clone()];
        let rels = vec![rel1.clone(), rel2.clone()];
        let bws = vec![bw_reg.clone(), bw_lock.clone(), bw_rel1.clone(), bw_rel2.clone()];
        assert!(
            precheck_sequential_bridge_witness(&c, &reg_in, &null_in, &txs, &rels, &bws, 10).is_ok(),
            "honest sequential K=4 chain must pass precheck"
        );

        let mut bws_stale = bws.clone();
        if let BridgeWitness::Release { reg: ref mut r, .. } = bws_stale[2] {
            *r = bw_rel_stale_reg;
        }
        assert_eq!(
            precheck_sequential_bridge_witness(&c, &reg_in, &null_in, &txs, &rels, &bws_stale, 10),
            Err(FoldFailReason::StateRootUnreachable)
        );

        let mut rels_underflow = rels.clone();
        rels_underflow[1].gross = 70_000;
        assert_eq!(
            precheck_sequential_bridge_witness(&c, &reg_in, &null_in, &txs, &rels_underflow, &bws, 10),
            Err(FoldFailReason::StateRootUnreachable)
        );

        let mut rels_dup = rels.clone();
        rels_dup[1].nf = rel1.nf;
        assert_eq!(
            precheck_sequential_bridge_witness(&c, &reg_in, &null_in, &txs, &rels_dup, &bws, 10),
            Err(FoldFailReason::StateRootUnreachable)
        );
    }

    #[cfg(feature = "history")]
    #[test]
    fn hist_frontier_of_pis_rejects_short_or_overflowing_offset() {
        use p3_field::AbstractField;
        use specie_prover::history_w24::{HistError, HIST_PEAKS};
        assert_eq!(hist_frontier_of_pis(&[], HIST_OFF_CLASSED), Err(HistError::OutOfRange));
        let short = vec![KoalaBear::zero(); HIST_OFF_CLASSED + 12 + 12 * HIST_PEAKS - 1];
        assert_eq!(hist_frontier_of_pis(&short, HIST_OFF_CLASSED), Err(HistError::OutOfRange));
        let full = vec![KoalaBear::zero(); HIST_OFF_CLASSED + 12 + 12 * HIST_PEAKS];
        assert_eq!(hist_frontier_of_pis(&full, usize::MAX), Err(HistError::OutOfRange));
        assert!(hist_frontier_of_pis(&full, HIST_OFF_CLASSED).is_ok());
    }
}
