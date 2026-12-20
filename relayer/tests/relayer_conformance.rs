//! Conformance and fault-injection tests for the Bridge-IN relayer (BRIDGE-IN-RELAYER.md section 8).
//! Covers fabricated source_proof_witness isolation, a 32-burn batch that is not re-proved,
//! a real MockChainBackend 57-PI proof accepted by accept_batch_release_stateless,
//! journal restart with identical rebroadcast and zero re-proving, rival inclusion and reorg,
//! chunked getbridgeeligibility abort on tip_hash change, spool ingest, and mainnet refusal.
//! A fee-rate step below FLOOR clears cached_batch; a retryable sendreleasebatch reject holds it.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::{json, Value};
use specie_fold::pipeline::canonical_batch_burn_common;
use specie_fold::screen::accept_batch_release_stateless;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::bridge_verify::conformant_cfg_word;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::tx_wire::{word_from_bytes_checked_12, WireBatchWitness, WireReleaseGross};

use specie_relayer::backend::{
    make_mock_source_witness, mock_translator_vk_commit, BackendError, BurnRecord,
    ChainProofBackend, MockChainBackend, Network, ProvedBatch,
};
use specie_relayer::engine::{RelayerConfig, RelayerEngine, TickOutcome};
use specie_relayer::journal::{ingest_spool_dir, RelayerJournal, StoredBurnRecord};
use specie_relayer::rpc::{
    BridgeEligibility, NodeRpc, ReleaseMempoolInfo, RpcError, SendReleaseBatchResponse,
};
use specie_relayer::wire::{batch_id_to_hex, compute_batch_id, word_to_hex};

#[cfg(target_os = "linux")]
#[path = "relayer_conformance/journal_durability.rs"]
mod journal_durability;

fn w(seed: u32) -> Word12 {
    core::array::from_fn(|i| F::new(seed.wrapping_add(i as u32)))
}

fn temp_dir(tag: &str) -> std::path::PathBuf {
    let ns = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let d = std::env::temp_dir().join(format!("specie_relayer_{tag}_{ns}"));
    std::fs::create_dir_all(&d).unwrap();
    d
}

struct CountingMockBackend {
    chain_id: Word12,
    param_words: [Word12; 5],
    prove_calls: Arc<AtomicUsize>,
    allows_main: bool,
}

impl CountingMockBackend {
    fn new(param_words: [Word12; 5], prove_calls: Arc<AtomicUsize>) -> Self {
        let chain_id = chain_id_12(&Consts24::frozen(), &param_words);
        Self {
            chain_id,
            param_words,
            prove_calls,
            allows_main: false,
        }
    }
}

impl ChainProofBackend for CountingMockBackend {
    fn chain_id(&self) -> Word12 {
        self.chain_id
    }

    fn allows_mainnet(&self) -> bool {
        self.allows_main
    }

    fn prove_batch(
        &self,
        anchor: &Word12,
        burn_contract: &Word12,
        reg_vk_commit: &Word12,
        burns: &[BurnRecord],
    ) -> Result<ProvedBatch, BackendError> {
        self.prove_calls.fetch_add(1, Ordering::SeqCst);
        if *reg_vk_commit != self.param_words[3] {
            return Err(BackendError::Transient("vk_commit mismatch".to_string()));
        }
        let mut bad_nfs = Vec::new();
        for b in burns {
            let nf = b.derived_nf();
            let expected = make_mock_source_witness(
                &self.chain_id,
                anchor,
                burn_contract,
                &b.burn_id,
                b.gross,
                &b.dest_owner,
            );
            if b.chain_id != self.chain_id || b.source_proof_witness != expected {
                bad_nfs.push(nf);
            }
        }
        if !bad_nfs.is_empty() {
            return Err(BackendError::InvalidBurnWitness {
                bad_nfs,
                reason: "fabricated witness".to_string(),
            });
        }
        let mut proof_bytes = vec![0xABu8; 128];
        proof_bytes[0] = burns.len() as u8;
        let vk_bytes = vec![0xCDu8; 64];
        Ok(ProvedBatch {
            proof_bytes,
            vk_bytes,
            param_words: self.param_words,
        })
    }
}

#[derive(Clone)]
struct SimNodeState {
    chain: String,
    tip_hash: String,
    tip_height: i64,
    finality_floor: i64,
    registered: bool,
    vk_commit: Word12,
    burn_contract: Word12,
    anchor: Word12,
    balance: u64,
    spent_nfs: HashSet<String>,
    pool: HashMap<String, Vec<u8>>,
    send_calls: Vec<Vec<u8>>,
    next_send_error: Option<RpcError>,
    flip_tip_on_chunk_2: bool,
    elig_chunk_counter: usize,
    block_hashes: HashMap<i64, String>,
}

#[derive(Clone)]
struct SimRpc(Rc<RefCell<SimNodeState>>);

impl NodeRpc for SimRpc {
    fn get_bridge_eligibility(
        &self,
        _chain_id: &Word12,
        nfs: &[Word12],
    ) -> Result<BridgeEligibility, RpcError> {
        let mut st = self.0.borrow_mut();
        st.elig_chunk_counter += 1;
        let tip = if st.flip_tip_on_chunk_2 && st.elig_chunk_counter == 2 {
            "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb".to_string()
        } else {
            st.tip_hash.clone()
        };
        let spent: Vec<bool> = nfs
            .iter()
            .map(|nf| st.spent_nfs.contains(&word_to_hex(nf)))
            .collect();
        let next_h = (st.tip_height + 1) as u64;
        Ok(BridgeEligibility {
            chain: st.chain.clone(),
            tip_hash: tip,
            tip_height: st.tip_height,
            finality_floor: st.finality_floor,
            next_height: next_h,
            release_height_eligible: next_h > 6,
            registered: st.registered,
            vk_commit: st.registered.then_some(st.vk_commit),
            burn_contract: st.registered.then_some(st.burn_contract),
            anchor: st.registered.then_some(st.anchor),
            balance: st.balance,
            release_fee_bps: specie_prover::state_machine::release_fee_bps(next_h),
            nullifiers_spent: spent,
        })
    }

    fn get_release_mempool(&self) -> Result<ReleaseMempoolInfo, RpcError> {
        let st = self.0.borrow();
        Ok(ReleaseMempoolInfo {
            tip_hash: st.tip_hash.clone(),
            size: st.pool.len(),
            batch_ids: st.pool.keys().cloned().collect(),
        })
    }

    fn send_release_batch(&self, raw_bytes: &[u8]) -> Result<SendReleaseBatchResponse, RpcError> {
        let mut st = self.0.borrow_mut();
        if let Some(err) = st.next_send_error.take() {
            return Err(err);
        }
        let bid = batch_id_to_hex(&compute_batch_id(raw_bytes));
        let already = st.pool.contains_key(&bid);
        st.pool.insert(bid.clone(), raw_bytes.to_vec());
        st.send_calls.push(raw_bytes.to_vec());
        Ok(SendReleaseBatchResponse {
            batch_id: bid,
            b_cnt: u32::from_le_bytes(raw_bytes[0..4].try_into().unwrap()),
            total_gross: 0,
            total_fee: 0,
            already_in_pool: already,
        })
    }

    fn verify_release_batch(&self, _raw_bytes: &[u8]) -> Result<Value, RpcError> {
        Ok(json!({"valid": true}))
    }

    fn get_block_hash(&self, height: i64) -> Result<String, RpcError> {
        let st = self.0.borrow();
        if height < 0 || height > st.tip_height {
            return Err(RpcError::RpcFault {
                code: -8,
                message: "Block height out of range".to_string(),
                data: None,
            });
        }
        Ok(st
            .block_hashes
            .get(&height)
            .cloned()
            .unwrap_or_else(|| st.tip_hash.clone()))
    }
}

fn make_sim_node(param_words: [Word12; 5], balance: u64) -> SimRpc {
    SimRpc(Rc::new(RefCell::new(SimNodeState {
        chain: "regtest".to_string(),
        tip_hash: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_string(),
        tip_height: 150,
        finality_floor: 0,
        registered: true,
        vk_commit: param_words[3],
        burn_contract: param_words[0],
        anchor: param_words[1],
        balance,
        spent_nfs: HashSet::new(),
        pool: HashMap::new(),
        send_calls: Vec::new(),
        next_send_error: None,
        flip_tip_on_chunk_2: false,
        elig_chunk_counter: 0,
        block_hashes: HashMap::new(),
    })))
}

fn make_valid_burn(param_words: &[Word12; 5], cid: &Word12, seed: u32, gross: u64) -> BurnRecord {
    let burn_id = w(0x3000 + seed * 16);
    let dest_owner = w(0x5000 + seed * 16);
    let wit = make_mock_source_witness(cid, &param_words[1], &param_words[0], &burn_id, gross, &dest_owner);
    BurnRecord {
        chain_id: *cid,
        burn_id,
        gross,
        dest_owner,
        source_proof_witness: wit,
        domain: specie_prover::signing_domain::Network::Regtest.domain_limbs(0),
    }
}

#[test]
fn scenario_a_fabricated_witness_isolated_valid_burn_proved_and_corrected_reingest_succeeds() {
    let dir = temp_dir("scen_a");
    let pw = [w(10), w(20), w(30), w(40), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let prove_calls = Arc::new(AtomicUsize::new(0));
    let rpc = make_sim_node(pw, 10_000_000);
    let journal = RelayerJournal::load_or_create(dir.join("journal.json")).unwrap();

    let mut cfg = RelayerConfig::default();
    cfg.network = Network::Regtest;
    cfg.immediate = true;

    let mut engine = RelayerEngine::new(cfg, rpc.clone(), journal);
    engine
        .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
        .unwrap();

    let mut bad1 = make_valid_burn(&pw, &cid, 1, 100_000);
    bad1.source_proof_witness[0] ^= 0xFF;
    let bad1_nf = word_to_hex(&bad1.derived_nf());

    let mut bad2 = make_valid_burn(&pw, &cid, 2, 100_000);
    bad2.source_proof_witness = make_mock_source_witness(
        &cid,
        &pw[1],
        &w(0x9999),
        &bad2.burn_id,
        bad2.gross,
        &bad2.dest_owner,
    );
    let bad2_nf = word_to_hex(&bad2.derived_nf());

    let good = make_valid_burn(&pw, &cid, 3, 100_000);
    let good_nf = word_to_hex(&good.derived_nf());

    engine.ingest_burn(&bad1, 1000).unwrap();
    engine.ingest_burn(&bad2, 1001).unwrap();
    engine.ingest_burn(&good, 1002).unwrap();

    let outcome = engine.tick_chain(&cid, 1005, true).unwrap();
    match outcome {
        TickOutcome::ProvedAndSubmitted {
            b_cnt,
            broadcast_ok,
            dropped_bad_nfs,
            ..
        } => {
            assert_eq!(b_cnt, 1, "the 1 valid burn alongside bad burns MUST be proved");
            assert!(broadcast_ok);
            assert_eq!(dropped_bad_nfs.len(), 2);
            assert!(dropped_bad_nfs.contains(&bad1_nf));
            assert!(dropped_bad_nfs.contains(&bad2_nf));
        }
        other => panic!("expected ProvedAndSubmitted, got {other:?}"),
    }
    assert_eq!(engine.journal().burn_count(&word_to_hex(&cid)), 1);

    rpc.0.borrow_mut().spent_nfs.insert(good_nf.clone());
    rpc.0.borrow_mut().pool.clear();

    let corrected_bad1 = make_valid_burn(&pw, &cid, 1, 100_000);
    assert_eq!(word_to_hex(&corrected_bad1.derived_nf()), bad1_nf);
    assert!(engine.ingest_burn(&corrected_bad1, 1020).unwrap());

    let outcome2 = engine.tick_chain(&cid, 1025, false).unwrap();
    match outcome2 {
        TickOutcome::ProvedAndSubmitted { b_cnt, broadcast_ok, .. } => {
            assert_eq!(b_cnt, 1);
            assert!(broadcast_ok);
        }
        other => panic!("corrected burn MUST prove & submit, got {other:?}"),
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn scenario_b_full_batch_32_never_reproves_when_33rd_burn_arrives() {
    let dir = temp_dir("scen_b");
    let pw = [w(11), w(21), w(31), w(41), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let prove_calls = Arc::new(AtomicUsize::new(0));
    let rpc = make_sim_node(pw, 100_000_000);
    let journal = RelayerJournal::load_or_create(dir.join("journal.json")).unwrap();

    let mut cfg = RelayerConfig::default();
    cfg.network = Network::Regtest;
    cfg.immediate = false;

    let mut engine = RelayerEngine::new(cfg, rpc.clone(), journal);
    engine
        .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
        .unwrap();

    for i in 0..32u32 {
        let b = make_valid_burn(&pw, &cid, i + 1, 50_000);
        engine.ingest_burn(&b, 1000 + i as u64).unwrap();
    }

    let o1 = engine.tick_chain(&cid, 1040, true).unwrap();
    assert!(matches!(o1, TickOutcome::ProvedAndSubmitted { b_cnt: 32, .. }));
    assert_eq!(prove_calls.load(Ordering::SeqCst), 1);

    let b33 = make_valid_burn(&pw, &cid, 33, 50_000);
    engine.ingest_burn(&b33, 1041).unwrap();

    for t in 0..5u64 {
        let ox = engine.tick_chain(&cid, 1042 + t * 5, false).unwrap();
        assert!(matches!(ox, TickOutcome::CachedBatchHeld { rebroadcasted: false, .. }));
    }
    assert_eq!(prove_calls.load(Ordering::SeqCst), 1);
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn scenario_d_node_restart_rebroadcasts_identical_cached_bytes_without_reproving() {
    let dir = temp_dir("scen_d");
    let jpath = dir.join("journal.json");
    let pw = [w(12), w(22), w(32), w(42), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let prove_calls = Arc::new(AtomicUsize::new(0));
    let rpc = make_sim_node(pw, 10_000_000);

    let mut cfg = RelayerConfig::default();
    cfg.network = Network::Regtest;
    cfg.immediate = true;
    cfg.rebroadcast_interval_secs = 60;

    let orig_bytes: Vec<u8>;
    {
        let journal = RelayerJournal::load_or_create(&jpath).unwrap();
        let mut engine = RelayerEngine::new(cfg.clone(), rpc.clone(), journal);
        engine
            .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
            .unwrap();
        engine.ingest_burn(&make_valid_burn(&pw, &cid, 1, 100_000), 1000).unwrap();
        let o1 = engine.tick_chain(&cid, 1001, true).unwrap();
        assert!(matches!(o1, TickOutcome::ProvedAndSubmitted { b_cnt: 1, broadcast_ok: true, .. }));
        assert_eq!(prove_calls.load(Ordering::SeqCst), 1);
        orig_bytes = rpc.0.borrow().send_calls[0].clone();
    }

    rpc.0.borrow_mut().pool.clear();

    {
        let reloaded = RelayerJournal::load_or_create(&jpath).unwrap();
        let mut engine2 = RelayerEngine::new(cfg, rpc.clone(), reloaded);
        engine2
            .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
            .unwrap();
        let o2 = engine2.tick_chain(&cid, 1010, true).unwrap();
        assert!(matches!(o2, TickOutcome::CachedBatchHeld { rebroadcasted: true, .. }));
        assert_eq!(prove_calls.load(Ordering::SeqCst), 1, "MUST NOT re-prove on node restart");
        assert_eq!(rpc.0.borrow().send_calls.len(), 2);
        assert_eq!(rpc.0.borrow().send_calls[1], orig_bytes);
        assert_eq!(rpc.0.borrow().pool.len(), 1);
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn scenario_e_partial_rival_rebatch_shorter_heavier_reorg_and_rpc_failover() {
    let dir = temp_dir("scen_e");
    let jpath = dir.join("journal.json");
    let pw = [w(13), w(23), w(33), w(43), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let prove_calls = Arc::new(AtomicUsize::new(0));
    let node_a = make_sim_node(pw, 10_000_000);

    let mut cfg = RelayerConfig::default();
    cfg.network = Network::Regtest;
    cfg.immediate = false;
    cfg.batch_window_secs = 120;
    cfg.retention_secs = 86_400;
    cfg.min_batch_fee = 0;

    let b1 = make_valid_burn(&pw, &cid, 1, 100_000);
    let b2 = make_valid_burn(&pw, &cid, 2, 100_000);
    let b3 = make_valid_burn(&pw, &cid, 3, 100_000);
    let nf1 = word_to_hex(&b1.derived_nf());
    let nf2 = word_to_hex(&b2.derived_nf());
    let nf3 = word_to_hex(&b3.derived_nf());

    {
        let journal = RelayerJournal::load_or_create(&jpath).unwrap();
        let mut engine = RelayerEngine::new(cfg.clone(), node_a.clone(), journal);
        engine
            .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
            .unwrap();
        engine.ingest_burn(&b1, 1000).unwrap();
        engine.ingest_burn(&b2, 1001).unwrap();
        engine.ingest_burn(&b3, 1002).unwrap();
        let o1 = engine.tick_chain(&cid, 1200, true).unwrap();
        assert!(matches!(o1, TickOutcome::ProvedAndSubmitted { b_cnt: 3, .. }));
        assert_eq!(prove_calls.load(Ordering::SeqCst), 1);
    }

    {
        let mut st = node_a.0.borrow_mut();
        st.spent_nfs.insert(nf1.clone());
        st.pool.clear();
        st.tip_height = 150;
    }

    {
        let journal = RelayerJournal::load_or_create(&jpath).unwrap();
        let mut engine = RelayerEngine::new(cfg.clone(), node_a.clone(), journal);
        engine
            .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
            .unwrap();
        let o2 = engine.tick_chain(&cid, 1210, true).unwrap();
        assert!(matches!(o2, TickOutcome::ProvedAndSubmitted { b_cnt: 2, .. }));
        assert_eq!(prove_calls.load(Ordering::SeqCst), 2);
        {
            let mut st = node_a.0.borrow_mut();
            st.spent_nfs.insert(nf2.clone());
            st.spent_nfs.insert(nf3.clone());
            st.pool.clear();
        }
        let o3 = engine.tick_chain(&cid, 1220, false).unwrap();
        assert_eq!(o3, TickOutcome::Idle);
        assert_eq!(engine.journal().burn_count(&word_to_hex(&cid)), 3);
    }

    let node_b = make_sim_node(pw, 10_000_000);
    {
        let mut st = node_b.0.borrow_mut();
        st.tip_height = 148;
        st.tip_hash = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc".to_string();
        st.spent_nfs.insert(nf2.clone());
        st.spent_nfs.insert(nf3.clone());
    }

    {
        let journal = RelayerJournal::load_or_create(&jpath).unwrap();
        let mut engine = RelayerEngine::new(cfg.clone(), node_b.clone(), journal);
        engine
            .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
            .unwrap();
        let o4 = engine.tick_chain(&cid, 1300, true).unwrap();
        assert!(matches!(o4, TickOutcome::ProvedAndSubmitted { b_cnt: 1, broadcast_ok: true, .. }));
        assert_eq!(prove_calls.load(Ordering::SeqCst), 3);

        node_b.0.borrow_mut().spent_nfs.insert(nf1.clone());
        node_b.0.borrow_mut().pool.clear();
        let _ = engine.tick_chain(&cid, 1310, false).unwrap();
        assert_eq!(engine.journal().burn_count(&word_to_hex(&cid)), 3);
        // Time alone without confirmation depth or finality floor keeps spent burns retained.
        let _ = engine.tick_chain(&cid, 1310 + 86_400, false).unwrap();
        assert_eq!(engine.journal().burn_count(&word_to_hex(&cid)), 3);
        // Once confirmation depth reaches retention_blocks past first_seen_spent_height, GC drops them.
        node_b.0.borrow_mut().tip_height = 150 + 144;
        let _ = engine.tick_chain(&cid, 1310 + 86_400 + 10, false).unwrap();
        assert_eq!(engine.journal().burn_count(&word_to_hex(&cid)), 0);
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn scenario_f_chunked_eligibility_tip_mismatch_and_spool_ingest() {
    let dir = temp_dir("scen_f");
    let spool = dir.join("spool");
    std::fs::create_dir_all(&spool).unwrap();
    let pw = [w(14), w(24), w(34), w(44), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let prove_calls = Arc::new(AtomicUsize::new(0));
    let rpc = make_sim_node(pw, 100_000_000);
    let mut journal = RelayerJournal::load_or_create(dir.join("journal.json")).unwrap();

    let mut b0 = make_valid_burn(&pw, &cid, 1, 50_000);
    b0.source_proof_witness[0] ^= 0x11;
    let nf0 = word_to_hex(&b0.derived_nf());
    std::fs::write(
        spool.join("001.jsonl"),
        format!("{}\n", serde_json::to_string(&StoredBurnRecord::from_record(&b0)).unwrap()),
    )
    .unwrap();
    assert_eq!(ingest_spool_dir(&spool, &mut journal, 1000).unwrap(), 1);
    assert_eq!(journal.burn_mut(&word_to_hex(&cid), &nf0).unwrap().ingested_unix, 1000);

    let b0_fixed = make_valid_burn(&pw, &cid, 1, 50_000);
    std::fs::write(
        spool.join("002.json"),
        serde_json::to_string(&StoredBurnRecord::from_record(&b0_fixed)).unwrap(),
    )
    .unwrap();
    assert_eq!(ingest_spool_dir(&spool, &mut journal, 1050).unwrap(), 1);
    let jb0 = journal.burn_mut(&word_to_hex(&cid), &nf0).unwrap();
    assert_eq!(jb0.ingested_unix, 1000, "in-place witness correction MUST preserve ingested_unix");
    assert_eq!(jb0.record.to_record().unwrap().source_proof_witness, b0_fixed.source_proof_witness);

    for i in 2..=261u32 {
        journal.ingest_burn(&make_valid_burn(&pw, &cid, i, 50_000), 1000 + i as u64);
    }
    journal.save_atomic().unwrap();
    rpc.0.borrow_mut().flip_tip_on_chunk_2 = true;

    let mut cfg = RelayerConfig::default();
    cfg.network = Network::Regtest;
    cfg.immediate = true;
    let mut engine = RelayerEngine::new(cfg, rpc.clone(), journal);
    engine
        .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
        .unwrap();

    let o = engine.tick_chain(&cid, 2000, true).unwrap();
    assert!(matches!(o, TickOutcome::Deferred(ref msg) if msg.contains("tip_hash changed")));
    assert_eq!(prove_calls.load(Ordering::SeqCst), 0);
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn scenario_c_real_mock_chain_backend_proves_valid_pi_meta_and_refuses_mainnet() {
    let dir = temp_dir("scen_c");
    let vk_commit = mock_translator_vk_commit();
    let pw = [w(15), w(25), w(35), vk_commit, conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);

    assert!(MockChainBackend::new(Network::Main, pw).is_err());

    {
        let rpc_main = make_sim_node(pw, 10_000_000);
        rpc_main.0.borrow_mut().chain = "main".to_string();
        let journal = RelayerJournal::load_or_create(dir.join("j_main.json")).unwrap();
        let mut cfg = RelayerConfig::default();
        cfg.network = Network::Regtest;
        cfg.immediate = true;
        let mut eng = RelayerEngine::new(cfg, rpc_main, journal);
        eng.register_backend(Box::new(MockChainBackend::new(Network::Regtest, pw).unwrap()))
            .unwrap();
        eng.ingest_burn(&make_valid_burn(&pw, &cid, 1, 100_000), 1000).unwrap();
        assert!(eng.tick_chain(&cid, 1005, true).is_err());
    }

    let rpc = make_sim_node(pw, 10_000_000);
    let journal = RelayerJournal::load_or_create(dir.join("j_real.json")).unwrap();
    let mut cfg = RelayerConfig::default();
    cfg.network = Network::Regtest;
    cfg.immediate = true;
    let mut eng = RelayerEngine::new(cfg, rpc.clone(), journal);
    eng.register_backend(Box::new(MockChainBackend::new(Network::Regtest, pw).unwrap()))
        .unwrap();

    let b1 = make_valid_burn(&pw, &cid, 1, 100_000);
    let b2 = make_valid_burn(&pw, &cid, 2, 200_000);
    eng.ingest_burn(&b1, 1000).unwrap();
    eng.ingest_burn(&b2, 1001).unwrap();

    let outcome = eng.tick_chain(&cid, 1005, true).unwrap();
    assert!(matches!(outcome, TickOutcome::ProvedAndSubmitted { b_cnt: 2, broadcast_ok: true, .. }));

    let raw = &rpc.0.borrow().send_calls[0];
    let b_cnt = u32::from_le_bytes(raw[0..4].try_into().unwrap()) as usize;
    assert_eq!(b_cnt, 2);
    let mut off = 4usize;
    let mut rels = Vec::with_capacity(b_cnt);
    for _ in 0..b_cnt {
        let chain_id = word_from_bytes_checked_12(raw[off..off + 48].try_into().unwrap()).unwrap();
        off += 48;
        let gross = u64::from_le_bytes(raw[off..off + 8].try_into().unwrap());
        off += 8;
        let dest = word_from_bytes_checked_12(raw[off..off + 48].try_into().unwrap()).unwrap();
        off += 48;
        let nf = word_from_bytes_checked_12(raw[off..off + 48].try_into().unwrap()).unwrap();
        off += 48;
        rels.push(WireReleaseGross { chain_id, gross, dest, nf, idx: 0 });
    }
    let proof_len = u32::from_le_bytes(raw[off..off + 4].try_into().unwrap()) as usize;
    off += 4;
    let proof = raw[off..off + proof_len].to_vec();
    off += proof_len;
    let vk_len = u32::from_le_bytes(raw[off..off + 4].try_into().unwrap()) as usize;
    off += 4;
    let vk = raw[off..off + vk_len].to_vec();
    off += vk_len;
    let mut param_words = [[F::new(0); 12]; 5];
    for p in &mut param_words {
        *p = word_from_bytes_checked_12(raw[off..off + 48].try_into().unwrap()).unwrap();
        off += 48;
    }
    assert_eq!(off, raw.len());

    let wire_w = WireBatchWitness {
        proof_bytes: proof,
        vk_bytes: vk,
        param_words,
        b_cnt: b_cnt as u32,
    };
    let c = Consts24::frozen();
    let common = canonical_batch_burn_common();
    for (idx0, idx1) in [(0u32, 0u32), (7, 42), (99_999, 1_234_567)] {
        let mut placed = rels.clone();
        placed[0].idx = idx0;
        placed[1].idx = idx1;
        let res = accept_batch_release_stateless(
            &c,
            &common,
            specie_prover::signing_domain::Network::Regtest,
            151,
            &placed,
            &wire_w,
            &pw[3],
            &pw[0],
            &pw[1],
        );
        assert_eq!(
            res,
            specie_fold::screen::ReleaseScreenVerdict::Foldable,
            "real MockChainBackend Π_meta batch MUST pass accept_batch_release_stateless for idx=({idx0},{idx1}): {res:?}"
        );
    }
    let bad_anchor = w(0xDEAD);
    let v_bad_anchor = accept_batch_release_stateless(
        &c,
        &common,
        specie_prover::signing_domain::Network::Regtest,
        151,
        &rels,
        &wire_w,
        &pw[3],
        &pw[0],
        &bad_anchor,
    );
    assert_eq!(
        v_bad_anchor,
        specie_fold::screen::ReleaseScreenVerdict::PiUnbound,
        "swapped reg_anchor MUST be rejected as PiUnbound (got {v_bad_anchor:?})"
    );
    let bad_contract = w(0xBEEF);
    let v_bad_contract = accept_batch_release_stateless(
        &c,
        &common,
        specie_prover::signing_domain::Network::Regtest,
        151,
        &rels,
        &wire_w,
        &pw[3],
        &bad_contract,
        &pw[1],
    );
    assert_eq!(
        v_bad_contract,
        specie_fold::screen::ReleaseScreenVerdict::ParamMismatch,
        "swapped reg_burn_contract MUST be rejected as ParamMismatch (got {v_bad_contract:?})"
    );
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn scenario_g_halving_era_fee_step_clears_dead_cache_and_reproves_healthy_burn() {
    let dir = temp_dir("scen_g");
    let jpath = dir.join("journal.json");
    let pw = [w(17), w(27), w(37), w(47), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let cid_hex = word_to_hex(&cid);
    let prove_calls = Arc::new(AtomicUsize::new(0));
    let node = make_sim_node(pw, 10_000_000);

    let mut cfg = RelayerConfig::default();
    cfg.network = Network::Regtest;
    cfg.immediate = false;
    cfg.batch_window_secs = 120;
    cfg.min_batch_fee = 0;

    let journal = RelayerJournal::load_or_create(&jpath).unwrap();
    let mut engine = RelayerEngine::new(cfg, node.clone(), journal);
    engine
        .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
        .unwrap();

    let borderline = make_valid_burn(&pw, &cid, 1, 21_020);
    let healthy = make_valid_burn(&pw, &cid, 2, 100_000);
    let healthy_nf = word_to_hex(&healthy.derived_nf());
    assert!(specie_prover::state_machine::release_net(101, borderline.gross).is_some());
    assert!(specie_prover::state_machine::release_net(1_470_001, borderline.gross).is_none());
    assert!(specie_prover::state_machine::release_net(1_470_001, healthy.gross).is_some());

    engine.ingest_burn(&borderline, 1000).unwrap();
    engine.ingest_burn(&healthy, 1001).unwrap();

    let o1 = engine.tick_chain(&cid, 1200, true).unwrap();
    assert!(matches!(o1, TickOutcome::ProvedAndSubmitted { b_cnt: 2, .. }));
    assert_eq!(prove_calls.load(Ordering::SeqCst), 1);

    {
        let mut st = node.0.borrow_mut();
        st.balance = 50_000;
        st.pool.clear();
    }
    let o_under = engine.tick_chain(&cid, 1250, false).unwrap();
    assert_eq!(o_under, TickOutcome::Idle);
    assert!(engine.journal().cached_batch(&cid_hex).is_some());
    assert_eq!(prove_calls.load(Ordering::SeqCst), 1);

    {
        let mut st = node.0.borrow_mut();
        st.balance = 10_000_000;
        st.tip_height = 1_470_000;
        st.tip_hash = "7777777777777777777777777777777777777777777777777777777777777777".to_string();
        st.pool.clear();
    }
    let o2 = engine.tick_chain(&cid, 1260, false).unwrap();
    assert!(matches!(o2, TickOutcome::ProvedAndSubmitted { b_cnt: 1, .. }));
    assert_eq!(prove_calls.load(Ordering::SeqCst), 2);
    let cb = engine.journal().cached_batch(&cid_hex).expect("new healthy batch cached");
    assert_eq!(cb.member_nfs, vec![healthy_nf]);

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn scenario_h_vk_change_and_permanent_vs_retryable_reject_cache_policy() {
    let dir = temp_dir("scen_h");
    let jpath = dir.join("journal.json");
    let pw = [w(18), w(28), w(38), w(48), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let cid_hex = word_to_hex(&cid);
    let prove_calls = Arc::new(AtomicUsize::new(0));
    let node = make_sim_node(pw, 10_000_000);

    let mut cfg = RelayerConfig::default();
    cfg.network = Network::Regtest;
    cfg.immediate = true;
    cfg.rebroadcast_interval_secs = 60;

    let journal = RelayerJournal::load_or_create(&jpath).unwrap();
    let mut engine = RelayerEngine::new(cfg, node.clone(), journal);
    engine
        .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
        .unwrap();

    let b1 = make_valid_burn(&pw, &cid, 1, 100_000);
    engine.ingest_burn(&b1, 1000).unwrap();
    let o1 = engine.tick_chain(&cid, 1001, true).unwrap();
    assert!(matches!(o1, TickOutcome::ProvedAndSubmitted { b_cnt: 1, broadcast_ok: true, .. }));
    assert_eq!(prove_calls.load(Ordering::SeqCst), 1);

    {
        let mut st = node.0.borrow_mut();
        st.pool.clear();
        st.next_send_error = Some(RpcError::RpcFault {
            code: -26,
            message: "phase_a: PoolFull".to_string(),
            data: Some(json!({"stage": "phase_a", "retryable": true})),
        });
    }
    let o_retry = engine.tick_chain(&cid, 1100, false).unwrap();
    assert!(matches!(o_retry, TickOutcome::Deferred(_)));
    assert!(engine.journal().cached_batch(&cid_hex).is_some());
    assert_eq!(prove_calls.load(Ordering::SeqCst), 1);

    {
        let mut st = node.0.borrow_mut();
        st.pool.clear();
        st.next_send_error = Some(RpcError::RpcFault {
            code: -26,
            message: "phase_b: ProofOrVkRejected".to_string(),
            data: Some(json!({"stage": "phase_b", "abi_rc": 4, "retryable": false})),
        });
    }
    let o_perm = engine.tick_chain(&cid, 1200, false).unwrap();
    assert!(matches!(o_perm, TickOutcome::ProvedAndSubmitted { b_cnt: 1, broadcast_ok: true, .. }));
    assert_eq!(prove_calls.load(Ordering::SeqCst), 2);

    {
        let mut st = node.0.borrow_mut();
        st.pool.clear();
        st.vk_commit = w(99);
    }
    let o_vk = engine.tick_chain(&cid, 1300, false).unwrap();
    assert!(matches!(o_vk, TickOutcome::Deferred(_)));
    assert!(engine.journal().cached_batch(&cid_hex).is_none());
    assert_eq!(prove_calls.load(Ordering::SeqCst), 3);

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn scenario_gc_respects_monotonic_clock_finality_floor_and_confirmation_depth() {
    let dir = temp_dir("scen_gc");
    let jpath = dir.join("journal.json");
    let pw = [w(19), w(29), w(39), w(49), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let cid_hex = word_to_hex(&cid);
    let prove_calls = Arc::new(AtomicUsize::new(0));
    let node = make_sim_node(pw, 10_000_000);

    let mut cfg = RelayerConfig::default();
    cfg.network = Network::Regtest;
    cfg.immediate = true;
    cfg.retention_secs = 86_400;
    cfg.retention_blocks = 144;
    cfg.min_batch_fee = 0;

    let journal = RelayerJournal::load_or_create(&jpath).unwrap();
    let mut engine = RelayerEngine::new(cfg, node.clone(), journal);
    engine
        .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls.clone())))
        .unwrap();

    let b_clock = make_valid_burn(&pw, &cid, 1, 100_000);
    let b_depth = make_valid_burn(&pw, &cid, 2, 100_000);
    let nf_clock = word_to_hex(&b_clock.derived_nf());
    let nf_depth = word_to_hex(&b_depth.derived_nf());
    engine.ingest_burn(&b_clock, 1_000).unwrap();
    engine.ingest_burn(&b_depth, 1_000).unwrap();

    {
        let mut st = node.0.borrow_mut();
        st.tip_height = 200;
        st.finality_floor = 0;
        st.spent_nfs.insert(nf_clock.clone());
        st.spent_nfs.insert(nf_depth.clone());
    }

    // 1. Pre-epoch wall clock (now_unix = 0) must not anchor retention at 0.
    assert_eq!(engine.tick_chain_at(&cid, 0, 5, true).unwrap(), TickOutcome::Idle);
    assert_eq!(engine.journal().burn_count(&cid_hex), 2);
    assert_eq!(engine.gc_count(), 0);

    // 2. Clock steps from 0 to stale 1_000: stamps first_seen_spent_unix = 1_000, height = 200.
    assert_eq!(engine.tick_chain_at(&cid, 1_000, 10, false).unwrap(), TickOutcome::Idle);
    assert_eq!(engine.journal().burn_count(&cid_hex), 2);
    assert_eq!(engine.gc_count(), 0);

    // 3. NTP jumps wall clock forward by 10 days while monotonic clock advances by only 2s,
    //    even if the chain is deep enough: monotonic jump guard prevents premature GC.
    {
        let mut st = node.0.borrow_mut();
        st.tip_height = 500;
    }
    let after_jump = 1_000 + 864_000;
    assert_eq!(
        engine.tick_chain_at(&cid, after_jump, 12, false).unwrap(),
        TickOutcome::Idle
    );
    assert_eq!(engine.journal().burn_count(&cid_hex), 2);
    assert_eq!(engine.gc_count(), 0);

    // 4. Un-spending b_clock after a reorg still recovers and proves it.
    {
        let mut st = node.0.borrow_mut();
        st.tip_height = 201;
        st.spent_nfs.remove(&nf_clock);
    }
    let reorg_out = engine.tick_chain_at(&cid, after_jump + 5, 17, false).unwrap();
    assert!(matches!(reorg_out, TickOutcome::ProvedAndSubmitted { b_cnt: 1, .. }));

    // Re-spend b_clock at height 202.
    {
        let mut st = node.0.borrow_mut();
        st.tip_height = 202;
        st.pool.clear();
        st.spent_nfs.insert(nf_clock.clone());
    }
    assert_eq!(
        engine.tick_chain_at(&cid, after_jump + 10, 22, false).unwrap(),
        TickOutcome::Idle
    );
    assert_eq!(engine.journal().burn_count(&cid_hex), 2);

    // 5. Real monotonic time passes >= retention_secs, but chain tip barely advanced (unanchored):
    //    neither burn is GC'd because depth_ok is false (blocks_elapsed < 144, finality_floor = 0).
    let t_retained = after_jump + 10 + 86_400;
    let m_retained = 22 + 86_400;
    {
        let mut st = node.0.borrow_mut();
        st.tip_height = 210;
        st.finality_floor = 0;
    }
    assert_eq!(
        engine.tick_chain_at(&cid, t_retained, m_retained, false).unwrap(),
        TickOutcome::Idle
    );
    assert_eq!(engine.journal().burn_count(&cid_hex), 2);
    assert_eq!(engine.gc_count(), 0);

    // 6. Raising finality_floor to 200 makes b_depth (first_seen_height=200 <= 200) anchored-final
    //    and GC-eligible, while b_clock (first_seen_height=202 > 200) stays retained.
    {
        let mut st = node.0.borrow_mut();
        st.finality_floor = 200;
    }
    assert_eq!(
        engine.tick_chain_at(&cid, t_retained + 5, m_retained + 5, false).unwrap(),
        TickOutcome::Idle
    );
    assert_eq!(engine.journal().burn_count(&cid_hex), 1);
    assert_eq!(engine.gc_count(), 1);

    // 7. Advancing tip_height to 202 + 144 = 346 satisfies retention_blocks for b_clock and GCs it.
    {
        let mut st = node.0.borrow_mut();
        st.tip_height = 202 + 144;
    }
    assert_eq!(
        engine.tick_chain_at(&cid, t_retained + 10, m_retained + 10, false).unwrap(),
        TickOutcome::Idle
    );
    assert_eq!(engine.journal().burn_count(&cid_hex), 0);
    assert_eq!(engine.gc_count(), 2);

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn scenario_gc_reanchors_spent_burn_when_reorg_replaces_first_seen_block() {
    let dir = temp_dir("scen_gc_reorg");
    let jpath = dir.join("journal.json");
    let pw = [w(19), w(29), w(39), w(49), conformant_cfg_word(100)];
    let cid = chain_id_12(&Consts24::frozen(), &pw);
    let cid_hex = word_to_hex(&cid);
    let prove_calls = Arc::new(AtomicUsize::new(0));
    let node = make_sim_node(pw, 10_000_000);

    let mut cfg = RelayerConfig::default();
    cfg.network = Network::Regtest;
    cfg.immediate = true;
    cfg.retention_secs = 86_400;
    cfg.retention_blocks = 144;
    cfg.min_batch_fee = 0;

    let journal = RelayerJournal::load_or_create(&jpath).unwrap();
    let mut engine = RelayerEngine::new(cfg, node.clone(), journal);
    engine
        .register_backend(Box::new(CountingMockBackend::new(pw, prove_calls)))
        .unwrap();

    let burn = make_valid_burn(&pw, &cid, 7, 100_000);
    let nf = word_to_hex(&burn.derived_nf());
    engine.ingest_burn(&burn, 1_000).unwrap();

    // 1. Burn is first observed spent at height 100 on fork A (hash 11..11).
    let fork_a_100 = "11".repeat(32);
    let fork_b_100 = "22".repeat(32);
    let fork_b_120 = "33".repeat(32);
    {
        let mut st = node.0.borrow_mut();
        st.tip_height = 100;
        st.tip_hash = fork_a_100.clone();
        st.block_hashes.insert(100, fork_a_100.clone());
        st.spent_nfs.insert(nf.clone());
    }
    assert_eq!(
        engine.tick_chain_at(&cid, 1_000, 10, false).unwrap(),
        TickOutcome::Idle
    );
    let burns0 = engine.journal().burns_for_chain(&cid_hex);
    assert_eq!(burns0.len(), 1);
    assert_eq!(burns0[0].1.first_seen_spent_height, Some(100));
    assert_eq!(
        burns0[0].1.first_seen_spent_tip_hash.as_deref(),
        Some(fork_a_100.as_str())
    );

    // 2. A reorg switches to fork B where the spend is re-mined at height 120, while the
    //    relayer never saw spent == false. Bitcoin anchors height 105 (above orphaned 100,
    //    below real spend 120) and retention_secs has elapsed.
    let t_later = 1_000 + 86_400;
    let m_later = 10 + 86_400;
    {
        let mut st = node.0.borrow_mut();
        st.tip_height = 120;
        st.tip_hash = fork_b_120.clone();
        st.block_hashes.insert(100, fork_b_100.clone());
        st.block_hashes.insert(120, fork_b_120.clone());
        st.finality_floor = 105;
    }
    assert_eq!(
        engine.tick_chain_at(&cid, t_later, m_later, false).unwrap(),
        TickOutcome::Idle
    );
    // Must NOT GC as anchored-final; instead re-anchors to (120, fork_b_120).
    assert_eq!(engine.gc_count(), 0);
    assert_eq!(engine.journal().burn_count(&cid_hex), 1);
    let burns1 = engine.journal().burns_for_chain(&cid_hex);
    assert_eq!(burns1[0].1.first_seen_spent_height, Some(120));
    assert_eq!(
        burns1[0].1.first_seen_spent_tip_hash.as_deref(),
        Some(fork_b_120.as_str())
    );

    // 3. Once finality_floor actually reaches 120 with fork_b_120 still on the active chain,
    //    GC proceeds cleanly.
    {
        let mut st = node.0.borrow_mut();
        st.finality_floor = 120;
    }
    assert_eq!(
        engine.tick_chain_at(&cid, t_later + 5, m_later + 5, false).unwrap(),
        TickOutcome::Idle
    );
    assert_eq!(engine.gc_count(), 1);
    assert_eq!(engine.journal().burn_count(&cid_hex), 0);

    let _ = std::fs::remove_dir_all(dir);
}
