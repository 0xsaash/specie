//! Level-triggered Bridge-IN reconciliation engine (BRIDGE-IN-RELAYER.md section 8.4).
//! Each tick queries eligibility in chunks of 256 and drops spent burns older than retention_secs,
//! then either rebroadcasts a still-valid cached_batch or proves a new one.
//! A batch is at most MAX_BRIDGE_PROOFS (32) oldest eligible burns with sum of gross <= balance.
//! The proved batch is persisted to cached_batch before sendreleasebatch.
//! An eligible cached batch ends the tick so those burns are never re-proved.

use std::collections::{BTreeMap, HashMap, HashSet};

use specie_prover::poseidon2_w24::Word12;
use specie_prover::state_machine::{release_fee, release_net};

use crate::backend::{BackendError, BurnRecord, ChainProofBackend, Network};
use crate::journal::{CachedBatch, RelayerJournal};
use crate::rpc::{BridgeEligibility, NodeRpc, MAX_ELIGIBILITY_CHUNK};
use crate::wire::{
    batch_id_to_hex, compute_batch_id, encode_unplaced, hex_to_word, word_to_hex,
    UnplacedReleaseItem, MAX_BRIDGE_PROOFS,
};

/// Minimum total release fee (base units) for timed or partial flushes on main and test.
pub const DEFAULT_MIN_BATCH_FEE: u64 = 100;
/// Default minimum Specie confirmations before an unanchored spent burn may be garbage-collected.
pub const DEFAULT_RETENTION_BLOCKS: u64 = 144;
/// Forward wall-clock step above monotonic progress treated as a clock jump rather than real time.
const CLOCK_JUMP_TOLERANCE_SECS: u64 = 60;

#[derive(Debug, Clone)]
pub struct RelayerConfig {
    pub network: Network,
    pub retention_secs: u64,
    pub retention_blocks: u64,
    pub poll_interval_ms: u64,
    pub batch_window_secs: u64,
    pub rebroadcast_interval_secs: u64,
    pub min_batch_fee: u64,
    pub immediate: bool,
}

impl Default for RelayerConfig {
    fn default() -> Self {
        Self {
            network: Network::Main,
            retention_secs: 86_400,
            retention_blocks: DEFAULT_RETENTION_BLOCKS,
            poll_interval_ms: 2_000,
            batch_window_secs: 120,
            rebroadcast_interval_secs: 60,
            min_batch_fee: DEFAULT_MIN_BATCH_FEE,
            immediate: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TickOutcome {
    /// No active burns, not yet eligible, or no flush trigger fired.
    Idle,
    /// The existing cached_batch is still valid and eligible; held without re-proving.
    CachedBatchHeld {
        batch_id: String,
        rebroadcasted: bool,
    },
    /// A new batch is proved, persisted to cached_batch, then submitted to specied.
    ProvedAndSubmitted {
        batch_id: String,
        b_cnt: usize,
        broadcast_ok: bool,
        dropped_bad_nfs: Vec<String>,
    },
    /// Tick aborted on a transient RPC or backend error; journal burns are left unmutated.
    Deferred(String),
}

pub struct RelayerEngine<R: NodeRpc> {
    config: RelayerConfig,
    rpc: R,
    journal: RelayerJournal,
    journal_commit_pending: bool,
    backends: BTreeMap<String, Box<dyn ChainProofBackend>>,
    last_tick_clock: Option<(u64, u64)>,
    gc_count: u64,
}

impl<R: NodeRpc> RelayerEngine<R> {
    pub fn new(config: RelayerConfig, rpc: R, journal: RelayerJournal) -> Self {
        Self {
            config,
            rpc,
            journal,
            // A reopened journal can contain a rename whose directory sync failed.
            journal_commit_pending: true,
            backends: BTreeMap::new(),
            last_tick_clock: None,
            gc_count: 0,
        }
    }

    pub fn gc_count(&self) -> u64 {
        self.gc_count
    }

    pub fn register_backend(&mut self, backend: Box<dyn ChainProofBackend>) -> Result<(), String> {
        if self.config.network == Network::Main && !backend.allows_mainnet() {
            return Err("refusing to register non-mainnet backend when --network=main".to_string());
        }
        let cid_hex = word_to_hex(&backend.chain_id());
        self.backends.insert(cid_hex, backend);
        Ok(())
    }

    pub fn journal(&self) -> &RelayerJournal {
        &self.journal
    }

    pub fn journal_mut(&mut self) -> &mut RelayerJournal {
        self.journal_commit_pending = true;
        &mut self.journal
    }

    fn commit_journal(&mut self) -> Result<(), String> {
        let result = self.journal.save_atomic();
        self.journal_commit_pending = result.is_err();
        result
    }

    pub fn rpc(&self) -> &R {
        &self.rpc
    }

    pub fn rpc_mut(&mut self) -> &mut R {
        &mut self.rpc
    }

    pub fn ingest_burn(&mut self, record: &BurnRecord, now_unix: u64) -> Result<bool, String> {
        let changed = self.journal.ingest_burn(record, now_unix);
        if changed || self.journal_commit_pending {
            self.commit_journal()?;
        }
        Ok(changed)
    }

    /// Run one reconciliation tick for every registered chain.
    pub fn tick_all(&mut self, now_unix: u64, is_startup: bool) -> Vec<(String, Result<TickOutcome, String>)> {
        self.tick_all_at(now_unix, now_unix, is_startup)
    }

    /// Run one reconciliation tick for every registered chain with an explicit monotonic clock.
    pub fn tick_all_at(
        &mut self,
        now_unix: u64,
        now_mono_secs: u64,
        is_startup: bool,
    ) -> Vec<(String, Result<TickOutcome, String>)> {
        let clock_shifted = self.reconcile_wall_clock(now_unix, now_mono_secs);
        let chain_ids: Vec<String> = self.backends.keys().cloned().collect();
        let mut results = Vec::with_capacity(chain_ids.len());
        for cid in chain_ids {
            let r = self.tick_chain_hex(&cid, now_unix, is_startup, clock_shifted);
            results.push((cid, r));
        }
        results
    }

    /// Run one level-triggered reconciliation tick for chain_id.
    pub fn tick_chain(
        &mut self,
        chain_id: &Word12,
        now_unix: u64,
        is_startup: bool,
    ) -> Result<TickOutcome, String> {
        self.tick_chain_at(chain_id, now_unix, now_unix, is_startup)
    }

    /// Run one level-triggered reconciliation tick for chain_id with an explicit monotonic clock.
    pub fn tick_chain_at(
        &mut self,
        chain_id: &Word12,
        now_unix: u64,
        now_mono_secs: u64,
        is_startup: bool,
    ) -> Result<TickOutcome, String> {
        let clock_shifted = self.reconcile_wall_clock(now_unix, now_mono_secs);
        let cid_hex = word_to_hex(chain_id);
        self.tick_chain_hex(&cid_hex, now_unix, is_startup, clock_shifted)
    }

    fn reconcile_wall_clock(&mut self, now_unix: u64, now_mono_secs: u64) -> bool {
        let mut shifted = false;
        if let Some((prev_wall, prev_mono)) = self.last_tick_clock {
            if now_unix > 0 && prev_wall > 0 {
                let wall_delta = now_unix.saturating_sub(prev_wall);
                let mono_delta = now_mono_secs.saturating_sub(prev_mono);
                if wall_delta > mono_delta.saturating_add(CLOCK_JUMP_TOLERANCE_SECS) {
                    let jump = wall_delta - mono_delta;
                    let n = self.journal.shift_spent_timestamps_forward(jump);
                    if n > 0 {
                        eprintln!(
                            "specie-relayer: forward wall-clock jump of {jump}s detected \
                             (wall_delta={wall_delta}s, mono_delta={mono_delta}s); \
                             shifted {n} spent burn timestamp(s) forward"
                        );
                        shifted = true;
                    }
                }
            }
        }
        if now_unix > 0 {
            self.last_tick_clock = Some((now_unix, now_mono_secs));
        }
        shifted
    }

    fn tick_chain_hex(
        &mut self,
        cid_hex: &str,
        now_unix: u64,
        is_startup: bool,
        clock_shifted: bool,
    ) -> Result<TickOutcome, String> {
        let chain_id = hex_to_word(cid_hex)?;
        let allows_mainnet = self
            .backends
            .get(cid_hex)
            .ok_or_else(|| format!("no backend registered for chain {cid_hex}"))?
            .allows_mainnet();

        let entries = self.journal.burns_for_chain(cid_hex);
        if entries.is_empty() {
            return Ok(TickOutcome::Idle);
        }

        let mut nf_words = Vec::with_capacity(entries.len());
        for (nf_hex, _) in &entries {
            nf_words.push(hex_to_word(nf_hex)?);
        }

        let elig = match self.query_eligibility_chunked(&chain_id, &nf_words) {
            Ok(e) => e,
            Err(reason) => return Ok(TickOutcome::Deferred(reason)),
        };

        if elig.chain != self.config.network.as_rpc_str() {
            return Err(format!(
                "network mismatch: relayer configured for --network={}, but specied reports chain={}",
                self.config.network.as_rpc_str(),
                elig.chain
            ));
        }
        if (self.config.network == Network::Main || elig.chain == "main") && !allows_mainnet {
            return Err("refusing to run non-mainnet backend against mainnet specied".to_string());
        }

        struct UnspentItem {
            nf_hex: String,
            ingested_unix: u64,
            record: BurnRecord,
        }

        let mut journal_dirty = clock_shifted;
        let mut unspent: Vec<UnspentItem> = Vec::new();
        let mut unspent_map: HashMap<String, BurnRecord> = HashMap::new();
        let mut block_hashes: HashMap<i64, Option<String>> = HashMap::new();

        for ((nf_hex, jb), &spent) in entries.iter().zip(elig.nullifiers_spent.iter()) {
            if spent {
                let (mut first_h, mut first_hash) =
                    match (jb.first_seen_spent_height, jb.first_seen_spent_tip_hash.as_ref()) {
                        (Some(h), Some(hash)) if elig.tip_height >= h => (h, hash.clone()),
                        _ => {
                            if let Some(slot) = self.journal.burn_mut(cid_hex, nf_hex) {
                                slot.first_seen_spent_height = Some(elig.tip_height);
                                slot.first_seen_spent_tip_hash = Some(elig.tip_hash.clone());
                                journal_dirty = true;
                            }
                            (elig.tip_height, elig.tip_hash.clone())
                        }
                    };
                // Refuse to anchor retention on a pre-epoch (0) or future timestamp.
                let first_t = match jb.first_seen_spent_unix {
                    Some(t) if t > 0 && (now_unix == 0 || t <= now_unix) => Some(t),
                    _ if now_unix > 0 => {
                        if let Some(slot) = self.journal.burn_mut(cid_hex, nf_hex) {
                            slot.first_seen_spent_unix = Some(now_unix);
                            journal_dirty = true;
                        }
                        Some(now_unix)
                    }
                    _ => None,
                };
                let elapsed_secs = first_t
                    .filter(|_| now_unix > 0)
                    .map(|t| now_unix.saturating_sub(t));
                let time_ok = elapsed_secs
                    .map(|d| d >= self.config.retention_secs)
                    .unwrap_or(false);
                let anchored_candidate = elig.finality_floor > 0 && first_h <= elig.finality_floor;
                let blocks_elapsed = elig.tip_height.saturating_sub(first_h).max(0) as u64;
                let depth_candidate = anchored_candidate || blocks_elapsed >= self.config.retention_blocks;
                let mut gc_allowed = false;
                if time_ok && depth_candidate {
                    let active_hash = block_hashes
                        .entry(first_h)
                        .or_insert_with(|| self.rpc.get_block_hash(first_h).ok());
                    match active_hash {
                        Some(h) if h.eq_ignore_ascii_case(&first_hash) => {
                            gc_allowed = true;
                        }
                        Some(_) => {
                            // A reorg replaced the block where this spend was first observed;
                            // re-anchor retention at the current tip rather than trusting the
                            // orphaned height.
                            first_h = elig.tip_height;
                            first_hash = elig.tip_hash.clone();
                            if let Some(slot) = self.journal.burn_mut(cid_hex, nf_hex) {
                                slot.first_seen_spent_height = Some(first_h);
                                slot.first_seen_spent_tip_hash = Some(first_hash);
                                journal_dirty = true;
                            }
                        }
                        None => {}
                    }
                }
                if gc_allowed {
                    if self.journal.remove_burn(cid_hex, nf_hex) {
                        self.gc_count = self.gc_count.saturating_add(1);
                        journal_dirty = true;
                        eprintln!(
                            "specie-relayer: gc spent burn chain={} nf={} first_seen_height={} \
                             tip_height={} finality_floor={} anchored_final={} elapsed_secs={}",
                            &cid_hex[..cid_hex.len().min(16)],
                            &nf_hex[..nf_hex.len().min(16)],
                            first_h,
                            elig.tip_height,
                            elig.finality_floor,
                            anchored_candidate,
                            elapsed_secs.unwrap_or(0),
                        );
                    }
                }
            } else {
                if jb.first_seen_spent_unix.is_some()
                    || jb.first_seen_spent_height.is_some()
                    || jb.first_seen_spent_tip_hash.is_some()
                {
                    if let Some(slot) = self.journal.burn_mut(cid_hex, nf_hex) {
                        slot.first_seen_spent_unix = None;
                        slot.first_seen_spent_height = None;
                        slot.first_seen_spent_tip_hash = None;
                        journal_dirty = true;
                    }
                }
                let rec = jb.record.to_record()?;
                unspent_map.insert(nf_hex.clone(), rec.clone());
                unspent.push(UnspentItem {
                    nf_hex: nf_hex.clone(),
                    ingested_unix: jb.ingested_unix,
                    record: rec,
                });
            }
        }

        unspent.sort_by(|a, b| {
            a.ingested_unix
                .cmp(&b.ingested_unix)
                .then_with(|| a.nf_hex.cmp(&b.nf_hex))
        });

        let mut partial_rival_remainder = false;
        if let Some(cached) = self.journal.cached_batch(cid_hex).cloned() {
            let all_unspent = !cached.member_nfs.is_empty()
                && cached.member_nfs.iter().all(|nf| unspent_map.contains_key(nf));
            let any_spent = cached.member_nfs.iter().any(|nf| !unspent_map.contains_key(nf));
            let proved_anchor = cached.anchor_word().ok();
            let proved_vk = cached.vk_commit_word().ok();
            let proved_contract = cached.burn_contract_word().ok();
            let reg_params_match = proved_anchor.is_some()
                && elig.anchor == proved_anchor
                && proved_vk.is_some()
                && elig.vk_commit == proved_vk
                && proved_contract.is_some()
                && elig.burn_contract == proved_contract;

            let mut cached_gross_sum: u128 = 0;
            let mut all_pass_release_net = true;
            if all_unspent {
                for nf in &cached.member_nfs {
                    let rec = &unspent_map[nf];
                    if release_net(elig.next_height, rec.gross).is_none() {
                        all_pass_release_net = false;
                        break;
                    }
                    cached_gross_sum += rec.gross as u128;
                }
            }
            let balance_covers = cached_gross_sum <= elig.balance as u128;

            if all_unspent
                && elig.registered
                && elig.release_height_eligible
                && reg_params_match
                && balance_covers
                && all_pass_release_net
            {
                if journal_dirty {
                    self.commit_journal()?;
                }
                let mempool = match self.rpc.get_release_mempool() {
                    Ok(m) => m,
                    Err(e) => return Ok(TickOutcome::Deferred(format!("getreleasemempool: {e}"))),
                };
                let in_pool = mempool.batch_ids.contains(&cached.batch_id);
                let due = is_startup
                    || cached.last_broadcast_unix == 0
                    || now_unix.saturating_sub(cached.last_broadcast_unix)
                        >= self.config.rebroadcast_interval_secs;
                let mut rebroadcasted = false;
                let mut clear_on_perm_reject = false;
                if !in_pool && due {
                    let raw = cached.raw_bytes()?;
                    if self.journal_commit_pending {
                        self.commit_journal()?;
                    }
                    match self.rpc.send_release_batch(&raw) {
                        Ok(_) => {
                            if let Some(cb) = self.journal.cached_batch_mut(cid_hex) {
                                cb.last_broadcast_unix = now_unix;
                            }
                            self.commit_journal()?;
                            rebroadcasted = true;
                        }
                        Err(e) if e.is_permanent_batch_reject() => {
                            eprintln!(
                                "specie-relayer: cached batch {} permanently rejected on chain {cid_hex} ({e}); clearing cache for re-prove",
                                cached.batch_id
                            );
                            partial_rival_remainder = true;
                            self.journal.clear_cached_batch(cid_hex);
                            journal_dirty = true;
                            clear_on_perm_reject = true;
                        }
                        Err(e) => {
                            return Ok(TickOutcome::Deferred(format!("rebroadcast sendreleasebatch: {e}")));
                        }
                    }
                }
                if !clear_on_perm_reject {
                    // End the tick: extra unbatched burns wait, and an eligible cached batch is never re-proved.
                    return Ok(TickOutcome::CachedBatchHeld {
                        batch_id: cached.batch_id,
                        rebroadcasted,
                    });
                }
            } else if any_spent || !all_unspent || !reg_params_match || !all_pass_release_net {
                partial_rival_remainder = cached.member_nfs.iter().any(|nf| unspent_map.contains_key(nf));
                self.journal.clear_cached_batch(cid_hex);
                journal_dirty = true;
            } else {
                if journal_dirty {
                    self.commit_journal()?;
                }
                return Ok(TickOutcome::Idle);
            }
        }

        if journal_dirty {
            self.commit_journal()?;
        }

        if !elig.registered || !elig.release_height_eligible || unspent.is_empty() {
            return Ok(TickOutcome::Idle);
        }
        let (Some(anchor), Some(burn_contract), Some(vk_commit)) =
            (elig.anchor, elig.burn_contract, elig.vk_commit)
        else {
            return Ok(TickOutcome::Idle);
        };

        let mut dropped_bad_nfs: Vec<String> = Vec::new();
        let max_iters = unspent.len();

        for _ in 0..max_iters {
            let mut selected_idx: Vec<usize> = Vec::new();
            let mut sum_gross: u128 = 0;
            let mut sum_fee: u64 = 0;
            for (idx, item) in unspent.iter().enumerate() {
                if selected_idx.len() >= MAX_BRIDGE_PROOFS {
                    break;
                }
                if release_net(elig.next_height, item.record.gross).is_none() {
                    continue;
                }
                let next_gross = sum_gross + item.record.gross as u128;
                if next_gross > elig.balance as u128 {
                    continue;
                }
                sum_gross = next_gross;
                sum_fee = sum_fee.saturating_add(release_fee(elig.next_height, item.record.gross));
                selected_idx.push(idx);
            }

            if selected_idx.is_empty() {
                return Ok(TickOutcome::Idle);
            }

            let oldest_age = now_unix.saturating_sub(unspent[selected_idx[0]].ingested_unix);
            let flush = selected_idx.len() == MAX_BRIDGE_PROOFS
                || (partial_rival_remainder && sum_fee >= self.config.min_batch_fee)
                || (oldest_age >= self.config.batch_window_secs && sum_fee >= self.config.min_batch_fee)
                || (self.config.immediate && !selected_idx.is_empty());

            if !flush {
                return Ok(TickOutcome::Idle);
            }

            let selected_records: Vec<BurnRecord> = selected_idx
                .iter()
                .map(|&i| unspent[i].record.clone())
                .collect();
            let selected_nfs: Vec<String> = selected_idx
                .iter()
                .map(|&i| unspent[i].nf_hex.clone())
                .collect();

            let prove_res = {
                let backend = self
                    .backends
                    .get(cid_hex)
                    .ok_or_else(|| format!("missing backend for {cid_hex}"))?;
                backend.prove_batch(&anchor, &burn_contract, &vk_commit, &selected_records)
            };

            match prove_res {
                Ok(proved) => {
                    let wire_items: Vec<UnplacedReleaseItem> = selected_records
                        .iter()
                        .map(|r| UnplacedReleaseItem {
                            chain_id: r.chain_id,
                            gross: r.gross,
                            dest: r.dest_owner,
                            nf: r.derived_nf(),
                        })
                        .collect();
                    let raw = encode_unplaced(
                        &wire_items,
                        &proved.proof_bytes,
                        &proved.vk_bytes,
                        &proved.param_words,
                    )?;
                    let batch_id = batch_id_to_hex(&compute_batch_id(&raw));
                    let b_cnt = selected_records.len();

                    // Persist cached_batch before sendreleasebatch so a crash still retries the same proof.
                    self.journal.set_cached_batch(
                        cid_hex.to_string(),
                        CachedBatch {
                            batch_id: batch_id.clone(),
                            raw_batch_hex: hex::encode(&raw),
                            proved_anchor: word_to_hex(&anchor),
                            proved_vk_commit: word_to_hex(&vk_commit),
                            proved_burn_contract: word_to_hex(&burn_contract),
                            member_nfs: selected_nfs,
                            last_broadcast_unix: 0,
                        },
                    );
                    self.commit_journal()?;

                    let broadcast_ok = match self.rpc.send_release_batch(&raw) {
                        Ok(_) => {
                            if let Some(cb) = self.journal.cached_batch_mut(cid_hex) {
                                cb.last_broadcast_unix = now_unix;
                            }
                            self.commit_journal()?;
                            true
                        }
                        Err(e) if e.is_permanent_batch_reject() => {
                            eprintln!(
                                "specie-relayer: newly proved batch {batch_id} permanently rejected on chain {cid_hex} ({e}); clearing cache"
                            );
                            self.journal.clear_cached_batch(cid_hex);
                            self.commit_journal()?;
                            false
                        }
                        Err(e) => {
                            eprintln!(
                                "specie-relayer: sendreleasebatch failed on chain {cid_hex} (cached for retry): {e}"
                            );
                            false
                        }
                    };

                    return Ok(TickOutcome::ProvedAndSubmitted {
                        batch_id,
                        b_cnt,
                        broadcast_ok,
                        dropped_bad_nfs,
                    });
                }
                Err(BackendError::InvalidBurnWitness { bad_nfs, reason }) => {
                    let selected_set: HashSet<&str> =
                        selected_nfs.iter().map(|s| s.as_str()).collect();
                    let offending: HashSet<String> = bad_nfs
                        .iter()
                        .map(word_to_hex)
                        .filter(|nf| selected_set.contains(nf.as_str()))
                        .collect();

                    // Empty intersection is treated as transient: no burn is dropped.
                    if offending.is_empty() {
                        return Ok(TickOutcome::Deferred(format!(
                            "backend returned InvalidBurnWitness with no matching selected nfs ({reason})"
                        )));
                    }

                    eprintln!(
                        "specie-relayer: dropping {} invalid burn witness(es) on chain {}: {}",
                        offending.len(),
                        cid_hex,
                        reason
                    );
                    for nf_hex in &offending {
                        self.journal.remove_burn(cid_hex, nf_hex);
                        dropped_bad_nfs.push(nf_hex.clone());
                    }
                    self.commit_journal()?;
                    unspent.retain(|item| !offending.contains(&item.nf_hex));
                    if unspent.is_empty() {
                        return Ok(TickOutcome::Idle);
                    }
                }
                Err(BackendError::Transient(msg)) => {
                    return Ok(TickOutcome::Deferred(format!("backend transient error: {msg}")));
                }
            }
        }

        Ok(TickOutcome::Idle)
    }

    fn query_eligibility_chunked(
        &self,
        chain_id: &Word12,
        nfs: &[Word12],
    ) -> Result<BridgeEligibility, String> {
        let mut combined: Option<BridgeEligibility> = None;
        for chunk in nfs.chunks(MAX_ELIGIBILITY_CHUNK) {
            let part = self
                .rpc
                .get_bridge_eligibility(chain_id, chunk)
                .map_err(|e| format!("getbridgeeligibility failed: {e}"))?;
            match &mut combined {
                None => combined = Some(part),
                Some(acc) => {
                    if acc.tip_hash != part.tip_hash {
                        return Err(format!(
                            "chunk tip_hash changed mid-query ({} != {}); aborting tick",
                            acc.tip_hash, part.tip_hash
                        ));
                    }
                    acc.nullifiers_spent.extend_from_slice(&part.nullifiers_spent);
                }
            }
        }
        combined.ok_or_else(|| "empty nullifier list".to_string())
    }
}
