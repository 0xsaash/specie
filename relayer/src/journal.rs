//! Crash-safe two-map JSON journal for the Bridge-IN relayer (BRIDGE-IN-RELAYER.md section 8.3).
//! Stores burns keyed by (chain_id, nf), including source_proof_witness, and at most one
//! cached_batch per chain. Specie block hashes, heights, cursors, and locators are not persisted.
//! A commit syncs the temp file, renames it onto the journal and syncs its directory on Unix.
//! ingest_burn inserts, or replaces an unspent uncached record in place, preserving ingested_unix.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use specie_prover::poseidon2_w24::Word12;

use crate::backend::BurnRecord;
use crate::wire::{hex_to_word, word_to_hex};

fn default_regtest_domain() -> [u32; 4] {
    specie_prover::signing_domain::Network::Regtest.domain_limbs(0)
}

/// Hex JSON form of a BurnRecord stored inside a JournalBurn.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoredBurnRecord {
    pub chain_id: String,
    pub burn_id: String,
    pub gross: u64,
    pub dest_owner: String,
    pub source_proof_witness_hex: String,
    #[serde(default = "default_regtest_domain")]
    pub domain: [u32; 4],
}

impl StoredBurnRecord {
    pub fn from_record(r: &BurnRecord) -> Self {
        Self {
            chain_id: word_to_hex(&r.chain_id),
            burn_id: word_to_hex(&r.burn_id),
            gross: r.gross,
            dest_owner: word_to_hex(&r.dest_owner),
            source_proof_witness_hex: hex::encode(&r.source_proof_witness),
            domain: r.domain,
        }
    }

    pub fn to_record(&self) -> Result<BurnRecord, String> {
        Ok(BurnRecord {
            chain_id: hex_to_word(&self.chain_id)?,
            burn_id: hex_to_word(&self.burn_id)?,
            gross: self.gross,
            dest_owner: hex_to_word(&self.dest_owner)?,
            source_proof_witness: hex::decode(&self.source_proof_witness_hex)
                .map_err(|e| format!("source_proof_witness_hex: {e}"))?,
            domain: self.domain,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct JournalBurn {
    pub record: StoredBurnRecord,
    pub ingested_unix: u64,
    pub first_seen_spent_unix: Option<u64>,
    #[serde(default)]
    pub first_seen_spent_height: Option<i64>,
    #[serde(default)]
    pub first_seen_spent_tip_hash: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CachedBatch {
    pub batch_id: String,
    pub raw_batch_hex: String,
    pub proved_anchor: String,
    #[serde(default)]
    pub proved_vk_commit: String,
    #[serde(default)]
    pub proved_burn_contract: String,
    pub member_nfs: Vec<String>,
    pub last_broadcast_unix: u64,
}

impl CachedBatch {
    pub fn raw_bytes(&self) -> Result<Vec<u8>, String> {
        hex::decode(&self.raw_batch_hex).map_err(|e| format!("cached_batch raw_batch_hex: {e}"))
    }

    pub fn anchor_word(&self) -> Result<Word12, String> {
        hex_to_word(&self.proved_anchor)
    }

    pub fn vk_commit_word(&self) -> Result<Word12, String> {
        hex_to_word(&self.proved_vk_commit)
    }

    pub fn burn_contract_word(&self) -> Result<Word12, String> {
        hex_to_word(&self.proved_burn_contract)
    }
}

#[derive(Debug, Default, Clone, Serialize, Deserialize)]
struct JournalDisk {
    burns: BTreeMap<String, JournalBurn>,
    cached_batch: BTreeMap<String, CachedBatch>,
}

/// On-disk two-map journal with atomic temp-file, fsync, and rename commits.
#[derive(Debug, Clone)]
pub struct RelayerJournal {
    path: PathBuf,
    burns: BTreeMap<(String, String), JournalBurn>,
    cached_batch: BTreeMap<String, CachedBatch>,
}

#[cfg(unix)]
fn sync_directory(path: &Path) -> std::io::Result<()> {
    use std::io;
    use std::os::{fd::IntoRawFd, unix::fs::OpenOptionsExt};

    let dir = File::options()
        .read(true)
        .custom_flags(libc::O_DIRECTORY)
        .open(path)?;
    loop {
        match dir.sync_all() {
            Ok(()) => break,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            // Some filesystems reject fsync on a read-only directory descriptor.
            Err(e) if matches!(e.raw_os_error(), Some(libc::EINVAL | libc::EBADF)) => break,
            Err(e) => return Err(e),
        }
    }
    // SAFETY: into_raw_fd transfers ownership. Close it once and report any delayed error.
    if unsafe { libc::close(dir.into_raw_fd()) } == -1 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

impl RelayerJournal {
    pub fn load_or_create(path: impl Into<PathBuf>) -> Result<Self, String> {
        let path = path.into();
        let data = match fs::read(&path) {
            Ok(data) => data,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Ok(Self {
                    path,
                    burns: BTreeMap::new(),
                    cached_batch: BTreeMap::new(),
                });
            }
            Err(e) => return Err(format!("read journal {}: {e}", path.display())),
        };
        let disk: JournalDisk =
            serde_json::from_slice(&data).map_err(|e| format!("parse journal {}: {e}", path.display()))?;
        let mut burns = BTreeMap::new();
        for (k, v) in disk.burns {
            let (cid, nf) = k
                .split_once(':')
                .ok_or_else(|| format!("corrupt burn key '{k}' in journal"))?;
            burns.insert((cid.to_string(), nf.to_string()), v);
        }
        Ok(Self {
            path,
            burns,
            cached_batch: disk.cached_batch,
        })
    }

    /// Publish the complete journal and commit its directory entry on Unix.
    pub fn save_atomic(&self) -> Result<(), String> {
        let parent = self
            .path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        fs::create_dir_all(parent)
            .map_err(|e| format!("create journal dir {}: {e}", parent.display()))?;
        let mut disk = JournalDisk::default();
        for ((cid, nf), entry) in &self.burns {
            disk.burns.insert(format!("{cid}:{nf}"), entry.clone());
        }
        disk.cached_batch = self.cached_batch.clone();

        let bytes = serde_json::to_vec_pretty(&disk).map_err(|e| format!("serialize journal: {e}"))?;
        let mut tmp_path = self.path.as_os_str().to_os_string();
        tmp_path.push(".tmp");
        let tmp = PathBuf::from(tmp_path);

        {
            let mut f = File::create(&tmp).map_err(|e| format!("create {}: {e}", tmp.display()))?;
            f.write_all(&bytes)
                .map_err(|e| format!("write {}: {e}", tmp.display()))?;
            f.sync_all()
                .map_err(|e| format!("fsync {}: {e}", tmp.display()))?;
        }
        fs::rename(&tmp, &self.path)
            .map_err(|e| format!("rename {} -> {}: {e}", tmp.display(), self.path.display()))?;
        #[cfg(unix)]
        sync_directory(parent).map_err(|e| format!("sync journal dir {}: {e}", parent.display()))?;
        Ok(())
    }

    /// Insert or replace an unspent, uncached burn; returns true if the journal changed.
    pub fn ingest_burn(&mut self, record: &BurnRecord, now_unix: u64) -> bool {
        let cid_hex = word_to_hex(&record.chain_id);
        let nf_hex = word_to_hex(&record.derived_nf());
        let stored = StoredBurnRecord::from_record(record);
        let key = (cid_hex.clone(), nf_hex.clone());

        if let Some(existing) = self.burns.get_mut(&key) {
            let in_cached = self
                .cached_batch
                .get(&cid_hex)
                .map(|cb| cb.member_nfs.iter().any(|m| m == &nf_hex))
                .unwrap_or(false);
            // Replace the record in place and keep ingested_unix so a corrected witness does not reset age.
            if existing.first_seen_spent_unix.is_none()
                && existing.first_seen_spent_height.is_none()
                && existing.first_seen_spent_tip_hash.is_none()
                && !in_cached
                && existing.record != stored
            {
                existing.record = stored;
                return true;
            }
            return false;
        }

        self.burns.insert(
            key,
            JournalBurn {
                record: stored,
                ingested_unix: now_unix,
                first_seen_spent_unix: None,
                first_seen_spent_height: None,
                first_seen_spent_tip_hash: None,
            },
        );
        true
    }

    pub fn burns_for_chain(&self, chain_id_hex: &str) -> Vec<(String, JournalBurn)> {
        self.burns
            .iter()
            .filter(|((cid, _), _)| cid == chain_id_hex)
            .map(|((_, nf), b)| (nf.clone(), b.clone()))
            .collect()
    }

    pub fn burn_mut(&mut self, chain_id_hex: &str, nf_hex: &str) -> Option<&mut JournalBurn> {
        self.burns.get_mut(&(chain_id_hex.to_string(), nf_hex.to_string()))
    }

    pub fn remove_burn(&mut self, chain_id_hex: &str, nf_hex: &str) -> bool {
        self.burns
            .remove(&(chain_id_hex.to_string(), nf_hex.to_string()))
            .is_some()
    }

    /// Shift all non-zero first_seen_spent_unix timestamps forward by jump_secs so a forward
    /// wall-clock jump does not shorten spent-burn retention.
    pub fn shift_spent_timestamps_forward(&mut self, jump_secs: u64) -> usize {
        if jump_secs == 0 {
            return 0;
        }
        let mut shifted = 0usize;
        for entry in self.burns.values_mut() {
            if let Some(t) = entry.first_seen_spent_unix {
                if t > 0 {
                    entry.first_seen_spent_unix = Some(t.saturating_add(jump_secs));
                    shifted += 1;
                }
            }
        }
        shifted
    }

    pub fn burn_count(&self, chain_id_hex: &str) -> usize {
        self.burns.keys().filter(|(cid, _)| cid == chain_id_hex).count()
    }

    pub fn cached_batch(&self, chain_id_hex: &str) -> Option<&CachedBatch> {
        self.cached_batch.get(chain_id_hex)
    }

    pub fn cached_batch_mut(&mut self, chain_id_hex: &str) -> Option<&mut CachedBatch> {
        self.cached_batch.get_mut(chain_id_hex)
    }

    pub fn set_cached_batch(&mut self, chain_id_hex: String, batch: CachedBatch) {
        self.cached_batch.insert(chain_id_hex, batch);
    }

    pub fn clear_cached_batch(&mut self, chain_id_hex: &str) -> Option<CachedBatch> {
        self.cached_batch.remove(chain_id_hex)
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

/// Parse .json/.jsonl burns in spool_dir, ingest them, and move files to processed/.
pub fn ingest_spool_dir(
    spool_dir: &Path,
    journal: &mut RelayerJournal,
    now_unix: u64,
) -> Result<usize, String> {
    if !spool_dir.exists() {
        return Ok(0);
    }
    let processed_dir = spool_dir.join("processed");
    let mut entries: Vec<PathBuf> = fs::read_dir(spool_dir)
        .map_err(|e| format!("read spool dir {}: {e}", spool_dir.display()))?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| {
            p.is_file()
                && matches!(
                    p.extension().and_then(|s| s.to_str()),
                    Some("json") | Some("jsonl")
                )
        })
        .collect();
    entries.sort();

    let mut ingested = 0usize;
    for path in entries {
        let content = fs::read_to_string(&path)
            .map_err(|e| format!("read spool file {}: {e}", path.display()))?;
        let mut parsed_records = Vec::new();
        if path.extension().and_then(|s| s.to_str()) == Some("jsonl") {
            for (idx, line) in content.lines().enumerate() {
                let trimmed = line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                let stored: StoredBurnRecord = serde_json::from_str(trimmed).map_err(|e| {
                    format!("parse {}:{} failed: {e}", path.display(), idx + 1)
                })?;
                parsed_records.push(stored.to_record()?);
            }
        } else {
            let trimmed = content.trim();
            if trimmed.starts_with('[') {
                let list: Vec<StoredBurnRecord> = serde_json::from_str(trimmed)
                    .map_err(|e| format!("parse {}: {e}", path.display()))?;
                for stored in list {
                    parsed_records.push(stored.to_record()?);
                }
            } else if !trimmed.is_empty() {
                let stored: StoredBurnRecord = serde_json::from_str(trimmed)
                    .map_err(|e| format!("parse {}: {e}", path.display()))?;
                parsed_records.push(stored.to_record()?);
            }
        }

        for rec in &parsed_records {
            if journal.ingest_burn(rec, now_unix) {
                ingested += 1;
            }
        }
        journal.save_atomic()?;
        fs::create_dir_all(&processed_dir)
            .map_err(|e| format!("create {}: {e}", processed_dir.display()))?;
        if let Some(fname) = path.file_name() {
            let _ = fs::rename(&path, processed_dir.join(fname));
        }
    }
    Ok(ingested)
}
