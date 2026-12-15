// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ReleaseMempool implementation: conflict index, atomic insert, and tip revalidation.
// The (chain_id, nf) index keeps pooled batches pairwise disjoint. Replacement and
// capacity eviction use a strict fee inequality. Revalidation evicts batches that
// fail height, registration, reserve, nullifier or fee-floor checks, and recomputes
// total_fee for survivors so ranking tracks the live fee schedule.

#include <mempool/release_mempool.hpp>

#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>

#include <algorithm>
#include <set>

namespace specie::mempool {

std::vector<tx::BatchId> ReleaseMempool::FindConflicts(const tx::ReleaseBatch& batch) const {
  std::set<tx::BatchId> conflicts;
  for (const auto& rec : batch.records) {
    const auto it = m_nf_index.find({rec.chain_id, rec.nf});
    if (it != m_nf_index.end()) {
      conflicts.insert(it->second);
    }
  }
  return std::vector<tx::BatchId>(conflicts.begin(), conflicts.end());
}

std::optional<tx::BatchId> ReleaseMempool::LowestPriorityId() const {
  if (m_entries.empty())
    return std::nullopt;
  const ReleaseMempoolEntry* worst = nullptr;
  for (const auto& [id, e] : m_entries) {
    if (!worst || e.total_fee < worst->total_fee || (e.total_fee == worst->total_fee && e.seq > worst->seq)) {
      worst = &e;
    }
  }
  return worst->batch_id;
}

void ReleaseMempool::EraseInternal(const tx::BatchId& id) {
  const auto it = m_entries.find(id);
  if (it == m_entries.end())
    return;
  for (const auto& rec : it->second.batch.records) {
    const auto nit = m_nf_index.find({rec.chain_id, rec.nf});
    if (nit != m_nf_index.end() && nit->second == id) {
      m_nf_index.erase(nit);
    }
  }
  if (m_total_bytes >= it->second.raw_bytes.size()) {
    m_total_bytes -= it->second.raw_bytes.size();
  } else {
    m_total_bytes = 0;
  }
  m_entries.erase(it);
}

ReleasePoolInsertResult ReleaseMempool::CheckHeadroom(const tx::ReleaseBatch& batch,
                                                      uint64_t total_fee,
                                                      uint64_t min_release_batch_fee) const {
  if (total_fee < min_release_batch_fee) {
    return ReleasePoolInsertResult::FeeTooLow;
  }
  const auto conflicts = FindConflicts(batch);
  if (!conflicts.empty()) {
    unsigned __int128 sum_conflict = 0;
    for (const auto& cid : conflicts) {
      const auto it = m_entries.find(cid);
      if (it != m_entries.end()) {
        sum_conflict += static_cast<unsigned __int128>(it->second.total_fee);
      }
    }
    if (static_cast<unsigned __int128>(total_fee) <= sum_conflict) {
      return ReleasePoolInsertResult::ConflictLowerFee;
    }
    return ReleasePoolInsertResult::Admitted;
  }
  if (m_entries.size() >= MAX_RELEASE_MEMPOOL_BATCHES) {
    const auto worst_id = LowestPriorityId();
    if (worst_id) {
      const auto& min_entry = m_entries.at(*worst_id);
      if (total_fee <= min_entry.total_fee) {
        return ReleasePoolInsertResult::PoolFull;
      }
    }
  }
  return ReleasePoolInsertResult::Admitted;
}

ReleasePoolInsertResult ReleaseMempool::InsertAtomic(ReleaseMempoolEntry entry,
                                                     uint64_t min_release_batch_fee,
                                                     std::vector<tx::BatchId>* evicted) {
  if (evicted)
    evicted->clear();
  if (m_entries.count(entry.batch_id) != 0) {
    return ReleasePoolInsertResult::Duplicate;
  }
  if (entry.total_fee < min_release_batch_fee) {
    return ReleasePoolInsertResult::FeeTooLow;
  }

  const auto conflicts = FindConflicts(entry.batch);
  if (!conflicts.empty()) {
    unsigned __int128 sum_conflict = 0;
    for (const auto& cid : conflicts) {
      const auto it = m_entries.find(cid);
      if (it != m_entries.end()) {
        sum_conflict += static_cast<unsigned __int128>(it->second.total_fee);
      }
    }
    if (static_cast<unsigned __int128>(entry.total_fee) <= sum_conflict) {
      return ReleasePoolInsertResult::ConflictLowerFee;
    }
    for (const auto& cid : conflicts) {
      EraseInternal(cid);
      if (evicted)
        evicted->push_back(cid);
    }
  } else if (m_entries.size() >= MAX_RELEASE_MEMPOOL_BATCHES) {
    const auto worst_id = LowestPriorityId();
    if (worst_id) {
      const auto& min_entry = m_entries.at(*worst_id);
      if (entry.total_fee <= min_entry.total_fee) {
        return ReleasePoolInsertResult::PoolFull;
      }
      const tx::BatchId ev_id = *worst_id;
      EraseInternal(ev_id);
      if (evicted)
        evicted->push_back(ev_id);
    }
  }

  entry.seq = m_next_seq++;
  const tx::BatchId id = entry.batch_id;
  m_total_bytes += entry.raw_bytes.size();
  for (const auto& rec : entry.batch.records) {
    m_nf_index[{rec.chain_id, rec.nf}] = id;
  }
  m_entries.emplace(id, std::move(entry));
  return ReleasePoolInsertResult::Admitted;
}

std::size_t ReleaseMempool::RevalidateAgainstTip(uint64_t cur_tip_height,
                                                 const chainstate::BridgeState& bridge,
                                                 std::vector<tx::BatchId>* evicted) {
  if (evicted)
    evicted->clear();
  const uint64_t next_height = cur_tip_height + 1;
  const bool height_ok = next_height > static_cast<uint64_t>(specie::consensus::AGG_LAG);

  std::vector<tx::BatchId> to_evict;
  for (auto& [id, e] : m_entries) {
    bool invalid = false;

    if (!height_ok) {
      invalid = true;
    }

    if (!invalid) {
      if (!bridge.IsRegistered(e.chain_id)) {
        invalid = true;
      } else {
        const auto rw = bridge.RegWordsFor(e.chain_id);
        const auto anc = bridge.AnchorFor(e.chain_id);
        if (!rw || !anc || !(*rw == e.reg_words) || !(*anc == e.anchor)) {
          invalid = true;
        }
      }
    }

    if (!invalid && e.total_gross > bridge.Balance(e.chain_id)) {
      invalid = true;
    }

    uint64_t new_total_fee = 0;
    if (!invalid) {
      for (const auto& rec : e.batch.records) {
        if (bridge.IsNullifierSpent(e.chain_id, rec.nf)) {
          invalid = true;
          break;
        }
        tx::BlockRelease tmp{};
        tmp.chain_id = rec.chain_id;
        tmp.gross = rec.gross;
        tmp.dest = rec.dest;
        tmp.nf = rec.nf;
        specie::consensus::ReleaseEffect eff{};
        if (specie::consensus::CheckRelease(tmp, next_height, eff) != specie::consensus::ReleaseGateError::Ok) {
          invalid = true;
          break;
        }
        new_total_fee += eff.fee;
      }
    }

    if (invalid) {
      to_evict.push_back(id);
    } else {
      e.total_fee = new_total_fee;
    }
  }

  for (const auto& id : to_evict) {
    EraseInternal(id);
    if (evicted)
      evicted->push_back(id);
  }
  return to_evict.size();
}

std::vector<ReleaseMempoolEntry> ReleaseMempool::CollectOrdered() const {
  std::vector<ReleaseMempoolEntry> out;
  out.reserve(m_entries.size());
  for (const auto& [id, e] : m_entries) {
    out.push_back(e);
  }
  std::sort(out.begin(), out.end(), [](const ReleaseMempoolEntry& a, const ReleaseMempoolEntry& b) {
    if (a.total_fee != b.total_fee)
      return a.total_fee > b.total_fee;
    return a.seq < b.seq;
  });
  return out;
}

bool ReleaseMempool::GetRawBytes(const tx::BatchId& id, std::vector<uint8_t>& out) const {
  const auto it = m_entries.find(id);
  if (it == m_entries.end())
    return false;
  out = it->second.raw_bytes;
  return true;
}

std::optional<ReleaseMempoolEntry> ReleaseMempool::GetEntry(const tx::BatchId& id) const {
  const auto it = m_entries.find(id);
  if (it == m_entries.end())
    return std::nullopt;
  return it->second;
}

void ReleaseMempool::Clear() {
  m_entries.clear();
  m_nf_index.clear();
  m_total_bytes = 0;
}

}
