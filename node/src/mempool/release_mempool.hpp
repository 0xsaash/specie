// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// ReleaseMempool: a RAM pool of verified unplaced bridge-in ReleaseBatch objects.
// Holds at most 64 batches. Pooled batches are pairwise nullifier-disjoint; a
// candidate replaces overlapping entries iff its total fee strictly exceeds theirs.
// At capacity with no conflicts, it evicts the lowest-fee entry (oldest kept on ties)
// iff the candidate's fee is strictly higher. RevalidateAgainstTip runs on connect
// and disconnect. Callers hold the owning tip-and-pool lock. See BRIDGE-IN-RELAYER.md.

#ifndef SPECIE_MEMPOOL_RELEASE_MEMPOOL_HPP
#define SPECIE_MEMPOOL_RELEASE_MEMPOOL_HPP

#include <chainstate/bridge_state.hpp>
#include <tx/release_batch.hpp>
#include <uint256.h>

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <utility>
#include <vector>

namespace specie::mempool {

inline constexpr std::size_t MAX_RELEASE_MEMPOOL_BATCHES = 64;
inline constexpr std::size_t MAX_CONFLICTS_PER_NF = 1;
// Default minimum total release fee in base units; 0 disables the floor.
inline constexpr uint64_t DEFAULT_MIN_RELEASE_BATCH_FEE = 100;

struct ReleaseMempoolEntry {
  tx::BatchId batch_id{};
  std::vector<uint8_t> raw_bytes;
  tx::ReleaseBatch batch;
  tx::Word chain_id{};
  uint64_t total_gross{0};
  uint64_t total_fee{0};
  chainstate::BridgeState::RegWords reg_words{};
  tx::Word anchor{};
  uint256 admission_tip_hash{};
  int64_t admission_time{0};
  uint64_t seq{0};
};

enum class ReleasePoolInsertResult {
  Admitted,
  Duplicate,
  FeeTooLow,
  ConflictLowerFee,
  PoolFull,
};

class ReleaseMempool {
public:
  ReleaseMempool() = default;

  // Read-only fee-floor, conflict-replacement and capacity check; does not mutate the pool.
  ReleasePoolInsertResult CheckHeadroom(const tx::ReleaseBatch& batch,
                                        uint64_t total_fee,
                                        uint64_t min_release_batch_fee) const;

  // Inserts a verified batch, atomically evicting lower-fee conflicts or the tail.
  ReleasePoolInsertResult InsertAtomic(ReleaseMempoolEntry entry,
                                       uint64_t min_release_batch_fee,
                                       std::vector<tx::BatchId>* evicted = nullptr);

  // Evicts batches invalid at the new tip and recomputes surviving total fees.
  std::size_t RevalidateAgainstTip(uint64_t cur_tip_height,
                                   const chainstate::BridgeState& bridge,
                                   std::vector<tx::BatchId>* evicted = nullptr);

  // Pooled entries in descending total fee, oldest first on a tie.
  std::vector<ReleaseMempoolEntry> CollectOrdered() const;

  bool Contains(const tx::BatchId& id) const { return m_entries.count(id) != 0; }
  bool GetRawBytes(const tx::BatchId& id, std::vector<uint8_t>& out) const;
  std::optional<ReleaseMempoolEntry> GetEntry(const tx::BatchId& id) const;

  std::size_t Size() const { return m_entries.size(); }
  std::size_t TotalBytes() const { return m_total_bytes; }
  uint64_t TotalAdmitted() const { return m_next_seq; }
  void Clear();

private:
  using NfKey = std::pair<tx::Word, tx::Word>;

  std::vector<tx::BatchId> FindConflicts(const tx::ReleaseBatch& batch) const;
  std::optional<tx::BatchId> LowestPriorityId() const;
  void EraseInternal(const tx::BatchId& id);

  std::map<tx::BatchId, ReleaseMempoolEntry> m_entries;
  std::map<NfKey, tx::BatchId> m_nf_index;
  std::size_t m_total_bytes{0};
  uint64_t m_next_seq{1};
};

}

#endif
