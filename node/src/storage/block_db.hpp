// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// BlockDB: the block index, committed-tip pointer and mutation journal in one LevelDB.
//
// The committed-tip pointer (height, hash, coin-state root) is the single linearization point:
// a connect or disconnect commit is one synced WriteBatch holding the index entry and tip flip.
//
// Journals are never pruned. While reorg depth is unbounded (finality comes only from the Bitcoin
// anchor floor) any pruning depth D would make a deeper reorg find a journal missing, halting
// the node. A prune must arrive together with a reinstated reorg-depth bound at least as large.
//
// The layer is byte-typed: digests and values are raw bytes, passed as 32-byte spans.

#ifndef SPECIE_STORAGE_BLOCK_DB_H
#define SPECIE_STORAGE_BLOCK_DB_H

#include <array>
#include <cstdint>
#include <filesystem>
#include <functional>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace leveldb {
class Env;
}

namespace specie::storage {

struct TipPointer {
  uint64_t height{0};
  std::array<uint8_t, 32> hash{};
  std::array<uint8_t, 48> root{};
};

class BlockDB {
public:
  BlockDB(const std::filesystem::path& dir,
          bool memory_only = false,
          bool wipe = false,
          leveldb::Env* testing_env = nullptr);
  ~BlockDB();
  BlockDB(const BlockDB&) = delete;
  BlockDB& operator=(const BlockDB&) = delete;

  // Writes the block's mutation journal under a big-endian height key, synced.
  void WriteJournal(uint64_t height, std::span<const uint8_t> hash32, std::span<const uint8_t> journal);
  bool ReadJournal(uint64_t height, std::span<const uint8_t> hash32, std::vector<uint8_t>& out) const;

  // Atomically writes the block's index entry and flips the tip in one synced batch.
  void CommitConnect(std::span<const uint8_t> block_hash32,
                     std::span<const uint8_t> index_entry,
                     const TipPointer& new_tip);

  // Writes only the tip (the disconnect flip back to the parent) in one synced batch.
  void CommitTip(const TipPointer& new_tip);

  bool ReadTip(TipPointer& out) const;
  // True iff the tip key exists, even when its value is malformed.
  bool HasTipKey() const;
  // True iff at least one block index entry exists.
  bool AnyIndexEntry() const;
  bool ReadIndex(std::span<const uint8_t> block_hash32, std::vector<uint8_t>& out) const;

  // Reads every persisted (block hash, index entry) pair; sets complete=false if any was skipped.
  void ReadAllIndexEntries(std::vector<std::pair<std::array<uint8_t, 32>, std::vector<uint8_t>>>& out,
                           bool* complete = nullptr) const;

  // Records each txid's first inclusion. Disconnect only erases records owned by that block.
  void WriteTxLocations(const std::vector<std::array<uint8_t, 48>>& txids, std::span<const uint8_t> block_hash32);
  bool ReadTxLocation(std::span<const uint8_t> txid48, std::array<uint8_t, 32>& block_hash_out) const;
  void EraseTxLocations(const std::vector<std::array<uint8_t, 48>>& txids, std::span<const uint8_t> block_hash32);

  // Writes a block's FAILED index entry and its failed-set mark in one synced batch.
  void MarkFailedAtomic(std::span<const uint8_t> block_hash32, std::span<const uint8_t> index_entry);

  // Persists one block index entry, synced, without moving the tip.
  void WriteIndexSync(std::span<const uint8_t> block_hash32, std::span<const uint8_t> index_entry);

  // Records the in-progress connect so recovery can find its journal after a crash.
  void WritePendingConnect(uint64_t height, std::span<const uint8_t> hash32);
  bool ReadPendingConnect(uint64_t& height, std::array<uint8_t, 32>& hash) const;
  void ClearPendingConnect();

  // Durably marks a block as failed with one synced single-key write.
  void AddFailedMark(std::span<const uint8_t> block_hash32);
  void RemoveFailedMark(std::span<const uint8_t> block_hash32);
  // Reads the failed-block set; complete=false means the scan skipped entries.
  void ReadFailedMarks(std::vector<std::array<uint8_t, 32>>& out, bool* complete = nullptr) const;

  // Persists the monotonic Bitcoin-final height together with its Specie block hash and optional
  // justifying Bitcoin anchor (height, block hash, txid); rejects heights >= 2^63.
  struct FinalityFloorRecord {
    uint64_t height{0};
    bool has_identity{false};
    std::array<uint8_t, 32> block_hash{};
    bool has_btc_anchor{false};
    int64_t btc_block_height{0};
    std::array<uint8_t, 32> btc_block_hash{};
    std::array<uint8_t, 32> btc_txid{};
  };
  [[nodiscard]] bool WriteFinalityFloorRecord(const FinalityFloorRecord& rec);
  bool ReadFinalityFloorRecord(FinalityFloorRecord& out) const;

  // Persists the monotonic Bitcoin-final height (legacy bare-height form); false on DB error.
  [[nodiscard]] bool WriteFinalityFloor(uint64_t height);

  bool ReadFinalityFloor(uint64_t& height) const;
  // True iff the finality-floor key exists, even when its value is malformed.
  bool HasFinalityFloorKey() const;

  // spec: rule:btcfinality
  // Durably latches Bitcoin-anchor conflicts as a bounded list until an operator clears by height.
  struct AnchorConflictRecord {
    uint64_t height{0};
    std::array<uint8_t, 32> our_id{};
    std::array<uint8_t, 32> anchored_id{};
    std::array<uint8_t, 32> btc_txid{};
  };
  [[nodiscard]] bool WriteAnchorConflicts(const std::vector<AnchorConflictRecord>& list);
  bool ReadAnchorConflicts(std::vector<AnchorConflictRecord>& out) const;
  bool HasAnchorConflictKey() const;
  [[nodiscard]] bool WriteAnchorConflict(uint64_t height,
                                         std::span<const uint8_t> our_id32,
                                         std::span<const uint8_t> anchored_id32,
                                         std::span<const uint8_t> btc_txid32);
  bool ReadAnchorConflict(uint64_t& height,
                          std::array<uint8_t, 32>& our_id,
                          std::array<uint8_t, 32>& anchored_id,
                          std::array<uint8_t, 32>& btc_txid) const;
  [[nodiscard]] bool EraseAnchorConflict();

  // Durably marks the local coin-state store as torn once runtime or startup self-checks detect
  // corruption, so a plain restart refuses to resume until the derived stores are rebuilt.
  [[nodiscard]] bool WriteCoinStateTorn(const std::string& reason);
  bool HasCoinStateTorn() const;
  bool ReadCoinStateTorn(std::string& reason_out) const;

  // Durably persists verified Bitcoin SPV headers so restarts resume from the prior best-work tip.
  struct BtcSpvHeaderRecord {
    int64_t height{0};
    std::array<uint8_t, 32> hash{};
    std::array<uint8_t, 80> header{};
  };
  [[nodiscard]] bool WriteBtcSpvHeaders(const std::vector<BtcSpvHeaderRecord>& headers);
  void ReadBtcSpvHeaders(std::vector<BtcSpvHeaderRecord>& out, bool* complete = nullptr) const;

  // Encodes the journal key for a height and block hash.
  static std::string JournalKey(uint64_t height, std::span<const uint8_t> hash32);

  // Result of the on-disk format version check; only Ok and Stamped may proceed.
  enum class FormatStatus {
    Ok,
    Stamped,
    UnversionedData,
    MalformedMarker,
    UnsupportedVersion,
    StorageError,
    StampFailed,
  };
  // Stamps a fresh database or validates the stored format version; call right after construction.
  [[nodiscard]] FormatStatus CheckFormatVersion();

  // Current on-disk format version; bump on any incompatible layout change.
  static constexpr uint32_t kFormatVersion = 1;
  static const std::string& FormatVersionKey();

  void TestSetFailWrites(bool f) { m_test_fail_writes = f; }
  void TestSetAnchorWriteHook(std::function<void()> h) { m_test_anchor_write_hook = std::move(h); }
  void TestSetIteratorReadFail(bool f) { m_test_iter_read_fail = f; }
  void TestSetFailJournalReads(bool f) { m_test_fail_journal_reads = f; }
  void TestSetFailIndexReads(bool f) { m_test_fail_index_reads = f; }
  void TestSetFailTxLocationWrites(bool f) { m_test_fail_txloc = f; }
  void TestPlantMalformedIndexKey();

private:
  bool m_test_fail_writes{false};
  std::function<void()> m_test_anchor_write_hook;
  bool m_test_iter_read_fail{false};
  bool m_test_fail_journal_reads{false};
  bool m_test_fail_index_reads{false};
  bool m_test_fail_txloc{false};
  struct Impl;
  std::unique_ptr<Impl> m_impl;
};

}

#endif
