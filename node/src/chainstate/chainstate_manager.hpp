// Copyright (c) 2009-2022 The Bitcoin Core developers
// Copyright (c) 2025 The Specie developers
// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license
// ChainstateManager: the chain coordinator over the block index and active chain.
//
// It owns candidate-tip selection, reorgs, connect and disconnect of tips, invalidation, and the
// initial-block-download latch. State changes are committed through an injected state-commit sink and
// announced through chain-signal and kernel-notification sinks. Chain operations require ::cs_main.
// Also defines the cumulative-transaction-count predicates and the work-ordered candidate-tip set.
// The index-coupled consensus helpers come from consensus_graft; nStatus is edited through small
// free helpers in the .cpp rather than the index members that assert ::cs_main.

#ifndef SPECIE_CHAINSTATE_CHAINSTATE_MANAGER_HPP
#define SPECIE_CHAINSTATE_CHAINSTATE_MANAGER_HPP

#include <chain.h>
#include "block_manager.hpp"
#include "state_commit_sink.hpp"
#include "chain_signal_sink.hpp"
#include <kernel/notifications_interface.h>
#include <uint256.h>

#include <atomic>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <map>
#include <mutex>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace specie {
namespace chainstate { class ChainParams; }
namespace crypto { enum class POWVerifyMode; }
namespace validation { class ValidationState; }
}

namespace specie::chainstate {

// True iff the cumulative tx count is unset or equals own nTx plus the parent's count.
inline bool ArrivingCountIsUnsetOrCorrect(const ::CBlockIndex* pindex) {
  if (pindex == nullptr) return false;
  const uint64_t parent = pindex->pprev ? pindex->pprev->m_chain_tx_count : 0;
  return pindex->m_chain_tx_count == 0
      || pindex->m_chain_tx_count == static_cast<uint64_t>(pindex->nTx) + parent;
}

// True iff the cumulative tx count is derivable and correct, or zero when not derivable.
inline bool CumulativeCountIsConsistent(const ::CBlockIndex* pindex) {
  if (pindex == nullptr) return false;
  if (pindex->pprev == nullptr) return pindex->m_chain_tx_count == pindex->nTx;
  if (pindex->pprev->m_chain_tx_count > 0 && pindex->nTx > 0) {
    return pindex->m_chain_tx_count == static_cast<uint64_t>(pindex->nTx) + pindex->pprev->m_chain_tx_count;
  }
  return pindex->m_chain_tx_count == 0;
}

// Work-ordered set of candidate chain tips; the heaviest is the last element. No internal locking.
class ActiveTipCandidates {
public:
  // Inserts a candidate, first stamping a first-seen sequence id if it has none.
  void Add(::CBlockIndex* pindex) {
    assert(pindex);
    if (pindex->nSequenceId == SEQ_ID_INIT_FROM_DISK) pindex->nSequenceId = m_next_sequence_id++;
    m_candidates.insert(pindex);
  }
  void Remove(::CBlockIndex* pindex) { m_candidates.erase(pindex); }
  void Clear() { m_candidates.clear(); }
  size_t Size() const { return m_candidates.size(); }
  bool Empty() const { return m_candidates.empty(); }
  using Set = std::set<::CBlockIndex*, CBlockIndexWorkComparator>;
  const Set& All() const { return m_candidates; }

  // Erases every candidate with strictly less work than the given tip.
  void RemoveWorseThan(const ::CBlockIndex* tip) {
    if (!tip) return;
    auto it = m_candidates.begin();
    while (it != m_candidates.end() && m_candidates.value_comp()(*it, const_cast<::CBlockIndex*>(tip)))
      it = m_candidates.erase(it);
  }

private:
  Set m_candidates;
  int32_t m_next_sequence_id{2};
};

// Coordinates header acceptance, candidate selection, reorgs and tip notifications.
class ChainstateManager {
public:
  explicit ChainstateManager(const specie::chainstate::ChainParams& params);

  ::CBlockIndex* AcceptBlockHeader(const ::CBlockHeader& header, specie::validation::ValidationState& state) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool ProcessNewBlockHeader(const ::CBlockHeader& header, specie::validation::ValidationState& state) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Activates the most-work chain and emits notifications if the tip moved.
  bool ActivateBestChain(::CBlockIndex* pindexMostWork = nullptr,
                         const ::CBlockIndex* old_tip_override = nullptr) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  const ::CBlockIndex* GetTip() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  const ::CBlockIndex* GetBestHeader() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void RecalculateBestHeader() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Returns the heaviest known-invalid block, or null.
  const ::CBlockIndex* GetBestInvalid() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { return m_best_invalid; }
  // True iff a known-invalid chain has far more work than the active tip.
  bool HasLargeWorkInvalidFork() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  const ::CChain& ActiveChain() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { return block_manager_.ActiveChain(); }
  const ::CBlockIndex* ActiveTip() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { return GetTip(); }

  const specie::chainstate::ChainParams& GetParams() const { return params_; }

  const ::CBlockIndex* LookupBlockIndex(const uint256& hash) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // spec: rule:aggproof
  // Installs the predicate that withholds blocks not yet covered by an aggregate proof.
  void SetCoverageGate(std::function<bool(const ::CBlockIndex&)> fn) { coverage_gate_ = std::move(fn); }
  // Installs the check that a block at the checkpoint height commits the shipped root.
  void SetAnchorCheckpointGate(std::function<bool(const ::CBlockIndex&)> fn) { anchor_checkpoint_gate_ = std::move(fn); }

  // Re-runs candidate admission for all known blocks after coverage advances.
  void ReconsiderCoverage() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  uint64_t ReconsiderCoverageCalls() const { return m_reconsider_coverage_calls.load(std::memory_order_relaxed); }
  CBlockLocator GetLocator(const ::CBlockIndex* pindex = nullptr) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  bool IsOnActiveChain(const ::CBlockIndex* pindex) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  const ::CBlockIndex* GetBlockAtHeight(int height) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  int64_t FinalityFloor() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { return m_finality_floor; }
  // Raises the Bitcoin-final height below which reorgs are refused; never lowers it.
  void SetFinalityFloor(int64_t height) EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    // spec: rule:btcfinality
    // The floor only rises, so a stale or duplicate anchor push cannot lower finality.
    if (height > m_finality_floor) m_finality_floor = height;
  }

  // Lock-free read of the cached initial-block-download latch.
  bool IsInitialBlockDownload() const;
  // Recomputes the IBD latch from the tip; it latches false once the tip is recent.
  void UpdateIsInitialBlockDownload() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  void TryAddBlockIndexCandidate(::CBlockIndex* pindex) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void AddTipCandidate(::CBlockIndex* pindex) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Records that a block body arrived and admits it and body-ready descendants as candidates.
  void ReceivedBlockTransactions(::CBlockIndex* pindexNew, unsigned int nTx) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Sets the durable state-commit sink; required before any connect or disconnect.
  void SetCommitSink(IStateCommitSink* sink) { m_commit_sink = sink; }

  // Coin membership: 1 live, 0 absent, negative on error.
  int CoinIsLive(const uint8_t* commitment48) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Sets the sink that receives chain-to-network signals; null disables them.
  void SetSignalSink(IChainSignalSink* sink) { m_signal_sink.store(sink, std::memory_order_release); }

  // Sets the kernel notifications sink used to halt the app on fatal errors.
  void SetNotifications(kernel::Notifications* notifications) { m_notifications = notifications; }

  // True once a fatal chainstate or state-commit error has been latched.
  bool HadFatalError() const { return m_fatal_error.load(std::memory_order_acquire); }
  // True once ActivateBestChain stopped because the network expiration height was reached.
  bool NetworkExpired() const { return m_network_expired.load(std::memory_order_acquire); }
  // Latches the fatal-error state so further chain transitions are refused.
  void LatchFatalError() { m_fatal_error.store(true, std::memory_order_release); }

  // Forces the block-index invariant sweep on or off regardless of chain default.
  void SetCheckBlockIndex(bool enabled) { m_check_block_index_override = enabled; }

  // Gives startup recovery access to the block manager; use only on a fresh chainstate.
  BlockManager& BlockManagerForRecovery() EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { return block_manager_; }

  bool Initialize(const ::CBlockHeader& genesis_header) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Rebuilds tip candidates and best header after a restart recovery.
  void SeedCandidatesAfterRecovery() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  size_t GetBlockCount() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  int GetChainHeight() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  struct ChainTip {
    int height;
    uint256 hash;
    int branchlen;
    enum class Status { ACTIVE, INVALID, HEADERS_ONLY, VALID_FORK, VALID_HEADERS, UNKNOWN } status;
  };
  // Lists known chain tips with getchaintips-style status.
  std::vector<ChainTip> GetChainTips() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Marks a block and its descendants invalid and disconnects it if on the active chain.
  bool InvalidateBlock(const uint256& hash) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool TestPersistFailedNoDisconnect(const uint256& hash) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool TestDisconnectToHeightNoReactivate(int height) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // Condemns an indexed header or caches an unindexed structural reject; false on write failure.
  [[nodiscard]] bool MarkHeaderFailedOnStructuralReject(const uint256& block_hash) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  // True iff block_hash is in the bounded pre-index structural-reject cache.
  bool IsPreIndexRejected(const uint256& block_hash) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  static constexpr size_t kMaxPreIndexRejects = 4096;

  // Clears failure flags on a block, its descendants and ancestors; false if unknown.
  bool ReconsiderBlock(const uint256& hash) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  bool CheckHeadersPoW(const std::vector<::CBlockHeader>& headers) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  void CheckBlockIndex() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  void TestSetSkipPoWChecks(bool enabled) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  bool TestGetSkipPoWChecks() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void TestSetSkipContextualChecks(bool enabled) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  bool TestGetSkipContextualChecks() const { return test_skip_contextual_checks_.load(std::memory_order_acquire); }
  void TestJumpOutOfIbd() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void TestResetIbd() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  size_t DebugCandidateCount() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  std::vector<uint256> DebugCandidateHashes() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  std::size_t DebugStrandSize() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) { return m_counted_bodyless_strand.size(); }
  std::size_t DebugPreIndexRejectCount() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    return m_preindex_rejects.size();
  }

  // Heaviest valid branch refused solely by the finality floor, exposed to RPC/warnings.
  struct FloorRefusedBranch {
    uint256 tip_hash{};
    int tip_height{0};
    int fork_height{0};
    arith_uint256 work{};
  };
  std::optional<FloorRefusedBranch> GetFloorRefusedBranch() const EXCLUSIVE_LOCKS_REQUIRED(::cs_main) {
    return m_floor_refused_branch;
  }

  // Runs the version and proof-of-work header checks that need no block index.
  bool CheckHeaderContextFree(const ::CBlockHeader& header, specie::validation::ValidationState& state) const {
    return CheckBlockHeaderWrapper(header, state);
  }

protected:
  virtual bool CheckProofOfWork(const ::CBlockHeader& header, specie::crypto::POWVerifyMode mode) const;
  virtual bool CheckBlockHeaderWrapper(const ::CBlockHeader& header, specie::validation::ValidationState& state) const;
  virtual bool ContextualCheckBlockHeaderWrapper(const ::CBlockHeader& header, const ::CBlockIndex* pindexPrev,
                                                 int64_t adjusted_time, specie::validation::ValidationState& state) const;

private:
  enum class ActivateResult { OK, INVALID_RETRY, FLOOR_REFUSED, RECONSTRUCT_RETRY, COVERAGE_STALLED_RETRY, SYSTEM_ERROR };
  // spec: rule:aggproof
  enum class ConnectStatus { CONNECTED, INVALID, FATAL, ABORT_UNCOVERED, ABORT_BODY_MISMATCH };

  enum class NotifyType { BlockConnected, BlockDisconnected, UpdatedBlockTip };
  struct PendingNotification {
    NotifyType type;
    const ::CBlockIndex* index{nullptr};
    const ::CBlockIndex* fork{nullptr};
    bool is_initial_download{false};
  };

  ActivateResult TrySwitchToNewTip(::CBlockIndex* pindexNewTip, std::vector<PendingNotification>& events,
                                   bool is_initial_download) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  std::optional<ActivateResult> ValidateReorg(const ::CBlockIndex* oldTip, const ::CBlockIndex* newTip,
                                               const ::CBlockIndex* fork) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  std::optional<ActivateResult> DisconnectToFork(const ::CBlockIndex* fork,
                                                 std::vector<PendingNotification>& events, bool is_initial_download) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  std::optional<ActivateResult> ConnectFromFork(const ::CBlockIndex* fork, ::CBlockIndex* newTip, bool was_reorg,
                                                std::vector<PendingNotification>& events, bool is_initial_download) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  std::function<bool(const ::CBlockIndex&)> coverage_gate_;
  std::function<bool(const ::CBlockIndex&)> anchor_checkpoint_gate_;
  void RememberPreIndexReject(const uint256& block_hash) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void ForgetPreIndexReject(const uint256& block_hash) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  std::set<const ::CBlockIndex*> m_reconstruct_failed;
  std::set<const ::CBlockIndex*> m_coverage_stalled;
  std::set<::CBlockIndex*> m_coverage_pending GUARDED_BY(::cs_main);
  std::set<const ::CBlockIndex*> m_coverage_latched GUARDED_BY(::cs_main);
  std::set<const ::CBlockIndex*> m_admission_matched GUARDED_BY(::cs_main);
  std::set<uint256> m_preindex_rejects GUARDED_BY(::cs_main);
  std::deque<uint256> m_preindex_reject_order GUARDED_BY(::cs_main);

  // spec: rule:aggproof
  bool PassesCoverageGate(const ::CBlockIndex& pindex) const EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

  ConnectStatus ConnectTip(::CBlockIndex* pindexNew, std::vector<PendingNotification>& events, bool is_initial_download) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  bool DisconnectTip(std::vector<PendingNotification>& events, bool is_initial_download) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  [[nodiscard]] bool InvalidBlockFound(::CBlockIndex* pindex) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void InvalidChainFound(::CBlockIndex* pindexNew) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  ::CBlockIndex* FindMostWorkCandidate() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  specie::chainstate::AdmissionVerdict AdmissionVerdictFor(const ::CBlockIndex* pindex) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void PruneCandidates() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  bool IsNetworkExpired() EXCLUSIVE_LOCKS_REQUIRED(::cs_main);
  void DispatchNotifications(const std::vector<PendingNotification>& events);
  bool ShouldCheckBlockIndex() const;

  BlockManager block_manager_ GUARDED_BY(::cs_main);
  ActiveTipCandidates active_tip_candidates_ GUARDED_BY(::cs_main);
  std::multimap<::CBlockIndex*, ::CBlockIndex*> m_blocks_unlinked GUARDED_BY(::cs_main);
  std::multimap<::CBlockIndex*, ::CBlockIndex*> m_counted_bodyless_strand GUARDED_BY(::cs_main);
  const specie::chainstate::ChainParams& params_;

  ::CBlockIndex* m_best_header GUARDED_BY(::cs_main){nullptr};
  ::CBlockIndex* m_best_invalid GUARDED_BY(::cs_main){nullptr};
  int64_t m_finality_floor GUARDED_BY(::cs_main){0};
  std::optional<FloorRefusedBranch> m_floor_refused_branch GUARDED_BY(::cs_main);
  std::atomic<uint64_t> m_reconsider_coverage_calls{0};
  IStateCommitSink* m_commit_sink{nullptr};
  std::optional<bool> m_check_block_index_override;
  std::atomic<IChainSignalSink*> m_signal_sink{nullptr};
  kernel::Notifications* m_notifications{nullptr};
  std::atomic<bool> m_fatal_error{false};
  std::atomic<bool> m_network_expired{false};

  void EmitFatalError(const std::string& debug_message, const std::string& user_action);

  mutable std::atomic<bool> m_cached_finished_ibd{false};
  int32_t last_expiration_warning_height_{-1};
  mutable std::atomic<bool> test_skip_pow_checks_{false};
  mutable std::atomic<bool> test_skip_contextual_checks_{false};
};

}

#endif
