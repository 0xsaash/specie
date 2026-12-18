// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Orchestration core of the specie-anchord sidecar.
// The syncer drives the SPV header tracker and the verification layer over a BitcoinSource, and
// surfaces anchors that are Merkle-included in a PoW-validated header and buried at least a minimum
// depth on the most-work chain. Pending anchors are re-checked each poll against the possibly
// reorged chain: reorged-out anchors are dropped, and each matured anchor is emitted exactly once.
// Ingestion is keyed on the anchor, not on first sight of its header, so a block whose anchor scan
// came back empty is retried rather than answered as a duplicate forever.
// Pure over BitcoinSource, so it is unit-testable against a mock.

#ifndef SPECIE_ANCHOR_ANCHOR_SYNC_H
#define SPECIE_ANCHOR_ANCHOR_SYNC_H

#include "anchor/anchor.h"
#include "anchor/anchor_verify.h"
#include "anchor/bitcoin_spv.h"
#include "anchor/spv_chain.h"

#include <uint256.h>

#include <cstdint>
#include <deque>
#include <map>
#include <functional>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace specie::anchor {

// A Bitcoin block as the syncer needs it: header plus found anchors with Merkle proofs.
struct SourceBlock {
  spv::BtcHeader header;
  uint256 block_hash{};
  int64_t height{0};
  struct FoundAnchor {
    Anchor anchor;
    uint256 txid{};
    std::vector<uint256> merkle_branch;
    uint32_t merkle_position{0};
    std::vector<uint8_t> raw_tx;
  };
  std::vector<FoundAnchor> anchors;
};

// A fully verified anchor with the data the node re-verifies on submission.
struct SurfacedAnchor {
  VerifiedAnchor verified;
  spv::BtcHeader btc_header;
  std::vector<uint8_t> raw_tx;
  std::vector<uint256> merkle_branch;
  uint32_t merkle_position{0};
};

// Bitcoin feed interface: tip height and the active-chain block at a height.
struct BitcoinSource {
  virtual ~BitcoinSource() = default;
  virtual int64_t GetTipHeight() = 0;
  virtual std::optional<SourceBlock> GetBlock(int64_t height) = 0;
};

// Stateful syncer: call Poll on a timer to track Bitcoin and emit matured anchors.
class AnchorSyncer {
public:
  // Creates a syncer; max_new_per_poll caps new blocks fetched per Poll (0 is unlimited).
  AnchorSyncer(spv::SpvHeaderChain& chain, int min_depth, int max_new_per_poll = 0)
      : m_chain(chain), m_min_depth(min_depth), m_max_new_per_poll(max_new_per_poll),
        m_high_water(chain.CheckpointHeight()) {}

  // Syncs to the source tip and returns anchors that just reached the minimum depth.
  std::vector<SurfacedAnchor> Poll(BitcoinSource& src);

  // Asks the next Poll to re-scan and re-emit an anchor that was already emitted.
  void RequestReingest(const uint256& block_hash, const uint256& txid);

  size_t PendingCount() const { return m_pending.size(); }
  size_t PendingBytes() const { return m_pending_bytes; }
  // Anchors the last Poll refused because their Merkle proof did not fold to the header root.
  size_t LastPollRejectedInclusion() const { return m_last_poll_rejected_inclusion; }
  // Included anchors the last Poll deferred because the pending budget was full.
  size_t LastPollDroppedForBudget() const { return m_last_poll_dropped_for_budget; }
  // Recovery targets not yet re-ingested whose block is still on the tracked chain.
  size_t ReingestTargetsOutstanding() const { return m_reingest_targets.size(); }
  int64_t HighWater() const { return m_high_water; }
  // Height of the latest header rejected for bad PoW or bits, or -1.
  int64_t LastBadHeaderHeight() const { return m_last_bad_header_height; }
  // Number of block fetches that threw during the last Poll.
  size_t LastPollFetchFailures() const { return m_last_poll_fetch_failures; }
  // Message of the first fetch failure in the last Poll, or empty.
  const std::string& LastPollFetchReason() const { return m_last_poll_fetch_reason; }
  int64_t LastPollFetchHeight() const { return m_last_poll_fetch_height; }

private:
  struct Pending {
    Anchor anchor;
    uint256 txid;
    uint256 block_hash;
    std::vector<uint256> branch;
    uint32_t position{0};
    std::vector<uint8_t> raw_tx;
    spv::BtcHeader header;
  };

  using AnchorKey = std::pair<uint256, uint256>;
  static constexpr size_t kMaxPending = 8192;
  static constexpr size_t kMaxPendingBytes = 32u * 1024 * 1024;
  void NoteIngested(const AnchorKey& k, int64_t btc_height);
  void UnnoteIngested(const AnchorKey& k);
  static size_t EntryBytes(size_t raw_tx_len, size_t branch_len) {
    return sizeof(Pending) + raw_tx_len + branch_len * sizeof(uint256);
  }

  spv::SpvHeaderChain& m_chain;
  int m_min_depth;
  int m_max_new_per_poll;
  int64_t m_high_water;
  int64_t m_last_bad_header_height{-1};
  size_t m_last_poll_fetch_failures{0};
  std::string m_last_poll_fetch_reason;
  int64_t m_last_poll_fetch_height{-1};
  std::vector<Pending> m_pending;
  std::set<AnchorKey> m_pending_keys;
  size_t m_pending_bytes{0};
  size_t m_last_poll_rejected_inclusion{0};
  size_t m_last_poll_dropped_for_budget{0};
  std::map<AnchorKey, int64_t> m_ingested;
  static constexpr int64_t kNoReingest = INT64_MAX;
  int64_t m_reingest_floor{kNoReingest};
  int64_t m_rescan_window{24};
  std::set<AnchorKey> m_reingest_targets;
};

// True if the anchor needs no retry: floor rose, already final, not an anchor, or conflict latched.
bool IsAnchorSubmitTerminal(const std::string& status, bool advanced);

// Result of one submitanchor attempt; threw marks an RPC exception, always retryable.
struct SubmitOutcome {
  std::string status;
  bool advanced{false};
  bool threw{false};
};

// Submits a batch; returns anchors to retry (lowest heights kept), dropped ones via dropped_out.
std::vector<SurfacedAnchor> SubmitBatch(const std::vector<SurfacedAnchor>& batch,
                                        size_t max_retry,
                                        const std::function<SubmitOutcome(const SurfacedAnchor&)>& submit,
                                        std::vector<SurfacedAnchor>* dropped_out = nullptr);

}

#endif
