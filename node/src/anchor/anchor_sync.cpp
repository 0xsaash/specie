// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of the anchor syncer and the submit retry queue.
// Poll fetches Bitcoin blocks, adds their headers to the SPV chain, verifies Merkle inclusion of each
// anchor at ingest, holds anchors pending until buried deep enough, and emits each exactly once.
// A bounded window below the high-water mark is re-scanned every poll so reorgs are followed, and
// recovery targets pull the scan lower when an anchor must be re-ingested.

#include "anchor/anchor_sync.h"

#include <algorithm>
#include <exception>
#include <numeric>
#include <optional>
#include <utility>

namespace specie::anchor {

namespace {
constexpr int64_t kReorgRescanWindow = 24;
constexpr int64_t kMaxReingestWindow = 144;
}

void AnchorSyncer::NoteIngested(const AnchorKey& k, int64_t btc_height) {
  m_ingested[k] = btc_height;
}

void AnchorSyncer::UnnoteIngested(const AnchorKey& k) {
  m_ingested.erase(k);
}

// Advances the tracked chain and returns anchors that just became fully verified.
std::vector<SurfacedAnchor> AnchorSyncer::Poll(BitcoinSource& src) {
  const int64_t tip = src.GetTipHeight();
  const int64_t window_start = std::max(m_chain.CheckpointHeight() + 1, m_high_water - m_rescan_window + 1);
  const int64_t min_reingest_start = std::max(m_chain.CheckpointHeight() + 1, m_high_water - kMaxReingestWindow + 1);
  const int64_t bounded_reingest =
      m_reingest_floor == kNoReingest ? kNoReingest : std::max(min_reingest_start, m_reingest_floor);
  const int64_t start = bounded_reingest == kNoReingest ? window_start : std::min(window_start, bounded_reingest);
  for (auto it = m_ingested.begin(); it != m_ingested.end();)
    it = (it->second < start) ? m_ingested.erase(it) : std::next(it);
  const int64_t poll_start_high = m_high_water;
  const int64_t poll_start_tip = m_chain.TipHeight();
  int new_fetched = 0;
  bool saw_no_parent_at_start = false;
  bool linked_any = false;
  m_last_poll_fetch_failures = 0;
  m_last_poll_fetch_reason.clear();
  m_last_poll_fetch_height = -1;
  m_last_poll_rejected_inclusion = 0;
  m_last_poll_dropped_for_budget = 0;
  for (int64_t h = start; h <= tip; ++h) {
    std::optional<SourceBlock> blk;
    try {
      blk = src.GetBlock(h);
    } catch (const std::exception& e) {
      if (m_last_poll_fetch_failures == 0) {
        m_last_poll_fetch_reason = e.what();
        m_last_poll_fetch_height = h;
      }
      ++m_last_poll_fetch_failures;
    }
    if (!blk) {
      if (h > m_high_water)
        break;
      continue;
    }
    const auto acc = m_chain.AddHeader(blk->header);
    if (acc == spv::SpvHeaderChain::Accept::NoParent) {
      if (h == start)
        saw_no_parent_at_start = true;
      if (h > m_high_water)
        break;
      continue;
    }
    if (acc == spv::SpvHeaderChain::Accept::Accepted || acc == spv::SpvHeaderChain::Accept::Duplicate) {
      if (acc == spv::SpvHeaderChain::Accept::Accepted) {
        linked_any = true;
        if (m_chain.TipHeight() > m_high_water)
          m_high_water = m_chain.TipHeight();
      }
      for (const auto& fa : blk->anchors) {
        const AnchorKey key{blk->block_hash, fa.txid};
        if (m_ingested.count(key) || m_pending_keys.count(key))
          continue;
        if (!spv::VerifyTxInclusion(fa.txid, fa.merkle_branch, fa.merkle_position, blk->header.merkleRoot)) {
          ++m_last_poll_rejected_inclusion;
          continue;
        }
        const size_t sz = EntryBytes(fa.raw_tx.size(), fa.merkle_branch.size());
        if (m_pending.size() >= kMaxPending || m_pending_bytes + sz > kMaxPendingBytes) {
          ++m_last_poll_dropped_for_budget;
          // On budget overflow keep scanning headers so buried anchors can drain; the (block, txid) target
          // is remembered so the deferred anchor is re-ingested later.
          m_reingest_targets.insert(key);
          continue;
        }
        NoteIngested(key, h);
        m_reingest_targets.erase(key);
        m_pending_keys.insert(key);
        m_pending_bytes += sz;
        m_pending.push_back(
            Pending{fa.anchor, fa.txid, blk->block_hash, fa.merkle_branch, fa.merkle_position, fa.raw_tx, blk->header});
      }
    }
    if (acc == spv::SpvHeaderChain::Accept::BadPoW || acc == spv::SpvHeaderChain::Accept::BadBits ||
        acc == spv::SpvHeaderChain::Accept::BadTime || acc == spv::SpvHeaderChain::Accept::BadVersion) {
      m_last_bad_header_height = h;
    }
    if (h > poll_start_high && ++new_fetched >= m_max_new_per_poll && m_max_new_per_poll > 0)
      break;
  }

  // If the chain extended, snap the reorg window back to default; if the start of the window was
  // unlinked (a deep reorg past the current window), widen exponentially until we hit the fork.
  if (linked_any || m_chain.TipHeight() > poll_start_tip) {
    m_rescan_window = kReorgRescanWindow;
  } else if (saw_no_parent_at_start) {
    const int64_t max_span = std::max(kReorgRescanWindow, m_high_water - m_chain.CheckpointHeight());
    m_rescan_window = std::min(max_span, m_rescan_window * 2);
  }

  std::vector<SurfacedAnchor> emitted;
  std::vector<Pending> still;
  for (auto& p : m_pending) {
    const auto depth = m_chain.Depth(p.block_hash);
    if (!depth) {
      UnnoteIngested(AnchorKey{p.block_hash, p.txid});
      continue;
    }
    if (*depth < m_min_depth) {
      still.push_back(std::move(p));
      continue;
    }
    if (auto v = VerifyAnchorAgainstChain(m_chain, p.anchor, p.txid, p.block_hash, p.branch, p.position, m_min_depth)) {
      emitted.push_back(SurfacedAnchor{*v, p.header, p.raw_tx, p.branch, p.position});
    } else {
      UnnoteIngested(AnchorKey{p.block_hash, p.txid});
    }
  }
  m_pending = std::move(still);
  m_pending_keys.clear();
  m_pending_bytes = 0;
  for (const auto& p : m_pending) {
    m_pending_keys.insert(AnchorKey{p.block_hash, p.txid});
    m_pending_bytes += EntryBytes(p.raw_tx.size(), p.branch.size());
  }
  const int64_t retire_below = std::max(m_chain.CheckpointHeight() + 1, m_high_water - kMaxReingestWindow + 1);
  int64_t next_floor = kNoReingest;
  for (auto it = m_reingest_targets.begin(); it != m_reingest_targets.end();) {
    const auto d = m_chain.Depth(it->first);
    if (!d) {
      it = m_reingest_targets.erase(it);
      continue;
    }
    const int64_t hh = m_chain.TipHeight() - *d + 1;
    if (hh < retire_below) {
      it = m_reingest_targets.erase(it);
      continue;
    }
    if (hh >= 1 && hh < next_floor)
      next_floor = hh;
    ++it;
  }
  m_reingest_floor = next_floor;
  return emitted;
}

// True if the anchor needs no retry: floor rose, already final, not an anchor, conflict latched,
// or mathematically invalid proof/PoW that cannot succeed on retry.
bool IsAnchorSubmitTerminal(const std::string& status, bool advanced) {
  // spec: rule:btcfinality
  return advanced || status == "already-final" || status == "no-anchor" || status == "conflict" ||
         status == "bad-pow" || status == "not-included";
}

// Submits a batch and returns the non-terminal anchors to retry, keeping the lowest heights so
// far-future spam heights cannot displace honest near-tip anchors.
std::vector<SurfacedAnchor> SubmitBatch(const std::vector<SurfacedAnchor>& batch,
                                        size_t max_retry,
                                        const std::function<SubmitOutcome(const SurfacedAnchor&)>& submit,
                                        std::vector<SurfacedAnchor>* dropped_out) {
  if (dropped_out)
    dropped_out->clear();
  std::vector<SurfacedAnchor> keep;
  for (const auto& s : batch) {
    const SubmitOutcome o = submit(s);
    if (o.threw || !IsAnchorSubmitTerminal(o.status, o.advanced))
      keep.push_back(s);
  }
  if (keep.size() <= max_retry)
    return keep;

  std::vector<size_t> order(keep.size());
  std::iota(order.begin(), order.end(), size_t{0});
  std::partial_sort(order.begin(), order.begin() + max_retry, order.end(), [&](size_t a, size_t b) {
    return keep[a].verified.anchor.height < keep[b].verified.anchor.height;
  });
  std::vector<char> survive(keep.size(), 0);
  for (size_t i = 0; i < max_retry; ++i)
    survive[order[i]] = 1;
  std::vector<SurfacedAnchor> out;
  out.reserve(max_retry);
  for (size_t i = 0; i < keep.size(); ++i) {
    if (survive[i])
      out.push_back(std::move(keep[i]));
    else if (dropped_out)
      dropped_out->push_back(std::move(keep[i]));
  }
  return out;
}

// Asks the next Poll to re-scan and re-emit an already emitted anchor, bounded to the recent window.
void AnchorSyncer::RequestReingest(const uint256& block_hash, const uint256& txid) {
  UnnoteIngested(AnchorKey{block_hash, txid});
  if (const auto d = m_chain.Depth(block_hash)) {
    const int64_t height = m_chain.TipHeight() - *d + 1;
    const int64_t retire_below = std::max(m_chain.CheckpointHeight() + 1, m_high_water - kMaxReingestWindow + 1);
    if (height >= retire_below) {
      m_reingest_targets.insert(AnchorKey{block_hash, txid});
      if (height < m_reingest_floor)
        m_reingest_floor = height;
    }
  }
}

}
