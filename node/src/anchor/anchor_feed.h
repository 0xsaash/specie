// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// anchor_feed: where the sidecar starts feeding Bitcoin headers into the node's SPV chain,
// decided by hash and not by height alone.
// The node's SPV tip is a (height, hash). After a Bitcoin reorg the node's tip can sit on the old
// branch at the same height; resuming at tip+1 would send headers whose parent the node lacks,
// so every poll would be rejected and the feed would stall.
// The tip hash is compared with the sidecar's active hash at that height. If they match, feed
// forward. If not, feed a window starting `overlap` blocks below the tip so it reaches the fork
// point. The overlap is floored at checkpoint+1 and escalated across diverged polls.
#ifndef SPECIE_ANCHOR_ANCHOR_FEED_H
#define SPECIE_ANCHOR_ANCHOR_FEED_H

#include <uint256.h>

#include <algorithm>
#include <cstdint>
#include <functional>
#include <optional>
#include <vector>

namespace specie::anchor {

// Returns the height to start the next header feed from, never at or below the checkpoint.
inline int64_t AnchorFeedStart(int64_t node_tip_height,
                               const uint256& node_tip_hash,
                               int64_t cp_height,
                               int64_t overlap,
                               const std::function<std::optional<uint256>(int64_t)>& active_hash_at) {
  if (node_tip_height <= cp_height)
    return cp_height + 1;
  const std::optional<uint256> ours = active_hash_at(node_tip_height);
  if (ours && *ours == node_tip_hash)
    return node_tip_height + 1;
  if (overlap < 0)
    overlap = 0;
  return std::max<int64_t>(cp_height + 1, node_tip_height + 1 - overlap);
}

// Result of submitting one chunk: headers accepted and the node's resulting active SPV tip.
struct FeedChunkResult {
  int64_t accepted{0};
  int64_t tip_height{0};
  uint256 tip_hash{};
};

// Feeds the node the sidecar's missing headers, advancing by accepted count and tuning overlap.
inline void FeedNodeHeaders(
    int64_t chain_tip_height,
    int64_t cp_height,
    int64_t& node_btc_tip,
    uint256& node_btc_tip_hash,
    int64_t& reorg_overlap,
    int64_t base_overlap,
    int64_t feed_chunk,
    const std::function<std::optional<uint256>(int64_t)>& active_hash_at,
    const std::function<std::optional<std::vector<uint8_t>>(int64_t)>& active_header_at,
    const std::function<bool()>& stop,
    const std::function<std::optional<FeedChunkResult>(const std::vector<std::vector<uint8_t>>&)>& feed_chunk_rpc) {
  int64_t next_from = AnchorFeedStart(node_btc_tip, node_btc_tip_hash, cp_height, reorg_overlap, active_hash_at);
  bool progressed = false;
  while (!stop() && next_from <= chain_tip_height) {
    const int64_t chunk_end = std::min<int64_t>(chain_tip_height, next_from + feed_chunk - 1);
    std::vector<std::vector<uint8_t>> chunk;
    for (int64_t h = next_from; h <= chunk_end; ++h) {
      auto hb = active_header_at(h);
      if (!hb)
        break;
      chunk.push_back(std::move(*hb));
    }
    if (chunk.empty())
      break;
    const int64_t n = static_cast<int64_t>(chunk.size());
    const auto r = feed_chunk_rpc(chunk);
    if (!r)
      break;
    node_btc_tip = r->tip_height;
    node_btc_tip_hash = r->tip_hash;
    if (r->accepted <= 0)
      break;
    progressed = true;
    next_from += r->accepted;
    if (r->accepted < n)
      break;
  }
  const auto ours_at_tip = active_hash_at(node_btc_tip);
  const bool converged = ours_at_tip && *ours_at_tip == node_btc_tip_hash;
  if (converged)
    reorg_overlap = base_overlap;
  else if (!progressed)
    reorg_overlap = std::min<int64_t>(reorg_overlap * 2, std::max<int64_t>(base_overlap, node_btc_tip - cp_height));
}

}

#endif
