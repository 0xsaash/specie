// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that the sidecar-to-node Bitcoin header feed syncs by hash, not by height alone.
// A height-only feed stalls permanently after a Bitcoin reorg: the node's tip stays on the old
// branch and the resent suffix has a parent the node lacks.
// (1) AnchorFeedStart in isolation: contiguous, diverged (back up by the overlap) and bounded at the
//     checkpoint.
// (2) End-to-end replay over two real SpvHeaderChains (sidecar and node) with a reorg after height 98:
//     the height-only feed stalls and the hash-synced feed converges.
// (3) A multi-chunk reorg converges within one poll of FeedNodeHeaders, because the feed advances by
//     the accepted count rather than by active-tip progress.
// (4) FeedNodeHeaders overlap tuning over scripted callbacks: a poll that makes no progress doubles
//     the overlap (capped at the distance to the checkpoint), and convergence resets it to the base.
//     Also: an unknown sidecar hash counts as diverged, a negative overlap is treated as zero, and a
//     raised stop flag sends nothing.

#include "anchor/anchor_feed.h"
#include "anchor/spv_chain.h"

#include <boost/test/unit_test.hpp>

#include <arith_uint256.h>
#include <uint256.h>

#include <cstdint>
#include <optional>
#include <vector>

using specie::anchor::AnchorFeedStart;
using specie::spv::BtcHeader;
using specie::spv::SpvHeaderChain;
using specie::spv::SpvChainParams;
using specie::spv::CheckHeaderPoW;

namespace {

const uint32_t kEasyBits = 0x2000ffff;

uint256 PowLimitFor(uint32_t bits) {
  arith_uint256 t;
  t.SetCompact(bits);
  return ArithToUint256(t);
}

// Grinds a header on prev that meets the easy proof-of-work limit; salt makes sibling headers differ.
BtcHeader Mine(const uint256& prev, uint32_t time, uint64_t salt, const uint256& powlimit) {
  BtcHeader h;
  h.version = 0x20000000;
  h.hashPrev = prev;
  h.merkleRoot = ArithToUint256(arith_uint256{salt});
  h.time = time;
  h.bits = kEasyBits;
  h.nonce = 0;
  while (!CheckHeaderPoW(h, powlimit))
    ++h.nonce;
  return h;
}

BtcHeader Checkpoint(const uint256& pl) {
  return Mine(uint256(), 1000000, 1, pl);
}

// Returns a uint256 standing in for a block hash at a given height.
uint256 H(uint64_t n) {
  return ArithToUint256(arith_uint256{n});
}

}

BOOST_AUTO_TEST_SUITE(anchor_feed)

BOOST_AUTO_TEST_CASE(feed_start_contiguous_diverged_and_bounded) {
  auto contiguous = [](int64_t h) -> std::optional<uint256> { return H(static_cast<uint64_t>(h)); };
  const int64_t cp = 0;

  BOOST_CHECK_EQUAL(AnchorFeedStart(100, H(100), cp, 6, contiguous), 101);

  BOOST_CHECK_EQUAL(AnchorFeedStart(cp, H(cp), cp, 6, contiguous), cp + 1);
  BOOST_CHECK_EQUAL(AnchorFeedStart(cp - 5, H(0), cp, 6, contiguous), cp + 1);

  auto reorged = [](int64_t h) -> std::optional<uint256> { return H(static_cast<uint64_t>(h) + 1'000'000); };
  BOOST_CHECK_EQUAL(AnchorFeedStart(100, H(100), cp, 6, reorged), 100 + 1 - 6);
  BOOST_CHECK_EQUAL(AnchorFeedStart(100, H(100), cp, 40, reorged), 100 + 1 - 40);

  BOOST_CHECK_EQUAL(AnchorFeedStart(100, H(100), cp, 10'000, reorged), cp + 1);
  BOOST_CHECK_EQUAL(AnchorFeedStart(100, H(100), 90, 10'000, reorged), 91);

  BOOST_CHECK_EQUAL(AnchorFeedStart(100, H(100), cp, -5, reorged), 101);
  BOOST_CHECK_EQUAL(AnchorFeedStart(100, H(100), cp, 0, reorged), 101);

  auto behind = [](int64_t h) -> std::optional<uint256> {
    if (h > 50)
      return std::nullopt;
    return H(static_cast<uint64_t>(h));
  };
  BOOST_CHECK_MESSAGE(AnchorFeedStart(100, H(100), cp, 6, behind) == 95,
                      "a node tip the sidecar has no hash for is treated as diverged, not as contiguous");
}

BOOST_AUTO_TEST_CASE(overlap_escalates_without_progress_and_resets_on_convergence) {
  // Sidecar active chain: hash H(h) at every height up to 100; header bytes encode the height.
  auto active_hash = [](int64_t h) -> std::optional<uint256> {
    if (h < 0 || h > 100)
      return std::nullopt;
    return H(static_cast<uint64_t>(h));
  };
  auto active_header = [](int64_t h) -> std::optional<std::vector<uint8_t>> {
    if (h < 0 || h > 100)
      return std::nullopt;
    return std::vector<uint8_t>{static_cast<uint8_t>(h)};
  };

  int64_t node_tip = 100;
  uint256 node_hash = H(7'000'100);
  int64_t overlap = 4;
  std::vector<int64_t> first_heights;
  bool accept = false;
  auto rpc = [&](const std::vector<std::vector<uint8_t>>& chunk) -> std::optional<specie::anchor::FeedChunkResult> {
    first_heights.push_back(chunk.front()[0]);
    if (!accept)
      return specie::anchor::FeedChunkResult{0, node_tip, node_hash};
    const int64_t last = chunk.back()[0];
    return specie::anchor::FeedChunkResult{static_cast<int64_t>(chunk.size()), last, H(static_cast<uint64_t>(last))};
  };
  auto never_stop = [] { return false; };

  specie::anchor::FeedNodeHeaders(100,
                                  0,
                                  node_tip,
                                  node_hash,
                                  overlap,
                                  4,
                                  50,
                                  active_hash,
                                  active_header,
                                  never_stop,
                                  rpc);
  BOOST_REQUIRE_EQUAL(first_heights.size(), 1u);
  BOOST_CHECK_EQUAL(first_heights[0], 97);
  BOOST_CHECK_EQUAL(overlap, 8);

  specie::anchor::FeedNodeHeaders(100,
                                  0,
                                  node_tip,
                                  node_hash,
                                  overlap,
                                  4,
                                  50,
                                  active_hash,
                                  active_header,
                                  never_stop,
                                  rpc);
  BOOST_CHECK_EQUAL(first_heights.back(), 93);
  BOOST_CHECK_EQUAL(overlap, 16);

  // The escalation is capped at the node tip's distance from the checkpoint.
  int64_t low_tip = 10;
  uint256 low_hash = H(7'000'010);
  int64_t low_overlap = 8;
  auto rpc_low = [&](const std::vector<std::vector<uint8_t>>&) -> std::optional<specie::anchor::FeedChunkResult> {
    return specie::anchor::FeedChunkResult{0, low_tip, low_hash};
  };
  specie::anchor::FeedNodeHeaders(100,
                                  0,
                                  low_tip,
                                  low_hash,
                                  low_overlap,
                                  4,
                                  50,
                                  active_hash,
                                  active_header,
                                  never_stop,
                                  rpc_low);
  BOOST_CHECK_EQUAL(low_overlap, 10);

  accept = true;
  specie::anchor::FeedNodeHeaders(100,
                                  0,
                                  node_tip,
                                  node_hash,
                                  overlap,
                                  4,
                                  50,
                                  active_hash,
                                  active_header,
                                  never_stop,
                                  rpc);
  BOOST_CHECK_EQUAL(first_heights.back(), 85);
  BOOST_CHECK_EQUAL(node_tip, 100);
  BOOST_CHECK(node_hash == H(100));
  BOOST_CHECK_MESSAGE(overlap == 4, "convergence resets the overlap to the base; got " << overlap);

  const size_t calls = first_heights.size();
  node_hash = H(7'000'100);
  specie::anchor::FeedNodeHeaders(
      100,
      0,
      node_tip,
      node_hash,
      overlap,
      4,
      50,
      active_hash,
      active_header,
      [] { return true; },
      rpc);
  BOOST_CHECK_MESSAGE(first_heights.size() == calls, "a raised stop flag sends no chunk");
}

BOOST_AUTO_TEST_CASE(reorg_after_98_stalls_height_feed_but_hash_feed_converges) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);
  const int64_t cp_h = 0;

  SpvHeaderChain sidecar(cp, cp_h, SpvChainParams{pl, 2016});
  std::vector<BtcHeader> A;
  uint256 prev = cp.Hash();
  for (int i = 1; i <= 100; ++i) {
    BtcHeader h = Mine(prev, 1000000u + i * 600u, 100 + i, pl);
    A.push_back(h);
    prev = h.Hash();
    BOOST_REQUIRE(sidecar.AddHeader(h) == SpvHeaderChain::Accept::Accepted);
  }
  BOOST_REQUIRE_EQUAL(sidecar.TipHeight(), 100);

  SpvHeaderChain node(cp, cp_h, SpvChainParams{pl, 2016});
  for (const auto& h : A)
    BOOST_REQUIRE(node.AddHeader(h) == SpvHeaderChain::Accept::Accepted);
  BOOST_REQUIRE_EQUAL(node.TipHeight(), 100);
  BOOST_REQUIRE(node.Tip() == A.back().Hash());

  std::vector<BtcHeader> B;
  prev = A[97].Hash();
  for (int i = 99; i <= 101; ++i) {
    BtcHeader h = Mine(prev, 2000000u + i * 600u, 900 + i, pl);
    B.push_back(h);
    prev = h.Hash();
    BOOST_REQUIRE(sidecar.AddHeader(h) != SpvHeaderChain::Accept::NoParent);
  }
  BOOST_REQUIRE_EQUAL(sidecar.TipHeight(), 101);
  BOOST_REQUIRE(sidecar.Tip() == B.back().Hash());

  {
    SpvHeaderChain stuck(cp, cp_h, SpvChainParams{pl, 2016});
    for (const auto& h : A)
      stuck.AddHeader(h);
    const auto h101 = sidecar.ActiveHashAt(101);
    BOOST_REQUIRE(h101);
    const auto rej = stuck.AddHeader(*sidecar.GetHeader(*h101));
    BOOST_CHECK_MESSAGE(
        rej == SpvHeaderChain::Accept::NoParent,
        "height-only feed sends B101 whose parent the node lacks — rejected (this is the permanent stall)");
    BOOST_CHECK_MESSAGE(stuck.TipHeight() == 100 && stuck.Tip() == A.back().Hash(),
                        "the node stays on the OLD branch (A100) — no new anchor can ever raise finality");
  }

  const int64_t feed_from =
      AnchorFeedStart(node.TipHeight(), node.Tip(), cp_h, 6, [&](int64_t h) { return sidecar.ActiveHashAt(h); });
  BOOST_CHECK_MESSAGE(feed_from <= 98,
                      "the overlap backs the feed up to at least the fork point (98); got " << feed_from);
  for (int64_t h = feed_from; h <= sidecar.TipHeight(); ++h) {
    const auto hh = sidecar.ActiveHashAt(h);
    BOOST_REQUIRE(hh);
    node.AddHeader(*sidecar.GetHeader(*hh));
  }
  BOOST_CHECK_MESSAGE(node.TipHeight() == 101 && node.Tip() == B.back().Hash(),
                      "hash-synced feed reached the fork at 98 — the node reorged to the heavier B101; got height "
                          << node.TipHeight());
}

BOOST_AUTO_TEST_CASE(feed_advances_by_accepted_so_a_multi_chunk_reorg_converges_within_the_poll) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Checkpoint(pl);
  SpvHeaderChain sidecar(cp, 0, SpvChainParams{pl, 2016});
  SpvHeaderChain node(cp, 0, SpvChainParams{pl, 2016});

  std::vector<BtcHeader> A;
  uint256 prev = cp.Hash();
  for (int i = 1; i <= 30; ++i) {
    BtcHeader h = Mine(prev, 1000000u + i * 600u, 100 + i, pl);
    A.push_back(h);
    prev = h.Hash();
    BOOST_REQUIRE(sidecar.AddHeader(h) == SpvHeaderChain::Accept::Accepted);
    BOOST_REQUIRE(node.AddHeader(h) == SpvHeaderChain::Accept::Accepted);
  }
  BOOST_REQUIRE_EQUAL(node.TipHeight(), 30);

  std::vector<BtcHeader> B;
  prev = A[24].Hash();
  for (int i = 26; i <= 31; ++i) {
    BtcHeader h = Mine(prev, 2000000u + i * 600u, 900 + i, pl);
    B.push_back(h);
    prev = h.Hash();
    BOOST_REQUIRE(sidecar.AddHeader(h) != SpvHeaderChain::Accept::NoParent);
  }
  BOOST_REQUIRE_EQUAL(sidecar.TipHeight(), 31);
  BOOST_REQUIRE(sidecar.Tip() == B.back().Hash());

  int64_t node_tip = node.TipHeight();
  uint256 node_tip_hash = node.Tip();
  int64_t overlap = 6;
  int chunks = 0;
  specie::anchor::FeedNodeHeaders(
      sidecar.TipHeight(),
      0,
      node_tip,
      node_tip_hash,
      overlap,
      6,
      2,
      [&](int64_t h) { return sidecar.ActiveHashAt(h); },
      [&](int64_t h) -> std::optional<std::vector<uint8_t>> {
        auto hh = sidecar.ActiveHashAt(h);
        if (!hh)
          return std::nullopt;
        auto hdr = sidecar.GetHeader(*hh);
        if (!hdr)
          return std::nullopt;
        return BtcHeaderToBytes(*hdr);
      },
      [] { return false; },
      [&](const std::vector<std::vector<uint8_t>>& chunk) -> std::optional<specie::anchor::FeedChunkResult> {
        ++chunks;
        int64_t accepted = 0;
        for (const auto& hb : chunk) {
          auto h = specie::spv::BtcHeaderFromBytes(hb);
          if (!h)
            break;
          const auto a = node.AddHeader(*h);
          if (a == SpvHeaderChain::Accept::Accepted || a == SpvHeaderChain::Accept::Duplicate)
            ++accepted;
          else
            break;
        }
        return specie::anchor::FeedChunkResult{accepted, node.TipHeight(), node.Tip()};
      });

  BOOST_CHECK_MESSAGE(chunks > 1,
                      "the reorg genuinely spanned multiple chunks (the case under test); chunks=" << chunks);
  BOOST_CHECK_MESSAGE(
      node.TipHeight() == 31 && node.Tip() == B.back().Hash(),
      "the node reorged to the heavier B tip WITHIN the poll — the feed advanced by accepted-count across "
      "side-branch chunks instead of stalling on the unchanged active tip; got height "
          << node.TipHeight());
  BOOST_CHECK_EQUAL(node_tip, 31);
}

BOOST_AUTO_TEST_SUITE_END()
