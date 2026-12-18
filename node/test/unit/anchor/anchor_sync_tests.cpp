// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the anchor sidecar's orchestration core (AnchorSyncer).
// A mock BitcoinSource drives the syncer: an anchor is surfaced only once its Bitcoin block is buried
// at least D deep, and exactly once. A reorg that orphans the anchor's block drops it, since anchors
// follow Bitcoin's most-work chain. Further cases cover bounded pending memory, recovery of dropped
// anchors, the per-poll fetch cap, bad-header reporting, the full payload of a surfaced anchor,
// submit retry classification (a thrown submit is always retried), and a round-trip test for
// ComputeMerkleBranch (the branch the RPC-sourced sidecar builds folds back to the block's root).

#include "anchor/anchor_sync.h"
#include "anchor/bitcoin_spv.h"

#include <arith_uint256.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <map>
#include <stdexcept>
#include <string>

using namespace specie::anchor;
using namespace specie::spv;

namespace {
const uint32_t kEasyBits = 0x2000ffff;
uint256 PowLimitFor(uint32_t bits) {
  arith_uint256 t;
  t.SetCompact(bits);
  return ArithToUint256(t);
}
uint256 Val(uint64_t v) {
  return ArithToUint256(arith_uint256{v});
}
AnchorId AId(uint64_t v) {
  AnchorId r{};
  for (int i = 0; i < 8; ++i)
    r[i] = static_cast<uint8_t>((v >> (8 * i)) & 0xff);
  return r;
}

BtcHeader MineRoot(const uint256& prev, const uint256& root, uint32_t time, const uint256& pl) {
  BtcHeader h;
  h.version = 0x20000000;
  h.hashPrev = prev;
  h.merkleRoot = root;
  h.time = time;
  h.bits = kEasyBits;
  h.nonce = 0;
  while (!CheckHeaderPoW(h, pl))
    ++h.nonce;
  return h;
}

struct MockSource : BitcoinSource {
  std::map<int64_t, SourceBlock> chain;
  int64_t GetTipHeight() override { return chain.empty() ? -1 : chain.rbegin()->first; }
  std::optional<SourceBlock> GetBlock(int64_t h) override {
    auto it = chain.find(h);
    if (it == chain.end())
      return std::nullopt;
    return it->second;
  }
};

SourceBlock MakeBlock(const uint256& parent,
                      int64_t height,
                      const uint256& pl,
                      bool with_anchor,
                      uint64_t anchor_h = 0,
                      const AnchorId& anchor_id = AnchorId{},
                      uint64_t txid_salt = 0) {
  SourceBlock b;
  b.height = height;
  const uint256 root = with_anchor ? Val(0x700000 + txid_salt) : Val(0x900000 + static_cast<uint64_t>(height));
  b.header = MineRoot(parent, root, static_cast<uint32_t>(1000000 + height * 600), pl);
  b.block_hash = b.header.Hash();
  if (with_anchor) {
    SourceBlock::FoundAnchor fa;
    fa.anchor = Anchor{anchor_h, anchor_id};
    fa.txid = root;
    fa.merkle_position = 0;
    b.anchors.push_back(fa);
  }
  return b;
}

SourceBlock MakeMultiAnchorBlock(const uint256& parent,
                                 int64_t height,
                                 const uint256& pl,
                                 int n,
                                 bool fabricate,
                                 size_t raw_tx_len = 0) {
  std::vector<uint256> txids;
  txids.reserve(static_cast<size_t>(n));
  for (int i = 0; i < n; ++i)
    txids.push_back(Val(0xA00000ull + static_cast<uint64_t>(height) * 1'000'000ull + i));
  const uint256 root = fabricate ? Val(0xF00D) : MerkleRootFromBranch(txids[0], ComputeMerkleBranch(txids, 0), 0);
  SourceBlock b;
  b.height = height;
  b.header = MineRoot(parent, root, static_cast<uint32_t>(1000000 + height * 600), pl);
  b.block_hash = b.header.Hash();
  for (int i = 0; i < n; ++i) {
    SourceBlock::FoundAnchor fa;
    fa.anchor = Anchor{static_cast<uint64_t>(1000 + i), AId(0xC00000ull + i)};
    fa.txid = txids[static_cast<size_t>(i)];
    fa.merkle_position = static_cast<uint32_t>(i);
    fa.merkle_branch =
        fabricate ? std::vector<uint256>{Val(0xBAD0000ull + i)} : ComputeMerkleBranch(txids, static_cast<uint32_t>(i));
    if (raw_tx_len)
      fa.raw_tx.assign(raw_tx_len, static_cast<uint8_t>(0xAB));
    b.anchors.push_back(fa);
  }
  return b;
}
}

BOOST_AUTO_TEST_SUITE(anchor_sync)

BOOST_AUTO_TEST_CASE(surfaces_anchor_only_once_buried) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  MockSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, false);
  src.chain[2] = MakeBlock(src.chain[1].block_hash, 2, pl, true, 500, AId(0xF00D), 2);

  auto out = syncer.Poll(src);
  BOOST_CHECK(out.empty());
  BOOST_CHECK_EQUAL(syncer.PendingCount(), 1u);

  src.chain[3] = MakeBlock(src.chain[2].block_hash, 3, pl, false);
  src.chain[4] = MakeBlock(src.chain[3].block_hash, 4, pl, false);
  out = syncer.Poll(src);
  BOOST_REQUIRE_EQUAL(out.size(), 1u);
  BOOST_CHECK_EQUAL(out[0].verified.anchor.height, 500u);
  BOOST_CHECK(out[0].verified.anchor.id == AId(0xF00D));
  BOOST_CHECK(out[0].verified.btc_block_hash == src.chain[2].block_hash);
  BOOST_CHECK_EQUAL(out[0].verified.btc_depth, 3);
  BOOST_CHECK(out[0].btc_header.Hash() == src.chain[2].block_hash);
  BOOST_CHECK_EQUAL(syncer.PendingCount(), 0u);

  BOOST_CHECK(syncer.Poll(src).empty());
}

BOOST_AUTO_TEST_CASE(a2f1_bad_proof_drop_does_not_permanently_suppress_a_corrected_reserve) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  MockSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, false);
  SourceBlock good = MakeBlock(src.chain[1].block_hash, 2, pl, true, 500, AId(0xF00D), 2);
  SourceBlock bad = good;
  bad.anchors[0].merkle_branch = {Val(0xBAD)};

  src.chain[2] = bad;
  src.chain[3] = MakeBlock(good.block_hash, 3, pl, false);
  src.chain[4] = MakeBlock(src.chain[3].block_hash, 4, pl, false);
  auto out = syncer.Poll(src);
  BOOST_CHECK_MESSAGE(out.empty(), "a bad-proof anchor is not emitted");
  BOOST_CHECK_EQUAL(syncer.PendingCount(), 0u);

  src.chain[2] = good;
  out = syncer.Poll(src);
  BOOST_REQUIRE_MESSAGE(
      out.size() == 1u,
      "the corrected re-serve MUST re-ingest and emit — the bad-proof drop must not retain the dedup key");
  BOOST_CHECK_EQUAL(out[0].verified.anchor.height, 500u);
  BOOST_CHECK(out[0].verified.anchor.id == AId(0xF00D));
}

BOOST_AUTO_TEST_CASE(reorg_drops_orphaned_anchor) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  MockSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, true, 500, AId(0xF00D), 1);
  src.chain[2] = MakeBlock(src.chain[1].block_hash, 2, pl, false, 0, AnchorId{}, 0);
  BOOST_CHECK(syncer.Poll(src).empty());
  BOOST_CHECK_EQUAL(syncer.PendingCount(), 1u);

  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, false, 0, AnchorId{}, 91);
  src.chain[2] = MakeBlock(src.chain[1].block_hash, 2, pl, false, 0, AnchorId{}, 92);
  src.chain[3] = MakeBlock(src.chain[2].block_hash, 3, pl, false, 0, AnchorId{}, 93);
  auto out = syncer.Poll(src);
  BOOST_CHECK(out.empty());
  BOOST_CHECK_EQUAL(syncer.PendingCount(), 0u);
  BOOST_CHECK(chain.Tip() == src.chain[3].block_hash);
}

BOOST_AUTO_TEST_CASE(a_reorged_out_anchor_re_surfaces_when_its_block_wins_again) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  MockSource src;
  const SourceBlock a1 = MakeBlock(cp.Hash(), 1, pl, true, 500, AId(0xF00D), 1);
  src.chain[1] = a1;
  src.chain[2] = MakeBlock(a1.block_hash, 2, pl, false, 0, AnchorId{}, 0);
  BOOST_CHECK(syncer.Poll(src).empty());
  BOOST_CHECK_EQUAL(syncer.PendingCount(), 1u);

  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, false, 0, AnchorId{}, 91);
  src.chain[2] = MakeBlock(src.chain[1].block_hash, 2, pl, false, 0, AnchorId{}, 92);
  src.chain[3] = MakeBlock(src.chain[2].block_hash, 3, pl, false, 0, AnchorId{}, 93);
  BOOST_CHECK(syncer.Poll(src).empty());
  BOOST_CHECK_EQUAL(syncer.PendingCount(), 0u);
  BOOST_CHECK(chain.Tip() == src.chain[3].block_hash);

  src.chain[1] = a1;
  src.chain[2] = MakeBlock(a1.block_hash, 2, pl, false, 0, AnchorId{}, 12);
  src.chain[3] = MakeBlock(src.chain[2].block_hash, 3, pl, false, 0, AnchorId{}, 13);
  src.chain[4] = MakeBlock(src.chain[3].block_hash, 4, pl, false, 0, AnchorId{}, 14);
  src.chain[5] = MakeBlock(src.chain[4].block_hash, 5, pl, false, 0, AnchorId{}, 15);
  auto out = syncer.Poll(src);
  BOOST_REQUIRE_EQUAL(out.size(), 1u);
  BOOST_CHECK_EQUAL(out[0].verified.anchor.height, 500u);
  BOOST_CHECK(chain.Tip() == src.chain[5].block_hash);
}

BOOST_AUTO_TEST_CASE(a_throwing_block_fetch_costs_one_block_not_the_batch) {
  struct FlakySource : MockSource {
    int64_t throw_at{-1};
    std::optional<SourceBlock> GetBlock(int64_t h) override {
      if (h == throw_at)
        throw std::runtime_error("429 rate limited");
      return MockSource::GetBlock(h);
    }
  };

  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 2);

  FlakySource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, true, 500, AId(0xF00D), 1);
  src.chain[2] = MakeBlock(src.chain[1].block_hash, 2, pl, false, 0, AnchorId{}, 92);
  src.chain[3] = MakeBlock(src.chain[2].block_hash, 3, pl, false, 0, AnchorId{}, 93);

  src.throw_at = 2;
  BOOST_CHECK_NO_THROW(syncer.Poll(src));
  BOOST_CHECK_MESSAGE(syncer.PendingCount() == 1u,
                      "block 1's anchor must be ingested even though the fetch of block 2 threw");
  BOOST_CHECK_MESSAGE(
      syncer.LastPollFetchFailures() == 1u,
      "the failure must be COUNTED — a silently-degraded fetch is indistinguishable from a healthy poll");
  BOOST_CHECK_MESSAGE(syncer.LastPollFetchReason().find("429") != std::string::npos,
                      "the first failure's message must be retained, not just tallied: got '"
                          << syncer.LastPollFetchReason() << "'");
  BOOST_CHECK_MESSAGE(syncer.LastPollFetchHeight() == 2,
                      "and the height it failed at — a reason with no location does not narrow anything down");

  src.throw_at = -1;
  const auto out = syncer.Poll(src);
  BOOST_CHECK_EQUAL(syncer.LastPollFetchFailures(), 0u);
  BOOST_CHECK_MESSAGE(syncer.LastPollFetchReason().empty() && syncer.LastPollFetchHeight() == -1,
                      "the reason clears with the count — a stale message on a healthy poll would be worse than none");
  BOOST_REQUIRE_EQUAL(out.size(), 1u);
  BOOST_CHECK_EQUAL(out[0].verified.anchor.height, 500u);
}

BOOST_AUTO_TEST_CASE(a_transient_tx_scan_failure_must_not_lose_the_anchor) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 2);

  MockSource src;
  const SourceBlock healthy = MakeBlock(cp.Hash(), 1, pl, true, 500, AId(0xF00D), 1);
  SourceBlock scan_failed = healthy;
  scan_failed.anchors.clear();
  src.chain[1] = scan_failed;
  src.chain[2] = MakeBlock(healthy.block_hash, 2, pl, false, 0, AnchorId{}, 92);

  BOOST_CHECK(syncer.Poll(src).empty());
  BOOST_CHECK_MESSAGE(syncer.PendingCount() == 0u, "nothing to ingest while the scan is broken");

  src.chain[1] = healthy;
  src.chain[3] = MakeBlock(src.chain[2].block_hash, 3, pl, false, 0, AnchorId{}, 93);
  const auto out = syncer.Poll(src);
  BOOST_REQUIRE_MESSAGE(
      out.size() == 1u,
      "an anchor missed by ONE malformed tx-scan response must still be ingested when the source heals — "
      "the header is a Duplicate on re-sight, and ingesting only on first sight drops it permanently");
  BOOST_CHECK_EQUAL(out[0].verified.anchor.height, 500u);
  BOOST_CHECK(out[0].verified.anchor.id == AId(0xF00D));
}

BOOST_AUTO_TEST_CASE(re_offering_a_held_anchor_does_not_duplicate_it) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 5);

  MockSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, true, 500, AId(0xF00D), 1);
  src.chain[2] = MakeBlock(src.chain[1].block_hash, 2, pl, false, 0, AnchorId{}, 92);

  BOOST_CHECK(syncer.Poll(src).empty());
  BOOST_REQUIRE_EQUAL(syncer.PendingCount(), 1u);
  syncer.Poll(src);
  syncer.Poll(src);
  BOOST_CHECK_MESSAGE(syncer.PendingCount() == 1u,
                      "the anchor is held ONCE however many times the source re-offers it");
}

BOOST_AUTO_TEST_CASE(max_new_per_poll_caps_fresh_fetches) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 1, 2);

  MockSource src;
  uint256 prev = cp.Hash();
  for (int64_t hgt = 1; hgt <= 5; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }
  syncer.Poll(src);
  BOOST_CHECK_EQUAL(syncer.HighWater(), 2);
  BOOST_CHECK_EQUAL(chain.TipHeight(), 2);
  syncer.Poll(src);
  BOOST_CHECK_EQUAL(syncer.HighWater(), 4);
  BOOST_CHECK_EQUAL(chain.TipHeight(), 4);
  syncer.Poll(src);
  BOOST_CHECK_EQUAL(syncer.HighWater(), 5);
  BOOST_CHECK_EQUAL(chain.TipHeight(), 5);
}

BOOST_AUTO_TEST_CASE(bad_header_is_reported_and_not_tracked) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 1);
  BOOST_CHECK_EQUAL(syncer.LastBadHeaderHeight(), -1);

  MockSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, false);
  SourceBlock bad = MakeBlock(src.chain[1].block_hash, 2, pl, true, 500, AId(0xF00D), 2);
  bad.header.nonce = 0;
  while (CheckHeaderPoW(bad.header, pl))
    ++bad.header.nonce;
  bad.block_hash = bad.header.Hash();
  src.chain[2] = bad;

  BOOST_CHECK(syncer.Poll(src).empty());
  BOOST_CHECK_EQUAL(syncer.LastBadHeaderHeight(), 2);
  BOOST_CHECK_EQUAL(chain.TipHeight(), 1);
  BOOST_CHECK_MESSAGE(syncer.PendingCount() == 0u, "an anchor in a header that failed PoW is not held");
}

BOOST_AUTO_TEST_CASE(surfaced_anchor_carries_its_proof_and_raw_tx) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 1);

  MockSource src;
  src.chain[1] = MakeMultiAnchorBlock(cp.Hash(), 1, pl, 5, false, 3);
  const auto out = syncer.Poll(src);
  BOOST_REQUIRE_EQUAL(out.size(), 5u);
  for (size_t i = 0; i < out.size(); ++i) {
    const auto& s = out[i];
    const auto& fa = src.chain[1].anchors[i];
    BOOST_CHECK_EQUAL(s.verified.anchor.height, fa.anchor.height);
    BOOST_CHECK(s.verified.anchor.id == fa.anchor.id);
    BOOST_CHECK(s.verified.btc_txid == fa.txid);
    BOOST_CHECK_EQUAL(s.merkle_position, fa.merkle_position);
    BOOST_CHECK(s.merkle_branch == fa.merkle_branch);
    BOOST_CHECK(s.raw_tx == fa.raw_tx);
    BOOST_CHECK(s.btc_header.Hash() == src.chain[1].block_hash);
    BOOST_CHECK(VerifyTxInclusion(s.verified.btc_txid, s.merkle_branch, s.merkle_position, s.btc_header.merkleRoot));
  }
}

BOOST_AUTO_TEST_CASE(compute_merkle_branch_round_trips) {
  for (uint32_t n : {1u, 2u, 3u, 5u, 8u, 13u}) {
    std::vector<uint256> txids;
    for (uint32_t i = 0; i < n; ++i)
      txids.push_back(Val(0x50000u + i * 7 + 1));
    const uint256 root0 = MerkleRootFromBranch(txids[0], ComputeMerkleBranch(txids, 0), 0);
    for (uint32_t p = 0; p < n; ++p) {
      const auto branch = ComputeMerkleBranch(txids, p);
      BOOST_CHECK_MESSAGE(VerifyTxInclusion(txids[p], branch, p, root0),
                          "n=" << n << " pos=" << p << ": computed branch must fold the leaf to the tree root");
    }
  }
}

BOOST_AUTO_TEST_CASE(submit_outcome_retry_classification) {
  BOOST_CHECK(IsAnchorSubmitTerminal("advanced", true));
  BOOST_CHECK(IsAnchorSubmitTerminal("already-final", false));
  BOOST_CHECK(IsAnchorSubmitTerminal("no-anchor", false));
  BOOST_CHECK(IsAnchorSubmitTerminal("conflict", false));
  BOOST_CHECK(IsAnchorSubmitTerminal("bad-pow", false));
  BOOST_CHECK(IsAnchorSubmitTerminal("not-included", false));

  BOOST_CHECK(!IsAnchorSubmitTerminal("advanced", false));
  BOOST_CHECK(!IsAnchorSubmitTerminal("reorg-raced", false));
  BOOST_CHECK(!IsAnchorSubmitTerminal("awaiting-sync", false));
  BOOST_CHECK(!IsAnchorSubmitTerminal("storage-error", false));
  BOOST_CHECK(!IsAnchorSubmitTerminal("not-yet-validated", false));
  BOOST_CHECK(!IsAnchorSubmitTerminal("not-deep-enough", false));
  BOOST_CHECK(!IsAnchorSubmitTerminal("", false));
}

BOOST_AUTO_TEST_CASE(a_thrown_submit_is_retried_whatever_its_status) {
  SurfacedAnchor a{};
  a.verified.anchor.height = 7;
  auto threw_terminal = [](const SurfacedAnchor&) { return SubmitOutcome{"already-final", false, true}; };
  auto threw_advanced = [](const SurfacedAnchor&) { return SubmitOutcome{"advanced", true, true}; };
  auto done = [](const SurfacedAnchor&) { return SubmitOutcome{"already-final", false, false}; };
  BOOST_CHECK_EQUAL(SubmitBatch({a}, 8, threw_terminal).size(), 1u);
  BOOST_CHECK_EQUAL(SubmitBatch({a}, 8, threw_advanced).size(), 1u);
  BOOST_CHECK_EQUAL(SubmitBatch({a}, 8, done).size(), 0u);
  std::vector<SurfacedAnchor> dropped;
  BOOST_CHECK_EQUAL(SubmitBatch({a}, 0, threw_terminal, &dropped).size(), 0u);
  BOOST_REQUIRE_EQUAL(dropped.size(), 1u);
  BOOST_CHECK_EQUAL(dropped[0].verified.anchor.height, 7u);
}

BOOST_AUTO_TEST_CASE(a_behind_the_node_anchor_is_retried_and_advances_the_floor_on_catchup) {
  const uint64_t H = 10;
  int64_t node_tip = 5;
  int64_t floor = 0;

  auto submit = [&](const SurfacedAnchor& s) -> SubmitOutcome {
    const uint64_t h = s.verified.anchor.height;
    if (node_tip < static_cast<int64_t>(h))
      return SubmitOutcome{"not-yet-validated", false, false};
    floor = static_cast<int64_t>(h);
    return SubmitOutcome{"advanced", true, false};
  };

  SurfacedAnchor a{};
  a.verified.anchor.height = H;

  std::vector<SurfacedAnchor> retry = SubmitBatch({a}, 256, submit);
  BOOST_REQUIRE_EQUAL(retry.size(), 1u);
  BOOST_CHECK_EQUAL(floor, 0);

  node_tip = static_cast<int64_t>(H);

  retry = SubmitBatch(retry, 256, submit);
  BOOST_CHECK_EQUAL(retry.size(), 0u);
  BOOST_CHECK_EQUAL(floor, static_cast<int64_t>(H));
}

BOOST_AUTO_TEST_CASE(advanced_status_reflects_the_real_raise_outcome) {
  BOOST_CHECK_EQUAL(std::string(AnchorAdvancedStatus(true, 0, 10)), "advanced");
  BOOST_CHECK_EQUAL(std::string(AnchorAdvancedStatus(false, 10, 10)), "already-final");
  BOOST_CHECK_EQUAL(std::string(AnchorAdvancedStatus(false, 12, 10)), "already-final");
  BOOST_CHECK_EQUAL(std::string(AnchorAdvancedStatus(false, 3, 10)), "reorg-raced");
  BOOST_CHECK_EQUAL(std::string(AnchorAdvancedStatus(false, 0, 10)), "reorg-raced");
  BOOST_CHECK(!IsAnchorSubmitTerminal(AnchorAdvancedStatus(false, 3, 10), false));
  BOOST_CHECK(IsAnchorSubmitTerminal(AnchorAdvancedStatus(false, 10, 10), false));
  BOOST_CHECK(IsAnchorSubmitTerminal(AnchorAdvancedStatus(true, 0, 10), true));
}

BOOST_AUTO_TEST_CASE(submit_batch_bounds_and_keeps_lowest_height_reporting_drops) {
  auto behind = [](const SurfacedAnchor&) { return SubmitOutcome{"not-yet-validated", false, false}; };
  SurfacedAnchor a{}, b{}, c{};
  a.verified.anchor.height = 1;
  b.verified.anchor.height = 2;
  c.verified.anchor.height = 3;
  std::vector<SurfacedAnchor> dropped;
  auto retry = SubmitBatch({a, b, c}, 2, behind, &dropped);
  BOOST_REQUIRE_EQUAL(retry.size(), 2u);
  BOOST_REQUIRE_EQUAL(dropped.size(), 1u);
  BOOST_CHECK_EQUAL(retry[0].verified.anchor.height, 1u);
  BOOST_CHECK_EQUAL(retry[1].verified.anchor.height, 2u);
  BOOST_CHECK_EQUAL(dropped[0].verified.anchor.height, 3u);

  dropped.assign(3, SurfacedAnchor{});
  auto all = SubmitBatch({a, b}, 8, behind, &dropped);
  BOOST_CHECK_EQUAL(all.size(), 2u);
  BOOST_CHECK_EQUAL(dropped.size(), 0u);
}

BOOST_AUTO_TEST_CASE(conflict_is_terminal_so_acknowledged_alerts_stay_cleared) {
  int calls = 0;
  auto submit = [&](const SurfacedAnchor&) -> SubmitOutcome {
    ++calls;
    return SubmitOutcome{"conflict", false, false};
  };

  SurfacedAnchor a{};
  a.verified.anchor.height = 10;

  auto retry = SubmitBatch({a}, 256, submit);
  BOOST_CHECK_EQUAL(calls, 1);
  BOOST_CHECK_MESSAGE(retry.empty(), "a latched conflict is terminal and must not be resubmitted every poll");
}

BOOST_AUTO_TEST_CASE(fabricated_anchor_flood_is_rejected_at_ingest_not_retained) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  MockSource src;
  const int kFlood = 5000;
  src.chain[1] = MakeMultiAnchorBlock(cp.Hash(), 1, pl, kFlood, true);
  auto out = syncer.Poll(src);
  BOOST_CHECK(out.empty());
  BOOST_CHECK_MESSAGE(
      syncer.PendingCount() == 0u,
      "a fabricated anchor (no valid inclusion proof) must NEVER be retained — this is the memory-exhaustion vector");
  BOOST_CHECK_EQUAL(syncer.LastPollRejectedInclusion(), static_cast<size_t>(kFlood));
  BOOST_CHECK_EQUAL(syncer.PendingBytes(), 0u);

  out = syncer.Poll(src);
  BOOST_CHECK(out.empty());
  BOOST_CHECK_EQUAL(syncer.PendingCount(), 0u);
  BOOST_CHECK_EQUAL(syncer.PendingBytes(), 0u);
}

BOOST_AUTO_TEST_CASE(pending_is_bounded_by_the_byte_budget_even_for_included_anchors) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  MockSource src;
  src.chain[1] = MakeMultiAnchorBlock(cp.Hash(), 1, pl, 400, false, 90'000);
  auto out = syncer.Poll(src);
  BOOST_CHECK(out.empty());
  BOOST_CHECK_MESSAGE(syncer.PendingBytes() <= 32u * 1024 * 1024, "pending memory is capped at the byte budget");
  BOOST_CHECK_MESSAGE(syncer.PendingCount() <= 8192u, "pending count is capped");
  BOOST_CHECK_MESSAGE(syncer.LastPollDroppedForBudget() > 0u,
                      "the anchors beyond the budget were DROPPED (re-offered later), not accumulated");
  const size_t held = syncer.PendingCount();
  out = syncer.Poll(src);
  BOOST_CHECK_EQUAL(syncer.PendingCount(), held);
  BOOST_CHECK_MESSAGE(syncer.PendingBytes() <= 32u * 1024 * 1024, "still capped after a re-poll");
}

BOOST_AUTO_TEST_CASE(budget_saturation_keeps_header_sync_and_eventually_delivers) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  MockSource src;
  src.chain[1] = MakeMultiAnchorBlock(cp.Hash(), 1, pl, 400, false, 90'000);
  uint256 prev = src.chain[1].block_hash;
  for (int64_t hgt = 2; hgt <= 5; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }

  size_t total = syncer.Poll(src).size();
  BOOST_CHECK_MESSAGE(syncer.LastPollDroppedForBudget() > 0, "the budget saturated and deferred some candidates");
  BOOST_CHECK_MESSAGE(
      syncer.HighWater() == 5,
      "header sync CONTINUED past the budget-saturated block (fetched the burial headers) — without this the "
      "retained pending never buries, budget never frees, and sync wedges permanently");
  BOOST_CHECK_MESSAGE(total > 0, "the anchors that fit, now buried by the fetched headers, were delivered");

  for (int i = 0; i < 10 && total < 400; ++i)
    total += syncer.Poll(src).size();
  BOOST_CHECK_MESSAGE(total == 400,
                      "every anchor was EVENTUALLY delivered — none lost, no deadlock despite min_depth>1; got "
                          << total);
}

BOOST_AUTO_TEST_CASE(request_reingest_recovers_a_dropped_anchor_beyond_the_rescan_window) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  MockSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, true, 500, AId(0xF00D), 1);
  uint256 prev = src.chain[1].block_hash;
  for (int64_t hgt = 2; hgt <= 30; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }

  auto out = syncer.Poll(src);
  BOOST_REQUIRE_EQUAL(out.size(), 1u);
  const uint256 bh = src.chain[1].block_hash, txid = src.chain[1].anchors[0].txid;

  BOOST_CHECK_MESSAGE(syncer.Poll(src).empty(), "a re-poll alone does not re-surface an emitted anchor");

  syncer.RequestReingest(bh, txid);
  auto again = syncer.Poll(src);
  BOOST_REQUIRE_MESSAGE(
      again.size() == 1u,
      "RequestReingest re-scanned the dropped anchor's block BELOW the rescan window and re-emitted it");
  BOOST_CHECK(again[0].verified.btc_block_hash == bh);
}

BOOST_AUTO_TEST_CASE(replay_cursor_survives_a_failed_recovery_fetch) {
  struct FlakySource : MockSource {
    int64_t throw_at{-1};
    std::optional<SourceBlock> GetBlock(int64_t h) override {
      if (h == throw_at)
        throw std::runtime_error("429 rate limited");
      return MockSource::GetBlock(h);
    }
  };
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  FlakySource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, true, 500, AId(0xF00D), 1);
  uint256 prev = src.chain[1].block_hash;
  for (int64_t hgt = 2; hgt <= 30; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }

  BOOST_REQUIRE_EQUAL(syncer.Poll(src).size(), 1u);
  const uint256 bh = src.chain[1].block_hash, txid = src.chain[1].anchors[0].txid;

  syncer.RequestReingest(bh, txid);
  src.throw_at = 1;
  BOOST_CHECK_MESSAGE(syncer.Poll(src).empty(), "the failed recovery fetch re-ingested nothing this poll");

  src.throw_at = -1;
  auto again = syncer.Poll(src);
  BOOST_REQUIRE_MESSAGE(
      again.size() == 1u,
      "the replay cursor survived the failed fetch and re-emitted the anchor next poll — retained until "
      "ingestion actually succeeded, not cleared after one failed attempt");
  BOOST_CHECK(again[0].verified.btc_block_hash == bh);
}

BOOST_AUTO_TEST_CASE(replay_cursor_survives_a_nullopt_recovery_fetch) {
  struct NulloptSource : MockSource {
    int64_t null_at{-1};
    std::optional<SourceBlock> GetBlock(int64_t h) override {
      if (h == null_at)
        return std::nullopt;
      return MockSource::GetBlock(h);
    }
  };
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  NulloptSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, true, 500, AId(0xF00D), 1);
  uint256 prev = src.chain[1].block_hash;
  for (int64_t hgt = 2; hgt <= 30; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }

  BOOST_REQUIRE_EQUAL(syncer.Poll(src).size(), 1u);
  const uint256 bh = src.chain[1].block_hash, txid = src.chain[1].anchors[0].txid;

  syncer.RequestReingest(bh, txid);
  src.null_at = 1;
  BOOST_CHECK_MESSAGE(syncer.Poll(src).empty(), "the missing-block recovery fetch re-ingested nothing this poll");
  src.null_at = -1;
  auto again = syncer.Poll(src);
  BOOST_REQUIRE_MESSAGE(
      again.size() == 1u,
      "the cursor survived a NULLOPT recovery fetch (not only a throw) and re-emitted the anchor next poll");
}

BOOST_AUTO_TEST_CASE(forward_progress_when_anchors_exceed_pending_capacity) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 1);

  MockSource src;
  const int kBlocks = 100, kPerBlock = 100;
  uint256 prev = cp.Hash();
  for (int64_t hgt = 1; hgt <= kBlocks; ++hgt) {
    src.chain[hgt] = MakeMultiAnchorBlock(prev, hgt, pl, kPerBlock, false);
    prev = src.chain[hgt].block_hash;
  }

  size_t total = 0;
  for (int i = 0; i < 15 && total < size_t(kBlocks) * kPerBlock; ++i)
    total += syncer.Poll(src).size();
  BOOST_CHECK_MESSAGE(
      total == size_t(kBlocks) * kPerBlock,
      "every included anchor was delivered though they exceed the pending capacity — forward progress does not "
      "depend on the dedup cache size; got "
          << total << " of " << (size_t(kBlocks) * kPerBlock));
}

BOOST_AUTO_TEST_CASE(recovery_survives_a_block_that_falls_out_of_the_window_during_catchup) {
  struct NulloptSource : MockSource {
    int64_t null_at{-1};
    std::optional<SourceBlock> GetBlock(int64_t h) override {
      if (h == null_at)
        return std::nullopt;
      return MockSource::GetBlock(h);
    }
  };
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  NulloptSource src;
  uint256 prev = cp.Hash();
  for (int64_t hgt = 1; hgt <= 30; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, hgt == 7, 500, AId(0xF00D), hgt);
    prev = src.chain[hgt].block_hash;
  }
  BOOST_REQUIRE_EQUAL(syncer.Poll(src).size(), 1u);
  BOOST_REQUIRE_EQUAL(syncer.HighWater(), 30);
  const uint256 bh = src.chain[7].block_hash, txid = src.chain[7].anchors[0].txid;

  syncer.RequestReingest(bh, txid);
  for (int64_t hgt = 31; hgt <= 60; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }
  src.null_at = 7;
  BOOST_CHECK_MESSAGE(syncer.Poll(src).empty(), "the failed recovery fetch re-ingested nothing this poll");
  BOOST_REQUIRE_EQUAL(syncer.HighWater(), 60);

  src.null_at = -1;
  auto again = syncer.Poll(src);
  BOOST_REQUIRE_MESSAGE(
      again.size() == 1u,
      "the requested block fell out of the rescan window as catch-up advanced during the failed poll, yet the "
      "cursor was re-derived against the final window and re-scanned down to it — the request was not lost");
  BOOST_CHECK(again[0].verified.btc_block_hash == bh);
}

BOOST_AUTO_TEST_CASE(budget_skipped_anchor_below_the_window_is_recovered_by_the_cursor) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 1);

  MockSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, false);
  src.chain[2] = MakeMultiAnchorBlock(src.chain[1].block_hash, 2, pl, 400, false, 90'000);
  uint256 prev = src.chain[2].block_hash;
  for (int64_t hgt = 3; hgt <= 40; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }

  size_t total = syncer.Poll(src).size();
  BOOST_CHECK_MESSAGE(syncer.LastPollDroppedForBudget() > 0,
                      "the budget saturated at block 2 and deferred some anchors");
  BOOST_REQUIRE_EQUAL(syncer.HighWater(), 40);
  BOOST_CHECK_MESSAGE(
      syncer.ReingestTargetsOutstanding() > 0u,
      "each budget-deferred anchor is recorded as a specific outstanding recovery target — not just the height");

  for (int i = 0; i < 10 && total < 400; ++i)
    total += syncer.Poll(src).size();
  BOOST_CHECK_MESSAGE(
      total == 400,
      "the budget-deferred anchors, though their block fell below the rescan window, were recovered and every "
      "one delivered; got "
          << total);
  BOOST_CHECK_EQUAL(syncer.ReingestTargetsOutstanding(), 0u);
}

BOOST_AUTO_TEST_CASE(budget_deferred_anchors_survive_an_incomplete_recovery_response) {
  struct TruncSource : MockSource {
    int64_t trunc_block{-1};
    size_t trunc_to{0};
    std::optional<SourceBlock> GetBlock(int64_t h) override {
      auto b = MockSource::GetBlock(h);
      if (b && h == trunc_block && b->anchors.size() > trunc_to)
        b->anchors.resize(trunc_to);
      return b;
    }
  };
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 1);

  TruncSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, false);
  src.chain[2] = MakeMultiAnchorBlock(src.chain[1].block_hash, 2, pl, 400, false, 90'000);
  uint256 prev = src.chain[2].block_hash;
  for (int64_t hgt = 3; hgt <= 40; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }

  size_t total = syncer.Poll(src).size();
  BOOST_CHECK_MESSAGE(syncer.LastPollDroppedForBudget() > 0, "the budget saturated and deferred some anchors");
  BOOST_REQUIRE_EQUAL(syncer.HighWater(), 40);
  const size_t deferred = syncer.ReingestTargetsOutstanding();
  BOOST_REQUIRE_MESSAGE(deferred > 0u, "the deferred anchors are recorded as specific outstanding targets");

  src.trunc_block = 2;
  src.trunc_to = 100;
  total += syncer.Poll(src).size();
  BOOST_CHECK_MESSAGE(
      syncer.ReingestTargetsOutstanding() == deferred,
      "the incomplete response returned the block WITHOUT the deferred anchors, so recovery must remain "
      "outstanding — not be forgotten because the block itself fetched fine; outstanding="
          << syncer.ReingestTargetsOutstanding() << " expected " << deferred);

  src.trunc_block = -1;
  for (int i = 0; i < 10 && total < 400; ++i)
    total += syncer.Poll(src).size();
  BOOST_CHECK_MESSAGE(total == 400,
                      "every deferred anchor was eventually delivered despite the intervening incomplete response; got "
                          << total);
  BOOST_CHECK_EQUAL(syncer.ReingestTargetsOutstanding(), 0u);
}

BOOST_AUTO_TEST_CASE(recovery_stays_outstanding_when_the_block_returns_without_the_requested_anchor) {
  struct OmitSource : MockSource {
    int64_t omit_at{-1};
    std::optional<SourceBlock> GetBlock(int64_t h) override {
      auto b = MockSource::GetBlock(h);
      if (b && h == omit_at)
        b->anchors.clear();
      return b;
    }
  };
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  OmitSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, true, 500, AId(0xF00D), 1);
  uint256 prev = src.chain[1].block_hash;
  for (int64_t hgt = 2; hgt <= 30; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }

  BOOST_REQUIRE_EQUAL(syncer.Poll(src).size(), 1u);
  const uint256 bh = src.chain[1].block_hash, txid = src.chain[1].anchors[0].txid;

  syncer.RequestReingest(bh, txid);
  BOOST_REQUIRE_EQUAL(syncer.ReingestTargetsOutstanding(), 1u);
  src.omit_at = 1;
  BOOST_CHECK_MESSAGE(syncer.Poll(src).empty(), "the block returned without the requested anchor — nothing recovered");
  BOOST_CHECK_MESSAGE(
      syncer.ReingestTargetsOutstanding() == 1u,
      "the request stays OUTSTANDING when the block returns without its anchor — a height-only cursor, which sees "
      "the block 'succeed', would have retired here and lost the request");

  src.omit_at = -1;
  auto again = syncer.Poll(src);
  BOOST_REQUIRE_MESSAGE(again.size() == 1u, "once the anchor is served, the outstanding target recovers it");
  BOOST_CHECK(again[0].verified.btc_block_hash == bh);
  BOOST_CHECK_EQUAL(syncer.ReingestTargetsOutstanding(), 0u);
}

BOOST_AUTO_TEST_CASE(reorged_out_recovery_target_is_resolved_not_retried_forever) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  MockSource src;
  src.chain[1] = MakeBlock(cp.Hash(), 1, pl, true, 500, AId(0xF00D), 1);
  uint256 prev = src.chain[1].block_hash;
  for (int64_t hgt = 2; hgt <= 30; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }
  BOOST_REQUIRE_EQUAL(syncer.Poll(src).size(), 1u);
  const uint256 bh = src.chain[1].block_hash, txid = src.chain[1].anchors[0].txid;

  syncer.RequestReingest(bh, txid);
  BOOST_REQUIRE_EQUAL(syncer.ReingestTargetsOutstanding(), 1u);

  prev = cp.Hash();
  for (int64_t hgt = 1; hgt <= 40; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false, 0, AnchorId{}, 100 + hgt);
    prev = src.chain[hgt].block_hash;
  }
  syncer.Poll(src);
  BOOST_CHECK_MESSAGE(
      syncer.ReingestTargetsOutstanding() == 0u,
      "the target's block reorged off the tracked chain, so recovery is moot — resolve it rather than re-scan "
      "for a block that will never return");
}

BOOST_AUTO_TEST_CASE(high_water_tracks_chain_progress_and_deep_reorg_widens_window) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  AnchorSyncer syncer(chain, 3);

  MockSource src;
  uint256 prev = cp.Hash();
  for (int64_t hgt = 1; hgt <= 30; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false);
    prev = src.chain[hgt].block_hash;
  }
  syncer.Poll(src);
  BOOST_REQUIRE_EQUAL(chain.TipHeight(), 30);
  BOOST_REQUIRE_EQUAL(syncer.HighWater(), 30);

  // Lying source returns a duplicate header for heights 31..130: HighWater must stay at 30.
  const SourceBlock dup = src.chain[30];
  for (int64_t hgt = 31; hgt <= 130; ++hgt)
    src.chain[hgt] = dup;
  syncer.Poll(src);
  BOOST_CHECK_EQUAL(syncer.HighWater(), 30);

  // Replace with a heavier competing branch forking at height 1 (depth 30 > kReorgRescanWindow=24):
  // rescan window widens automatically across polls and reaches the fork without stalling.
  src.chain.clear();
  prev = cp.Hash();
  for (int64_t hgt = 1; hgt <= 35; ++hgt) {
    src.chain[hgt] = MakeBlock(prev, hgt, pl, false, 0, AnchorId{}, 500 + hgt);
    prev = src.chain[hgt].block_hash;
  }
  for (int poll = 0; poll < 4 && chain.TipHeight() < 35; ++poll)
    syncer.Poll(src);
  BOOST_CHECK_EQUAL(chain.TipHeight(), 35);
  BOOST_CHECK(chain.Tip() == src.chain[35].block_hash);
}

BOOST_AUTO_TEST_SUITE_END()
