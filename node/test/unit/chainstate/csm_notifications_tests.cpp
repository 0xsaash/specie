// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unit tests for chain-signal and fatal-error notifications from the chainstate manager.
// Chain signals go to an injected IChainSignalSink and fatal errors to kernel::Notifications.
// Checks that tip updates, connects and disconnects are announced, including after a reorg whose
// top block is invalid and after a pure invalidation rollback, and that disconnects precede
// connects within a reorg.
// A competing chain of any depth is not fatal: the node adopts the heavier chain and stays up.

#include "util/csm_setup.h"

#include <util/time.h>

#include <boost/test/unit_test.hpp>

#include <vector>

using specie::test::CsmHarness;

namespace {
struct ScopedMockTime {
  explicit ScopedMockTime(int64_t t) { ::SetMockTime(std::chrono::seconds{t}); }
  ~ScopedMockTime() { ::SetMockTime(std::chrono::seconds{0}); }
  ScopedMockTime(const ScopedMockTime&) = delete;
  ScopedMockTime& operator=(const ScopedMockTime&) = delete;
};

struct OrderRecordingSink : specie::chainstate::IChainSignalSink {
  std::vector<std::pair<char, int>> log;
  void OnBlockConnected(const ::CBlockIndex& i) override { log.push_back({'C', i.nHeight}); }
  void OnBlockDisconnected(const ::CBlockIndex& i) override { log.push_back({'D', i.nHeight}); }
  void OnUpdatedBlockTip(const ::CBlockIndex&, const ::CBlockIndex*, bool) override {}
  void clear() { log.clear(); }
};

struct InvalidAtSink : specie::chainstate::IStateCommitSink {
  uint256 bad;
  Result OnConnect(::CBlockIndex& i) override {
    return i.GetBlockHash() == bad ? Result::REJECT_INVALID : Result::COMMITTED;
  }
  Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
};
}
using specie::test::CsmHeader;
using specie::test::RecordingSignalSink;
using specie::test::FatalRecorder;

BOOST_AUTO_TEST_SUITE(csm_notifications)

BOOST_AUTO_TEST_CASE(deep_reorg_followed_non_fatal) {
  CsmHarness h;
  FatalRecorder rec;
  h.csm->SetNotifications(&rec);

  auto* main_tip = h.BuildBranch(h.genesis_hash, h.base_time, 7, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == main_tip);

  auto* fork_tip = h.BuildBranch(h.genesis_hash, h.base_time, 8, 30);
  h.Activate();

  BOOST_CHECK(!rec.fired);
  BOOST_CHECK(h.Tip() == fork_tip);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 8);
}

BOOST_AUTO_TEST_CASE(allowed_reorg_no_fatal) {
  CsmHarness h;
  FatalRecorder rec;
  h.csm->SetNotifications(&rec);

  h.BuildBranch(h.genesis_hash, h.base_time, 5, 10);
  h.Activate();
  auto* fork_tip = h.BuildBranch(h.genesis_hash, h.base_time, 6, 30);
  h.Activate();

  BOOST_CHECK(!rec.fired);
  BOOST_CHECK(h.Tip() == fork_tip);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 6);
}

BOOST_AUTO_TEST_CASE(chaintip_on_tip_change) {
  CsmHarness h;
  RecordingSignalSink sink;
  h.csm->SetSignalSink(&sink);

  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE_EQUAL(sink.tip_updates.size(), 1u);
  BOOST_CHECK_EQUAL(sink.tip_updates[0], 1);
  BOOST_CHECK(sink.tip_hashes[0] == a->GetBlockHash());

  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_REQUIRE_EQUAL(sink.tip_updates.size(), 2u);
  BOOST_CHECK_EQUAL(sink.tip_updates[1], 2);
  BOOST_CHECK(sink.tip_hashes[1] == b->GetBlockHash());
}

BOOST_AUTO_TEST_CASE(chaintip_during_reorg) {
  CsmHarness h;
  RecordingSignalSink sink;
  h.csm->SetSignalSink(&sink);

  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  const size_t before = sink.tip_updates.size();

  h.BuildBranch(h.genesis_hash, h.base_time, 3, 20);
  h.Activate();
  BOOST_CHECK(sink.tip_updates.size() > before);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 3);
}

BOOST_AUTO_TEST_CASE(updated_block_tip_fires_when_reorg_top_is_invalid) {
  InvalidAtSink bad_sink;
  CsmHarness h;
  RecordingSignalSink sink;
  h.csm->SetSignalSink(&sink);

  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a);
  BOOST_REQUIRE_EQUAL(sink.tip_updates.size(), 1u);

  auto* b3 = h.BuildBranch(h.genesis_hash, h.base_time, 3, 10);
  auto* b2 = b3->pprev;
  bad_sink.bad = b3->GetBlockHash();
  h.csm->SetCommitSink(&bad_sink);

  const size_t before = sink.tip_updates.size();
  h.Activate();

  BOOST_CHECK(h.Tip() == b2);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 2);
  BOOST_CHECK(b3->nStatus & BLOCK_FAILED_VALID);
  BOOST_REQUIRE_GT(sink.tip_updates.size(), before);
  BOOST_CHECK_EQUAL(sink.tip_updates.back(), 2);
  BOOST_CHECK(sink.tip_hashes.back() == b2->GetBlockHash());
}

BOOST_AUTO_TEST_CASE(updated_block_tip_fires_on_pure_invalidation_rollback) {
  CsmHarness h;
  RecordingSignalSink sink;
  h.csm->SetSignalSink(&sink);

  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 3);
  const size_t before = sink.tip_updates.size();

  const ::CBlockIndex* old_tip = h.Tip();
  BOOST_REQUIRE(h.csm->InvalidateBlock(c->GetBlockHash()));
  h.csm->ActivateBestChain(nullptr, old_tip);

  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 2);
  BOOST_CHECK(c->nStatus & BLOCK_FAILED_VALID);
  BOOST_REQUIRE_EQUAL(sink.tip_updates.size(), before + 1);
  BOOST_CHECK_EQUAL(sink.tip_updates.back(), 2);
  BOOST_CHECK(sink.tip_hashes.back() == b->GetBlockHash());
}

BOOST_AUTO_TEST_CASE(block_connected_notification) {
  CsmHarness h;
  RecordingSignalSink sink;
  h.csm->SetSignalSink(&sink);

  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();

  BOOST_REQUIRE_EQUAL(sink.connected_hashes.size(), 3u);
  BOOST_CHECK(sink.connected_hashes[0] == a->GetBlockHash());
  BOOST_CHECK(sink.connected_hashes[1] == b->GetBlockHash());
  BOOST_CHECK(sink.connected_hashes[2] == c->GetBlockHash());
}

BOOST_AUTO_TEST_CASE(no_sink_no_crash) {
  CsmHarness h;
  h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 1);
}

BOOST_AUTO_TEST_CASE(clear_sink_stops_notifications) {
  CsmHarness h;
  RecordingSignalSink sink;
  h.csm->SetSignalSink(&sink);

  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE_EQUAL(sink.connected.size(), 1u);

  h.csm->SetSignalSink(nullptr);
  h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_CHECK_EQUAL(sink.connected.size(), 1u);
}

BOOST_AUTO_TEST_CASE(tip_update_ibd_flag_is_post_connect) {
  constexpr int64_t IBD_STALE = 5 * 24 * 3600;
  const int64_t mock_now = 1700000000;
  ScopedMockTime mock(mock_now);

  CsmHarness h(static_cast<uint32_t>(mock_now - IBD_STALE - 100000));
  RecordingSignalSink sink;
  h.csm->SetSignalSink(&sink);

  const auto stale = static_cast<uint32_t>(mock_now - IBD_STALE - 3600);
  const auto recent = static_cast<uint32_t>(mock_now - 3600);

  uint256 prev = h.genesis_hash;
  for (int i = 1; i <= 3; ++i) {
    auto* p = h.Accept(CsmHeader(prev, stale + i * 120, i, h.powbits));
    BOOST_REQUIRE(p);
    prev = p->GetBlockHash();
  }
  h.Activate();
  BOOST_REQUIRE(h.csm->IsInitialBlockDownload());
  sink.clear();

  for (int i = 0; i < 3; ++i) {
    auto* p = h.Accept(CsmHeader(prev, stale + (4 + i) * 120, 100 + i, h.powbits));
    BOOST_REQUIRE(p);
    prev = p->GetBlockHash();
  }
  for (int i = 0; i < 4; ++i) {
    auto* p = h.Accept(CsmHeader(prev, recent + i * 120, 200 + i, h.powbits));
    BOOST_REQUIRE(p);
    prev = p->GetBlockHash();
  }
  BOOST_REQUIRE(h.csm->IsInitialBlockDownload());

  h.Activate();
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 10);
  BOOST_CHECK(!h.csm->IsInitialBlockDownload());

  BOOST_CHECK_EQUAL(sink.connected.size(), 7u);
  BOOST_REQUIRE(!sink.tip_ibd.empty());
  BOOST_CHECK(sink.tip_ibd.back() == false);
}

BOOST_AUTO_TEST_CASE(reorg_notification_order_disconnect_before_connect) {
  CsmHarness h;
  OrderRecordingSink sink;
  h.SetSignalSink(&sink);

  h.BuildBranch(h.genesis_hash, h.base_time, 3, 10);
  h.Activate();
  sink.clear();

  h.BuildBranch(h.genesis_hash, h.base_time, 4, 30);
  h.Activate();
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 4);

  std::vector<int> disc, conn;
  bool seen_connect = false;
  for (const auto& [ev, height] : sink.log) {
    if (ev == 'C') {
      seen_connect = true;
      conn.push_back(height);
    } else {
      BOOST_CHECK_MESSAGE(!seen_connect, "a BlockDisconnected fired AFTER a BlockConnected — wrong reorg order");
      disc.push_back(height);
    }
  }
  const std::vector<int> expect_disc{3, 2, 1};
  const std::vector<int> expect_conn{1, 2, 3, 4};
  BOOST_CHECK_MESSAGE(disc == expect_disc, "disconnects not in tip-first order (3,2,1)");
  BOOST_CHECK_MESSAGE(conn == expect_conn, "connects not in fork-first order (1,2,3,4)");
}

BOOST_AUTO_TEST_SUITE_END()
