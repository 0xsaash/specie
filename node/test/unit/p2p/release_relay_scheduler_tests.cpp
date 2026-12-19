// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Fixed-clock tests for ReleaseRelayScheduler.
// A peer that announces 12 batches in one instant is issued at most ten
// GETDATAs before tokens refill: four, then four, then two, matching the
// per-peer in-flight cap of four and the burst bucket of ten tokens.
// NOTFOUND, solicitation timeout, and peer disconnect each free the in-flight
// slot, the P2P queue reservation, and the reserved token. NOTFOUND retries a
// backup advertiser immediately and writes no grace entry. A reply inside the
// 60-second grace window after timeout is LateGrace; later is Unsolicited.
// When all 32 P2P verify slots are full, further announcements stay queued.
// A flooding peer is capped at 32 announced entries and does not evict others.
// Boundary cases pin the timeout, grace and refill edges, the advertiser and global announce caps,
// wrong-peer replies, the skip predicate, and the Phase A slot release. The global in-flight cap
// equals the verify-slot cap, so the slot check always fires first and is the one tested.

#include <p2p/release_relay_scheduler.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <vector>

using specie::p2p::DeliveryDisposition;
using specie::p2p::FRI_BUCKET_BURST_MILLI;
using specie::p2p::FRI_TOKEN_UNIT_MILLI;
using specie::p2p::FRI_BUCKET_REFILL_PER_MS;
using specie::p2p::LATE_REPLY_GRACE_MS;
using specie::p2p::MAX_ADVERTISERS_PER_BATCH;
using specie::p2p::MAX_ANNOUNCED_RELEASE_BATCHES;
using specie::p2p::MAX_ANNOUNCED_PER_PEER;
using specie::p2p::MAX_INFLIGHT_RELEASE_BATCHES_PER_PEER;
using specie::p2p::MAX_P2P_VERIFY_QUEUE_SLOTS;
using specie::p2p::ReleaseRelayScheduler;
using specie::p2p::SOLICITATION_TIMEOUT_MS;

namespace {

uint256 BatchHash(uint32_t k) {
  uint256 h{};
  h.begin()[0] = static_cast<uint8_t>(k & 0xFFu);
  h.begin()[1] = static_cast<uint8_t>((k >> 8) & 0xFFu);
  h.begin()[2] = static_cast<uint8_t>((k >> 16) & 0xFFu);
  h.begin()[3] = static_cast<uint8_t>((k >> 24) & 0xFFu);
  return h;
}

auto NeverSkip = [](const uint256&) { return false; };

}

BOOST_AUTO_TEST_SUITE(release_relay_scheduler_tests)

BOOST_AUTO_TEST_CASE(fixed_clock_token_reservation_caps_burst_at_10) {
  ReleaseRelayScheduler sched;
  const int64_t t0 = 100'000;
  const int64_t peer = 1;

  for (uint32_t i = 1; i <= 12; ++i) {
    sched.OnInv(peer, BatchHash(i), t0);
  }

  auto w1 = sched.TickAndSchedule(t0, NeverSkip);
  BOOST_REQUIRE_EQUAL(w1.size(), MAX_INFLIGHT_RELEASE_BATCHES_PER_PEER);
  BOOST_CHECK_EQUAL(sched.PeerTokensMilli(peer, t0), 6 * FRI_TOKEN_UNIT_MILLI);
  for (const auto& a : w1) {
    BOOST_CHECK(sched.OnDelivery(peer, a.batch_id, t0) == DeliveryDisposition::Solicited);
  }

  auto w2 = sched.TickAndSchedule(t0, NeverSkip);
  BOOST_REQUIRE_EQUAL(w2.size(), 4u);
  BOOST_CHECK_EQUAL(sched.PeerTokensMilli(peer, t0), 2 * FRI_TOKEN_UNIT_MILLI);
  for (const auto& a : w2) {
    BOOST_CHECK(sched.OnDelivery(peer, a.batch_id, t0) == DeliveryDisposition::Solicited);
  }

  auto w3 = sched.TickAndSchedule(t0, NeverSkip);
  BOOST_REQUIRE_EQUAL(w3.size(), 2u);
  BOOST_CHECK_EQUAL(sched.PeerTokensMilli(peer, t0), 0);
  for (const auto& a : w3) {
    BOOST_CHECK(sched.OnDelivery(peer, a.batch_id, t0) == DeliveryDisposition::Solicited);
  }

  BOOST_CHECK(sched.TickAndSchedule(t0, NeverSkip).empty());

  auto w4 = sched.TickAndSchedule(t0 + 400, NeverSkip);
  BOOST_CHECK_EQUAL(w4.size(), 2u);
}

BOOST_AUTO_TEST_CASE(notfound_timeout_and_disconnect_refund_all_three_resources) {
  ReleaseRelayScheduler sched;
  const int64_t t0 = 500'000;

  {
    const uint256 b = BatchHash(100);
    sched.OnInv(1, b, t0);
    sched.OnInv(2, b, t0);
    auto a1 = sched.TickAndSchedule(t0, NeverSkip);
    BOOST_REQUIRE_EQUAL(a1.size(), 1u);
    BOOST_CHECK_EQUAL(a1[0].peer_id, 1);
    BOOST_CHECK_EQUAL(sched.ReservedP2pSlots(), 1u);
    BOOST_CHECK_EQUAL(sched.PeerTokensMilli(1, t0), 9 * FRI_TOKEN_UNIT_MILLI);

    BOOST_CHECK(sched.OnNotFound(1, b, t0));
    BOOST_CHECK_EQUAL(sched.ReservedP2pSlots(), 0u);
    BOOST_CHECK_EQUAL(sched.LateGraceCount(), 0u);
    BOOST_CHECK_EQUAL(sched.PeerTokensMilli(1, t0), FRI_BUCKET_BURST_MILLI);

    auto a2 = sched.TickAndSchedule(t0, NeverSkip);
    BOOST_REQUIRE_EQUAL(a2.size(), 1u);
    BOOST_CHECK_EQUAL(a2[0].peer_id, 2);
    BOOST_CHECK(sched.OnDelivery(2, b, t0) == DeliveryDisposition::Solicited);
    sched.OnP2pVerifyFinished(b);
  }

  {
    const uint256 b = BatchHash(200);
    sched.OnInv(3, b, t0);
    sched.OnInv(4, b, t0);
    auto a1 = sched.TickAndSchedule(t0, NeverSkip);
    BOOST_REQUIRE_EQUAL(a1.size(), 1u);
    BOOST_CHECK_EQUAL(a1[0].peer_id, 3);
    BOOST_CHECK_EQUAL(sched.InFlightCount(), 1u);
    BOOST_CHECK_EQUAL(sched.ReservedP2pSlots(), 1u);

    sched.OnPeerDisconnected(3);
    BOOST_CHECK_EQUAL(sched.InFlightCount(), 0u);
    BOOST_CHECK_EQUAL(sched.ReservedP2pSlots(), 0u);

    auto a2 = sched.TickAndSchedule(t0, NeverSkip);
    BOOST_REQUIRE_EQUAL(a2.size(), 1u);
    BOOST_CHECK_EQUAL(a2[0].peer_id, 4);
    BOOST_CHECK(sched.OnDelivery(4, b, t0) == DeliveryDisposition::Solicited);
    sched.OnP2pVerifyFinished(b);
  }
}

BOOST_AUTO_TEST_CASE(late_reply_grace_window_and_unsolicited_disposition) {
  ReleaseRelayScheduler sched;
  const int64_t t0 = 1'000'000;
  const uint256 b1 = BatchHash(301);
  const uint256 b2 = BatchHash(302);
  const uint256 b_never = BatchHash(999);

  BOOST_CHECK(sched.OnDelivery(10, b_never, t0) == DeliveryDisposition::Unsolicited);

  sched.OnInv(10, b1, t0);
  sched.OnInv(10, b2, t0);
  auto acts = sched.TickAndSchedule(t0, NeverSkip);
  BOOST_REQUIRE_EQUAL(acts.size(), 2u);
  BOOST_CHECK_EQUAL(sched.PeerTokensMilli(10, t0), 8 * FRI_TOKEN_UNIT_MILLI);

  const int64_t t_exp = t0 + SOLICITATION_TIMEOUT_MS;
  BOOST_CHECK(sched.TickAndSchedule(t_exp, NeverSkip).empty());
  BOOST_CHECK_EQUAL(sched.InFlightCount(), 0u);
  BOOST_CHECK_EQUAL(sched.ReservedP2pSlots(), 0u);
  BOOST_CHECK_EQUAL(sched.LateGraceCount(), 2u);

  BOOST_CHECK(sched.OnDelivery(10, b1, t_exp + 10'000) == DeliveryDisposition::LateGrace);
  BOOST_CHECK(sched.OnDelivery(10, b1, t_exp + 10'001) == DeliveryDisposition::Unsolicited);

  BOOST_CHECK(sched.OnDelivery(10, b2, t_exp + LATE_REPLY_GRACE_MS + 1) == DeliveryDisposition::Unsolicited);
}

BOOST_AUTO_TEST_CASE(single_advertiser_queue_saturation_and_per_peer_cap) {
  ReleaseRelayScheduler sched;
  const int64_t t0 = 2'000'000;

  std::vector<uint256> queued;
  for (int64_t p = 1; p <= 8; ++p) {
    for (uint32_t j = 0; j < 4; ++j) {
      const uint256 id = BatchHash(static_cast<uint32_t>(p * 100 + j));
      sched.OnInv(p, id, t0);
    }
  }
  auto batch32 = sched.TickAndSchedule(t0, NeverSkip);
  BOOST_REQUIRE_EQUAL(batch32.size(), MAX_P2P_VERIFY_QUEUE_SLOTS);
  for (const auto& a : batch32) {
    BOOST_CHECK(sched.OnDelivery(a.peer_id, a.batch_id, t0) == DeliveryDisposition::Solicited);
    queued.push_back(a.batch_id);
  }
  BOOST_CHECK_EQUAL(sched.QueuedP2pCount(), MAX_P2P_VERIFY_QUEUE_SLOTS);
  BOOST_CHECK_EQUAL(sched.ReservedP2pSlots(), MAX_P2P_VERIFY_QUEUE_SLOTS);

  for (uint32_t k = 1; k <= 3; ++k) {
    sched.OnInv(99, BatchHash(900 + k), t0);
  }
  BOOST_CHECK(sched.TickAndSchedule(t0, NeverSkip).empty());
  BOOST_CHECK_EQUAL(sched.AnnouncedCount(), 3u);

  for (uint32_t k = 1; k <= 50; ++k) {
    sched.OnInv(666, BatchHash(6000 + k), t0);
  }
  BOOST_CHECK_EQUAL(sched.AnnouncedCount(), 3u + MAX_ANNOUNCED_PER_PEER);

  for (size_t i = 0; i < 3; ++i) {
    sched.OnP2pVerifyFinished(queued[i]);
  }
  auto recovered = sched.TickAndSchedule(t0, NeverSkip);
  BOOST_REQUIRE_EQUAL(recovered.size(), 3u);
  for (const auto& a : recovered) {
    BOOST_CHECK_EQUAL(a.peer_id, 99);
  }
}

BOOST_AUTO_TEST_CASE(constants_are_pinned) {
  BOOST_CHECK_EQUAL(MAX_ANNOUNCED_RELEASE_BATCHES, 256u);
  BOOST_CHECK_EQUAL(MAX_ANNOUNCED_PER_PEER, 32u);
  BOOST_CHECK_EQUAL(MAX_ADVERTISERS_PER_BATCH, 4u);
  BOOST_CHECK_EQUAL(MAX_INFLIGHT_RELEASE_BATCHES_PER_PEER, 4u);
  BOOST_CHECK_EQUAL(MAX_P2P_VERIFY_QUEUE_SLOTS, 32u);
  BOOST_CHECK_EQUAL(SOLICITATION_TIMEOUT_MS, 30'000);
  BOOST_CHECK_EQUAL(LATE_REPLY_GRACE_MS, 60'000);
  BOOST_CHECK_EQUAL(FRI_TOKEN_UNIT_MILLI, 1'000);
  BOOST_CHECK_EQUAL(FRI_BUCKET_REFILL_PER_MS, 5);
  BOOST_CHECK_EQUAL(FRI_BUCKET_BURST_MILLI, 10'000);
}

BOOST_AUTO_TEST_CASE(timeout_grace_and_refill_boundaries) {
  ReleaseRelayScheduler sched;
  const int64_t t0 = 3'000'000;
  const uint256 b = BatchHash(401);
  sched.OnInv(20, b, t0);
  BOOST_REQUIRE_EQUAL(sched.TickAndSchedule(t0, NeverSkip).size(), 1u);

  const int64_t t_exp = t0 + SOLICITATION_TIMEOUT_MS;
  BOOST_CHECK(sched.TickAndSchedule(t_exp - 1, NeverSkip).empty());
  BOOST_CHECK_MESSAGE(sched.InFlightCount() == 1u, "one millisecond before the deadline the pull is still in flight");
  BOOST_CHECK(sched.TickAndSchedule(t_exp, NeverSkip).empty());
  BOOST_CHECK_EQUAL(sched.InFlightCount(), 0u);
  BOOST_REQUIRE_EQUAL(sched.LateGraceCount(), 1u);
  BOOST_CHECK_MESSAGE(sched.OnDelivery(20, b, t_exp + LATE_REPLY_GRACE_MS - 1) == DeliveryDisposition::LateGrace,
                      "a reply one millisecond before the grace deadline is LateGrace");

  sched.OnInv(21, b, t0);
  BOOST_REQUIRE_EQUAL(sched.TickAndSchedule(t0, NeverSkip).size(), 1u);
  BOOST_CHECK(sched.TickAndSchedule(t_exp, NeverSkip).empty());
  BOOST_REQUIRE_EQUAL(sched.LateGraceCount(), 1u);
  BOOST_CHECK(sched.TickAndSchedule(t_exp + LATE_REPLY_GRACE_MS - 1, NeverSkip).empty());
  BOOST_CHECK_EQUAL(sched.LateGraceCount(), 1u);
  BOOST_CHECK(sched.TickAndSchedule(t_exp + LATE_REPLY_GRACE_MS, NeverSkip).empty());
  BOOST_CHECK_MESSAGE(sched.LateGraceCount() == 0u, "a grace entry is pruned at its deadline");
  BOOST_CHECK_MESSAGE(sched.OnDelivery(21, b, t_exp + LATE_REPLY_GRACE_MS) == DeliveryDisposition::Unsolicited,
                      "a reply at the grace deadline is Unsolicited");
  BOOST_CHECK_EQUAL(sched.LateGraceCount(), 0u);

  // Refill: one token per 200 ms after a fully drained bucket.
  ReleaseRelayScheduler r;
  const int64_t t1 = 4'000'000;
  for (uint32_t i = 0; i < 10; ++i) {
    r.OnInv(30, BatchHash(500 + i), t1);
  }
  for (int round = 0; round < 3; ++round) {
    for (const auto& a : r.TickAndSchedule(t1, NeverSkip))
      BOOST_REQUIRE(r.OnDelivery(a.peer_id, a.batch_id, t1) == DeliveryDisposition::Solicited);
  }
  BOOST_REQUIRE_EQUAL(r.PeerTokensMilli(30, t1), 0);
  r.OnInv(30, BatchHash(600), t1);
  BOOST_CHECK(r.TickAndSchedule(t1 + 199, NeverSkip).empty());
  BOOST_CHECK_EQUAL(r.TickAndSchedule(t1 + 200, NeverSkip).size(), 1u);
}

BOOST_AUTO_TEST_CASE(advertiser_cap_wrong_peer_replies_and_skip_predicate) {
  ReleaseRelayScheduler sched;
  const int64_t t0 = 5'000'000;
  const uint256 b = BatchHash(700);
  for (int64_t p = 1; p <= 5; ++p)
    sched.OnInv(p, b, t0);
  BOOST_CHECK_EQUAL(sched.AnnouncedCount(), 1u);
  // Disconnecting the first four advertisers empties the entry; the fifth was never recorded.
  for (int64_t p = 1; p <= 3; ++p)
    sched.OnPeerDisconnected(p);
  BOOST_CHECK_EQUAL(sched.AnnouncedCount(), 1u);
  sched.OnPeerDisconnected(4);
  BOOST_CHECK_MESSAGE(sched.AnnouncedCount() == 0u, "a fifth advertiser of one batch is not recorded");
  BOOST_CHECK(sched.TickAndSchedule(t0, NeverSkip).empty());

  const uint256 c = BatchHash(701);
  sched.OnInv(10, c, t0);
  sched.OnInv(11, c, t0);
  auto a = sched.TickAndSchedule(t0, NeverSkip);
  BOOST_REQUIRE_EQUAL(a.size(), 1u);
  BOOST_CHECK_EQUAL(a[0].peer_id, 10);
  BOOST_CHECK_MESSAGE(!sched.OnNotFound(11, c, t0), "NOTFOUND from a peer that was not asked is ignored");
  BOOST_CHECK_EQUAL(sched.InFlightCount(), 1u);
  BOOST_CHECK_MESSAGE(sched.OnDelivery(11, c, t0) == DeliveryDisposition::Unsolicited,
                      "a delivery from a peer that was not asked is unsolicited");
  BOOST_CHECK_EQUAL(sched.InFlightCount(), 1u);
  BOOST_CHECK_EQUAL(sched.QueuedP2pCount(), 0u);
  BOOST_CHECK(sched.OnDelivery(10, c, t0) == DeliveryDisposition::Solicited);
  BOOST_CHECK_EQUAL(sched.QueuedP2pCount(), 1u);
  sched.OnInv(12, c, t0);
  BOOST_CHECK_MESSAGE(sched.AnnouncedCount() == 0u, "an INV for a batch already queued for verify is ignored");
  sched.OnPhaseARejected(c);
  BOOST_CHECK_EQUAL(sched.QueuedP2pCount(), 0u);
  BOOST_CHECK_EQUAL(sched.ReservedP2pSlots(), 0u);

  const uint256 d = BatchHash(702);
  const uint256 e = BatchHash(703);
  sched.OnInv(13, d, t0);
  sched.OnInv(13, e, t0);
  auto skip_d = [&](const uint256& id) { return id == d; };
  auto acts = sched.TickAndSchedule(t0, skip_d);
  BOOST_REQUIRE_EQUAL(acts.size(), 1u);
  BOOST_CHECK(acts[0].batch_id == e);
  BOOST_CHECK_MESSAGE(sched.AnnouncedCount() == 1u, "a skipped batch is dropped from the announced set");
}

BOOST_AUTO_TEST_CASE(global_announced_cap_evicts_the_oldest_batch) {
  ReleaseRelayScheduler sched;
  const int64_t t0 = 6'000'000;
  const size_t peers = MAX_ANNOUNCED_RELEASE_BATCHES / MAX_ANNOUNCED_PER_PEER + 1;
  for (size_t p = 1; p <= peers; ++p)
    for (uint32_t j = 0; j < MAX_ANNOUNCED_PER_PEER; ++j)
      sched.OnInv(static_cast<int64_t>(p), BatchHash(static_cast<uint32_t>(p * 1000 + j)), t0);
  BOOST_CHECK_EQUAL(sched.AnnouncedCount(), MAX_ANNOUNCED_RELEASE_BATCHES);

  auto acts = sched.TickAndSchedule(t0, NeverSkip);
  BOOST_REQUIRE(!acts.empty());
  BOOST_CHECK_MESSAGE(acts[0].peer_id == 2 && acts[0].batch_id == BatchHash(2000),
                      "the first peer's batches were the oldest and were evicted");
  for (const auto& a : acts)
    BOOST_CHECK_NE(a.peer_id, 1);
}

BOOST_AUTO_TEST_CASE(timed_out_sybils_do_not_starve_responsive_peer) {
  ReleaseRelayScheduler sched;
  const int64_t t0 = 7'000'000;

  // Eight silent sybils announce 8 fake batches each (64 total) BEFORE honest peer 99 announces.
  for (int64_t p = 1; p <= 8; ++p) {
    for (uint32_t j = 0; j < 8; ++j) {
      sched.OnInv(p, BatchHash(static_cast<uint32_t>(p * 1000 + j)), t0);
    }
  }
  const uint256 honest_batch = BatchHash(99'001);
  sched.OnInv(99, honest_batch, t0);

  // Initial pass fills all 32 slots with the 8 sybils.
  auto wave1 = sched.TickAndSchedule(t0, NeverSkip);
  BOOST_REQUIRE_EQUAL(wave1.size(), MAX_P2P_VERIFY_QUEUE_SLOTS);

  // All 32 sybil pulls time out silently; honest peer 99 (0 timeouts) must jump ahead of the
  // sybils' remaining 32 queued announcements immediately on the timeout tick.
  const int64_t t_exp = t0 + SOLICITATION_TIMEOUT_MS;
  auto wave2 = sched.TickAndSchedule(t_exp, NeverSkip);
  BOOST_REQUIRE(!wave2.empty());
  BOOST_CHECK_EQUAL(wave2[0].peer_id, 99);
  BOOST_CHECK(wave2[0].batch_id == honest_batch);
  BOOST_CHECK(sched.OnDelivery(99, honest_batch, t_exp) == DeliveryDisposition::Solicited);
  sched.OnP2pVerifyFinished(honest_batch);
}

BOOST_AUTO_TEST_SUITE_END()
