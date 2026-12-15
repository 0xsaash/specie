// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unit tests for chain reorganization in the chainstate manager, run header-index-only with
// proof-of-work skipped via CsmHarness.
// Covers simple, medium and deep reorgs (any depth is followed), fork-point detection, the equal-work
// tie-break (the first block admitted as a candidate wins, whatever the index order), block
// connect/disconnect signals across a reorg, retention of losing forks, and the Bitcoin-anchoring
// finality floor (a reorg or invalidation below the floor is refused, including when the tip sits
// exactly at the floor, while forward progress and reorgs forking at or above the floor are allowed).
// Forcing a reorg from genesis uses an extra block rather than a lower nBits, because the
// difficulty check runs even when PoW is skipped.

#include "util/csm_setup.h"

#include <boost/test/unit_test.hpp>

using specie::test::CsmHarness;
using specie::test::CsmHeader;
using specie::test::RecordingSignalSink;

BOOST_AUTO_TEST_SUITE(csm_reorg)

BOOST_AUTO_TEST_CASE(simple_reorg) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE(a && h.Tip() == a);

  auto* b = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 1200, 11, h.powbits));
  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 12, h.powbits));
  h.Activate();
  BOOST_CHECK(h.Tip() == c);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 2);
}

BOOST_AUTO_TEST_CASE(medium_reorg) {
  CsmHarness h;
  h.BuildBranch(h.genesis_hash, h.base_time, 3, 10);
  h.Activate();
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 3);

  auto* w = h.BuildBranch(h.genesis_hash, h.base_time, 4, 20);
  h.Activate();
  BOOST_CHECK(h.Tip() == w);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 4);
}

BOOST_AUTO_TEST_CASE(deep_reorg_followed) {
  CsmHarness h;
  auto* main_tip = h.BuildBranch(h.genesis_hash, h.base_time, 7, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == main_tip);
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 7);

  auto* fork_tip = h.BuildBranch(h.genesis_hash, h.base_time, 8, 30);
  h.Activate();
  BOOST_CHECK(h.Tip() == fork_tip);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 8);
}

BOOST_AUTO_TEST_CASE(very_deep_reorg_followed) {
  CsmHarness h;
  auto* main_tip = h.BuildBranch(h.genesis_hash, h.base_time, 101, 100);
  h.Activate();
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 101);
  BOOST_REQUIRE(h.Tip() == main_tip);

  auto* fork_tip = h.BuildBranch(h.genesis_hash, h.base_time, 102, 2000);
  h.Activate();
  BOOST_REQUIRE(h.Tip() != nullptr);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 102);
  BOOST_CHECK(h.Tip() == fork_tip);
}

BOOST_AUTO_TEST_CASE(fork_point_detection) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == c);

  auto* x = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 2400, 11, h.powbits));
  auto* y = h.Accept(CsmHeader(x->GetBlockHash(), h.base_time + 3000, 12, h.powbits));
  auto* z = h.Accept(CsmHeader(y->GetBlockHash(), h.base_time + 3600, 13, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == z);

  BOOST_CHECK(LastCommonAncestor(c, z) == a);
}

BOOST_AUTO_TEST_CASE(fork_point_is_genesis) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a);

  auto* p = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 1200, 11, h.powbits));
  auto* q = h.Accept(CsmHeader(p->GetBlockHash(), h.base_time + 1800, 12, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == q);

  const ::CBlockIndex* genesis_idx = h.Lookup(h.genesis_hash);
  BOOST_REQUIRE(genesis_idx != nullptr);
  BOOST_CHECK(LastCommonAncestor(a, q) == genesis_idx);
}

BOOST_AUTO_TEST_CASE(equal_work_no_reorg) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a);

  h.Accept(CsmHeader(h.genesis_hash, h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_CHECK(h.Tip() == a);
}

BOOST_AUTO_TEST_CASE(equal_work_tie_break_is_first_seen) {
  CsmHarness h;
  auto* first = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* second = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 1200, 2, h.powbits));
  BOOST_REQUIRE(first && second && first != second);
  BOOST_REQUIRE(first->nSequenceId < second->nSequenceId);
  h.Activate();
  BOOST_CHECK(h.Tip() == first);
}

BOOST_AUTO_TEST_CASE(equal_work_tie_break_follows_candidate_admission_order_not_index_order) {
  for (int admit_later_first = 0; admit_later_first < 2; ++admit_later_first) {
    CsmHarness h;
    specie::validation::ValidationState s1, s2;
    ::CBlockIndex* x = h.csm->AcceptBlockHeader(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits), s1);
    ::CBlockIndex* y = h.csm->AcceptBlockHeader(CsmHeader(h.genesis_hash, h.base_time + 1200, 2, h.powbits), s2);
    BOOST_REQUIRE(x && y && x != y);
    BOOST_REQUIRE(x->nChainWork == y->nChainWork);
    ::CBlockIndex* seen_first = admit_later_first ? y : x;
    ::CBlockIndex* seen_second = admit_later_first ? x : y;
    h.csm->TryAddBlockIndexCandidate(seen_first);
    h.csm->TryAddBlockIndexCandidate(seen_second);
    BOOST_REQUIRE(seen_first->nSequenceId < seen_second->nSequenceId);
    h.Activate();
    BOOST_CHECK_MESSAGE(h.Tip() == seen_first,
                        "equal work: the first candidate admitted wins (admission order "
                            << (admit_later_first ? "reversed" : "matches index order") << ")");
  }
}

BOOST_AUTO_TEST_CASE(equal_work_three_way_tie_picks_the_first_admitted_and_explicit_equal_work_target_is_ignored) {
  CsmHarness h;
  specie::validation::ValidationState s;
  ::CBlockIndex* p = h.csm->AcceptBlockHeader(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits), s);
  ::CBlockIndex* q = h.csm->AcceptBlockHeader(CsmHeader(h.genesis_hash, h.base_time + 700, 2, h.powbits), s);
  ::CBlockIndex* r = h.csm->AcceptBlockHeader(CsmHeader(h.genesis_hash, h.base_time + 800, 3, h.powbits), s);
  BOOST_REQUIRE(p && q && r);
  h.csm->TryAddBlockIndexCandidate(q);
  h.csm->TryAddBlockIndexCandidate(r);
  h.csm->TryAddBlockIndexCandidate(p);
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == q, "the first admitted of three equal-work tips wins");

  BOOST_REQUIRE(h.csm->ActivateBestChain(r));
  BOOST_CHECK_MESSAGE(h.Tip() == q, "an explicit equal-work target does not displace the current tip");
}

BOOST_AUTO_TEST_CASE(insufficient_work_no_reorg) {
  CsmHarness h;
  auto* b = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b);

  h.Accept(CsmHeader(h.genesis_hash, h.base_time + 5000, 30, h.powbits));
  h.Activate();
  BOOST_CHECK(h.Tip() == b);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 2);
}

BOOST_AUTO_TEST_CASE(multiple_competing_forks) {
  CsmHarness h;
  auto* b = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b);

  h.BuildBranch(h.genesis_hash, h.base_time, 2, 20);
  h.Activate();
  BOOST_CHECK(h.Tip() == b);

  auto* r = h.BuildBranch(h.genesis_hash, h.base_time, 3, 30);
  h.Activate();
  BOOST_CHECK(h.Tip() == r);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 3);
}

BOOST_AUTO_TEST_CASE(block_signals_on_reorg) {
  CsmHarness h;
  RecordingSignalSink sink;
  h.SetSignalSink(&sink);

  h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  sink.clear();

  h.BuildBranch(h.genesis_hash, h.base_time, 3, 20);
  h.Activate();

  BOOST_REQUIRE_EQUAL(sink.connected.size(), 3u);
  BOOST_CHECK_EQUAL(sink.connected[0], 1);
  BOOST_CHECK_EQUAL(sink.connected[1], 2);
  BOOST_CHECK_EQUAL(sink.connected[2], 3);
  BOOST_CHECK_EQUAL(sink.disconnected.size(), 2u);
}

BOOST_AUTO_TEST_CASE(losing_fork_retained) {
  CsmHarness h;
  auto* b = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b);

  auto* x = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 5000, 30, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b);

  const ::CBlockIndex* found = h.Lookup(x->GetBlockHash());
  BOOST_CHECK(found == x);
  BOOST_CHECK_EQUAL(found->nHeight, 1);
}

// spec: rule:btcfinality
BOOST_AUTO_TEST_CASE(finality_floor_refuses_subfloor_reorg) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == c);

  h.csm->SetFinalityFloor(2);
  BOOST_CHECK_EQUAL(h.csm->FinalityFloor(), 2);

  h.BuildBranch(h.genesis_hash, h.base_time, 5, 50);
  h.Activate();
  BOOST_CHECK(h.Tip() == c);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 3);
}

BOOST_AUTO_TEST_CASE(finality_floor_refuses_subfloor_reorg_when_the_tip_sits_exactly_at_the_floor) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b);

  h.csm->SetFinalityFloor(2);
  h.BuildBranch(h.genesis_hash, h.base_time, 4, 50);
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == b, "a tip AT the floor height is final: a reorg forking below it is refused");
}

BOOST_AUTO_TEST_CASE(finality_floor_refusal_still_adopts_the_best_above_floor_chain) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == c);

  h.csm->SetFinalityFloor(2);

  h.BuildBranch(h.genesis_hash, h.base_time, 5, 50);
  ::CBlockIndex* good = h.BuildBranch(b->GetBlockHash(), h.base_time + 5000, 2, 70);
  BOOST_REQUIRE_EQUAL(good->nHeight, 4);

  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == good,
      "a floor-refused heaviest candidate must not block adoption of the best valid above-floor chain — tip @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1) << ", expected the above-floor branch @ 4");
  BOOST_CHECK_EQUAL(h.csm->FinalityFloor(), 2);
}

BOOST_AUTO_TEST_CASE(finality_floor_below_tip_allows_forward_progress) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b && h.Tip()->nHeight == 2);

  h.csm->SetFinalityFloor(5);
  BOOST_REQUIRE_EQUAL(h.csm->FinalityFloor(), 5);

  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == c && h.Tip()->nHeight == 3,
                      "a node below the finality floor must still extend forward (the switch disconnects nothing); "
                      "before the fix ValidateReorg FLOOR_REFUSED its own next block, wedging every fresh sync. tip @ "
                          << (h.Tip() ? (int)h.Tip()->nHeight : -1));

  h.BuildBranch(c->GetBlockHash(), h.base_time + 2400, 4, 5);
  h.Activate();
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 7);
  BOOST_CHECK_EQUAL(h.csm->FinalityFloor(), 5);
}

BOOST_AUTO_TEST_CASE(finality_floor_below_tip_keeps_a_subfloor_candidate_checked) {
  CsmHarness h;
  const auto body = [&](const ::CBlockIndex* p) { h.csm->ReceivedBlockTransactions(const_cast<::CBlockIndex*>(p), 1); };
  body(h.Lookup(h.genesis_hash));

  auto* first = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* second = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 1200, 2, h.powbits));
  BOOST_REQUIRE(first && second && first != second);
  body(first);
  body(second);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == first && h.Tip()->nHeight == 1 && second->HaveNumChainTxs());

  h.csm->SetFinalityFloor(3);
  BOOST_REQUIRE_EQUAL(h.csm->FinalityFloor(), 3);

  h.Activate();
  BOOST_CHECK(h.Tip() == first && h.Tip()->nHeight == 1);
}

BOOST_AUTO_TEST_CASE(finality_floor_allows_reorg_above_floor) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == c);

  h.csm->SetFinalityFloor(2);

  auto* w = h.BuildBranch(b->GetBlockHash(), h.base_time + 5000, 3, 70);
  h.Activate();
  BOOST_CHECK(h.Tip() == w);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 5);
  BOOST_CHECK_EQUAL(h.csm->FinalityFloor(), 2);
}

BOOST_AUTO_TEST_CASE(finality_floor_refuses_invalidateblock_at_or_below) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == c);

  h.csm->SetFinalityFloor(2);

  BOOST_CHECK_MESSAGE(!h.csm->InvalidateBlock(b->GetBlockHash()), "invalidateblock AT the finality floor is refused");
  BOOST_CHECK_MESSAGE(!h.csm->InvalidateBlock(a->GetBlockHash()),
                      "invalidateblock BELOW the finality floor is refused");

  BOOST_CHECK_MESSAGE(h.Tip() == c, "the tip is untouched by the refused invalidations");
  BOOST_CHECK_MESSAGE(!(a->nStatus & BLOCK_FAILED_VALID), "sub-floor block not marked FAILED");
  BOOST_CHECK_MESSAGE(!(b->nStatus & BLOCK_FAILED_VALID), "floor block not marked FAILED");
  BOOST_CHECK_MESSAGE(!(c->nStatus & BLOCK_FAILED_VALID), "descendants not marked FAILED");
}

BOOST_AUTO_TEST_CASE(finality_floor_allows_invalidateblock_above) {
  CsmHarness h;
  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* b = h.Accept(CsmHeader(a->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == c);

  h.csm->SetFinalityFloor(2);

  BOOST_CHECK_MESSAGE(h.csm->InvalidateBlock(c->GetBlockHash()),
                      "invalidateblock ABOVE the floor still succeeds (not over-blocked)");
  BOOST_CHECK_MESSAGE(h.Tip() == b, "the tip rolls back to the floor block");
  BOOST_CHECK_MESSAGE((c->nStatus & BLOCK_FAILED_VALID), "the above-floor block IS marked failed");
}

BOOST_AUTO_TEST_CASE(bodied_reorg_follows_the_heavier_branch) {
  CsmHarness h;
  const auto body = [&](const ::CBlockIndex* p) { h.csm->ReceivedBlockTransactions(const_cast<::CBlockIndex*>(p), 1); };
  body(h.Lookup(h.genesis_hash));

  auto* a = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  body(a);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a && a->HaveNumChainTxs());

  auto* b = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 1200, 11, h.powbits));
  auto* c = h.Accept(CsmHeader(b->GetBlockHash(), h.base_time + 1800, 12, h.powbits));
  body(b);
  body(c);
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == c && h.Tip()->nHeight == 2,
      "a bodied heavier branch is adopted via the real HasConnectableBody admission (not the header-only path)");
  h.Activate();
  BOOST_CHECK(h.Tip() == c);
}

BOOST_AUTO_TEST_CASE(bodied_deep_reorg_keeps_count_invariants) {
  CsmHarness h;
  const auto body = [&](const ::CBlockIndex* p) { h.csm->ReceivedBlockTransactions(const_cast<::CBlockIndex*>(p), 1); };
  body(h.Lookup(h.genesis_hash));

  ::CBlockIndex* prev = const_cast<::CBlockIndex*>(h.Lookup(h.genesis_hash));
  uint256 pv = h.genesis_hash;
  uint32_t t = h.base_time;
  for (int k = 1; k <= 3; ++k) {
    t += 600;
    auto* x = h.Accept(CsmHeader(pv, t, k, h.powbits));
    body(x);
    pv = x->GetBlockHash();
    prev = x;
  }
  h.Activate();
  BOOST_REQUIRE(h.Tip() && h.Tip()->nHeight == 3);

  uint256 fv = h.genesis_hash;
  uint32_t ft = h.base_time;
  ::CBlockIndex* ftip = nullptr;
  for (int k = 1; k <= 4; ++k) {
    ft += 600;
    ftip = h.Accept(CsmHeader(fv, ft, 30 + k, h.powbits));
    body(ftip);
    fv = ftip->GetBlockHash();
  }
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == ftip && h.Tip()->nHeight == 4,
      "a bodied heavier branch is adopted through a deep count-bearing disconnect without tripping CheckBlockIndex");
}
BOOST_AUTO_TEST_SUITE_END()
