// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that ChainstateManager::MarkHeaderFailedOnStructuralReject returns its persistence status.
// SubmitBlock's structural-reject paths use it to return SYSTEM_ERROR (a local disk fault), not
// INVALID, when the durable FAILED-mark write fails, so the sender is never punished.
//   - indexed header, OnInvalidBlock write succeeds: true (caller returns INVALID)
//   - indexed header, OnInvalidBlock write fails: false (caller returns SYSTEM_ERROR)
//   - no indexed header to condemn: true, and the sink is not called
// The durable write is made once, for the condemned block, with BLOCK_FAILED_VALID already set on the
// record it writes, so a restart reloads the block as failed.

#include "util/csm_setup.h"

#include <sync.h>
#include <kernel/cs_main.h>

#include <boost/test/unit_test.hpp>

#include <vector>

using specie::test::CsmHarness;
using specie::test::CsmHeader;

namespace {
struct PersistRecordingSink : specie::test::HeaderOnlyTestSink {
  std::vector<uint256> persisted;
  std::vector<uint32_t> status_at_persist;
  bool OnInvalidBlock(const ::CBlockIndex& index) override {
    persisted.push_back(index.GetBlockHash());
    status_at_persist.push_back(index.nStatus);
    return HeaderOnlyTestSink::OnInvalidBlock(index);
  }
};

bool InCandidates(CsmHarness& h, const uint256& hash) {
  for (const auto& c : h.csm->DebugCandidateHashes())
    if (c == hash)
      return true;
  return false;
}
}

BOOST_AUTO_TEST_SUITE(mark_header_failed_persist)

BOOST_AUTO_TEST_CASE(indexed_block_persist_success_returns_true_and_calls_the_sink) {
  CsmHarness h;
  ::CBlockIndex* b2 = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  h.commit_sink.fail_invalid_persist = false;
  h.commit_sink.invalid_persist_calls = 0;
  LOCK(::cs_main);
  const bool ok = h.csm->MarkHeaderFailedOnStructuralReject(b2->GetBlockHash());
  BOOST_CHECK_MESSAGE(ok, "a persisted FAILED mark returns true -> the caller returns INVALID");
  BOOST_CHECK_MESSAGE(h.commit_sink.invalid_persist_calls >= 1,
                      "the durable FAILED-mark write was attempted for the indexed block");
  BOOST_CHECK_MESSAGE(b2->nStatus & BLOCK_FAILED_VALID, "the indexed block is marked BLOCK_FAILED_VALID");
}

BOOST_AUTO_TEST_CASE(indexed_block_persist_failure_returns_false_and_calls_the_sink) {
  CsmHarness h;
  ::CBlockIndex* b2 = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  h.commit_sink.fail_invalid_persist = true;
  h.commit_sink.invalid_persist_calls = 0;
  LOCK(::cs_main);
  const bool ok = h.csm->MarkHeaderFailedOnStructuralReject(b2->GetBlockHash());
  BOOST_CHECK_MESSAGE(
      !ok,
      "a FAILED-mark persist failure must return false -> the caller returns SYSTEM_ERROR (not INVALID)");
  BOOST_CHECK_MESSAGE(h.commit_sink.invalid_persist_calls >= 1, "the durable FAILED-mark write was attempted");
}

BOOST_AUTO_TEST_CASE(unknown_hash_returns_true_and_skips_the_sink) {
  CsmHarness h;
  h.commit_sink.fail_invalid_persist = true;
  h.commit_sink.invalid_persist_calls = 0;
  LOCK(::cs_main);
  uint256 unknown;
  unknown.begin()[0] = 0xAB;
  const bool ok = h.csm->MarkHeaderFailedOnStructuralReject(unknown);
  BOOST_CHECK_MESSAGE(ok, "no indexed header to update -> nothing to persist -> success (caller -> INVALID)");
  BOOST_CHECK_MESSAGE(h.commit_sink.invalid_persist_calls == 0,
                      "the durable write is SKIPPED when there is nothing indexed to condemn");
}

BOOST_AUTO_TEST_CASE(structural_reject_persists_the_condemned_block_once_with_the_failed_bit_set) {
  CsmHarness h;
  PersistRecordingSink sink;
  h.csm->SetCommitSink(&sink);
  ::CBlockIndex* b2 = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  ::CBlockIndex* b1 = b2->pprev;
  ::CBlockIndex* c1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 30, h.powbits));
  BOOST_REQUIRE(b1 && c1);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b2);

  const bool ok = h.csm->MarkHeaderFailedOnStructuralReject(b1->GetBlockHash());
  BOOST_CHECK(ok);
  BOOST_REQUIRE_EQUAL(sink.persisted.size(), 1u);
  BOOST_CHECK_MESSAGE(sink.persisted[0] == b1->GetBlockHash(), "the durable write is for the condemned block");
  BOOST_CHECK_MESSAGE(sink.status_at_persist[0] & BLOCK_FAILED_VALID,
                      "the record handed to the durable write already carries BLOCK_FAILED_VALID");
  BOOST_CHECK(b1->nStatus & BLOCK_FAILED_VALID);
  BOOST_CHECK_MESSAGE(b2->nStatus & BLOCK_FAILED_VALID, "the descendant is marked failed in memory");
  BOOST_CHECK(!InCandidates(h, b1->GetBlockHash()));
  BOOST_CHECK(!InCandidates(h, b2->GetBlockHash()));
  BOOST_CHECK_MESSAGE(h.csm->GetBestHeader() == c1,
                      "the best header moves off the failed subtree to the best valid header");
  BOOST_CHECK_MESSAGE(h.csm->GetBestInvalid() == b2, "the best invalid block is the heaviest failed descendant");
}

BOOST_AUTO_TEST_CASE(invalidateblock_persists_the_failed_bit_before_any_tip_move) {
  CsmHarness h;
  PersistRecordingSink sink;
  h.csm->SetCommitSink(&sink);
  ::CBlockIndex* b2 = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b2);

  BOOST_REQUIRE(h.csm->InvalidateBlock(b2->GetBlockHash()));
  BOOST_REQUIRE_EQUAL(sink.persisted.size(), 1u);
  BOOST_CHECK(sink.persisted[0] == b2->GetBlockHash());
  BOOST_CHECK_MESSAGE(sink.status_at_persist[0] & BLOCK_FAILED_VALID,
                      "InvalidateBlock hands the durable write a record that already carries BLOCK_FAILED_VALID");

  ::CBlockIndex* c2 = h.BuildBranch(h.genesis_hash, h.base_time + 50, 2, 40);
  ::CBlockIndex* c1 = c2->pprev;
  h.Activate();
  BOOST_REQUIRE(h.Tip() == c2);
  sink.fail_invalid_persist = true;
  BOOST_CHECK_MESSAGE(!h.csm->InvalidateBlock(c1->GetBlockHash()), "a failed durable write fails InvalidateBlock");
  BOOST_CHECK_MESSAGE(h.Tip() == c2, "a failed durable write leaves the tip where it was");
}

BOOST_AUTO_TEST_CASE(a_persisted_failed_tip_is_rolled_back_by_the_next_activation) {
  CsmHarness h;
  ::CBlockIndex* b3 = h.BuildBranch(h.genesis_hash, h.base_time, 3, 10);
  ::CBlockIndex* b2 = b3->pprev;
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b3);

  BOOST_REQUIRE(h.csm->TestPersistFailedNoDisconnect(b3->GetBlockHash()));
  h.csm->RecalculateBestHeader();
  BOOST_REQUIRE_MESSAGE(h.Tip() == b3, "fixture: the tip is FAILED but still connected, as after a crash");
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == b2, "activation rolls the FAILED tip back to its valid parent");
  BOOST_CHECK(b3->nStatus & BLOCK_FAILED_VALID);
}

BOOST_AUTO_TEST_SUITE_END()
