// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// csm_findmostwork_tests: tests the ancestor walk in FindMostWorkCandidate.
// Unlike Bitcoin's FindMostWorkChain, Specie decides whether an ancestor has data through the commit
// sink's HasConnectableBody, not the BLOCK_HAVE_DATA flag.
// A heavier branch with a body-less interior block must not win: the walk drops that sub-chain and
// the node stays on the lighter, fully connectable chain. When the body arrives, the heavy chain wins.
// A second case covers a body-less parent that already carries a chain-tx count, whose stranded
// grandchild is re-admitted when the body arrives.

#include "util/csm_setup.h"

#include <boost/test/unit_test.hpp>

#include <set>

using specie::test::CsmHarness;
using specie::test::CsmHeader;

namespace {
struct BodyGateSink : specie::chainstate::IStateCommitSink {
  std::set<uint256> bodyless;
  Result OnConnect(::CBlockIndex&) override { return Result::COMMITTED; }
  Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
  bool HasConnectableBody(const ::CBlockIndex& index) const override {
    return bodyless.find(index.GetBlockHash()) == bodyless.end();
  }
};

bool InCandidates(CsmHarness& h, const uint256& hash) {
  for (const auto& c : h.csm->DebugCandidateHashes())
    if (c == hash)
      return true;
  return false;
}
}

BOOST_AUTO_TEST_SUITE(csm_findmostwork)

BOOST_AUTO_TEST_CASE(skips_bodyless_ancestor_then_connects_when_data_arrives) {
  CsmHarness h;
  BodyGateSink gate;
  h.csm->SetCommitSink(&gate);

  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a2 && h.Tip()->nHeight == 2);

  auto* x1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 11, h.powbits));
  auto* x2 = h.Accept(CsmHeader(x1->GetBlockHash(), h.base_time + 1300, 12, h.powbits));
  auto* x3 = h.Accept(CsmHeader(x2->GetBlockHash(), h.base_time + 1900, 13, h.powbits));
  const uint256 x3h = x3->GetBlockHash();
  gate.bodyless = {x2->GetBlockHash()};

  BOOST_REQUIRE(InCandidates(h, x3h));

  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == a2 && h.Tip()->nHeight == 2,
                      "heavier branch with a body-less ancestor must NOT win — the walk skips it and falls back to A2");
  BOOST_CHECK_MESSAGE(h.Tip()->GetBlockHash() != x3h, "X3 must not be the tip while its ancestor X2 is body-less");
  BOOST_CHECK_MESSAGE(!InCandidates(h, x3h), "the body-less sub-chain is dropped from the candidate set");

  gate.bodyless.clear();
  h.csm->TryAddBlockIndexCandidate(x3);
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == x3 && h.Tip()->nHeight == 3,
                      "once X2's body is connectable the heavier X1->X2->X3 chain becomes the tip");
  (void)x1;
}

BOOST_AUTO_TEST_CASE(counted_bodyless_parent_strands_grandchild_then_readmits_when_body_arrives) {
  CsmHarness h;
  BodyGateSink gate;
  h.csm->SetCommitSink(&gate);

  auto* gen = const_cast<::CBlockIndex*>(h.Lookup(h.genesis_hash));
  h.csm->ReceivedBlockTransactions(gen, 1);

  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.csm->ReceivedBlockTransactions(a1, 1);
  h.csm->ReceivedBlockTransactions(a2, 1);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a2 && h.Tip()->nHeight == 2);

  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 11, h.powbits));
  auto* c = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1300, 12, h.powbits));
  auto* g = h.Accept(CsmHeader(c->GetBlockHash(), h.base_time + 1900, 13, h.powbits));
  const uint256 gh = g->GetBlockHash();

  gate.bodyless = {c->GetBlockHash()};
  h.csm->ReceivedBlockTransactions(b1, 1);
  h.csm->ReceivedBlockTransactions(c, 1);
  h.csm->ReceivedBlockTransactions(g, 1);
  BOOST_REQUIRE(InCandidates(h, gh));

  BOOST_CHECK_MESSAGE(c->HaveNumChainTxs(), "fixture: C must be COUNTED, or the level assertion below is vacuous");
  BOOST_CHECK_MESSAGE(
      !c->IsValid(BLOCK_VALID_SCRIPTS),
      "a counted but body-less block must NOT reach BLOCK_VALID_SCRIPTS -- that level is what makes a block "
      "servable off-chain, and C has no body");
  BOOST_CHECK_MESSAGE((c->nStatus & BLOCK_VALID_MASK) == BLOCK_VALID_TREE,
                      "a counted but body-less block stays at BLOCK_VALID_TREE exactly : the count is not a validity "
                      "level and must not move it");

  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == a2 && h.Tip()->nHeight == 2,
                      "a heavier branch through a CountedBodyless parent must not win — G is dropped, tip stays A2");
  BOOST_CHECK_MESSAGE(!InCandidates(h, gh), "the stranded grandchild leaves the candidate set");
  BOOST_CHECK_MESSAGE(h.csm->DebugStrandSize() == 1,
                      "G is parked in m_counted_bodyless_strand (not lost), keyed by the CountedBodyless parent C");

  gate.bodyless.clear();
  h.csm->ReceivedBlockTransactions(c, 1);
  BOOST_CHECK_MESSAGE(h.csm->DebugStrandSize() == 0, "the strand drains when C's body arrives");
  BOOST_CHECK_MESSAGE(
      InCandidates(h, gh),
      "when the CountedBodyless parent's body arrives, ReceivedBlockTransactions must re-admit the stranded "
      "grandchild from m_counted_bodyless_strand");

  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == g && h.Tip()->nHeight == 3,
                      "once C's body arrives the heavier weld 1->C->G chain becomes the tip");
  (void)b1;
}

BOOST_AUTO_TEST_CASE(tip_retreat_below_skipped_leaf_activates_interior_block) {
  struct DeferLeafSink : specie::chainstate::IStateCommitSink {
    std::set<uint256> bodyless;
    std::set<uint256> deferred;
    Result OnConnect(::CBlockIndex&) override { return Result::COMMITTED; }
    Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
    bool HasConnectableBody(const ::CBlockIndex& index) const override {
      return bodyless.find(index.GetBlockHash()) == bodyless.end();
    }
    specie::chainstate::AdmissionVerdict VerifyRootsForAdmission(const ::CBlockIndex& index) override {
      return deferred.count(index.GetBlockHash()) ? specie::chainstate::AdmissionVerdict::DEFER
                                                  : specie::chainstate::AdmissionVerdict::MATCH;
    }
  };

  // Subcase 1: leaf B4 is stripped (bodyless) while only the leaf was seeded after recovery;
  // rolling back failed active tips A3->A2->A1 must activate interior connectable block B3.
  {
    CsmHarness h;
    DeferLeafSink sink;
    h.csm->SetCommitSink(&sink);

    auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
    auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
    auto* a3 = h.Accept(CsmHeader(a2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
    h.Activate();
    BOOST_REQUIRE(h.Tip() == a3 && h.Tip()->nHeight == 3);

    auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 11, h.powbits));
    auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1300, 12, h.powbits));
    auto* b3 = h.Accept(CsmHeader(b2->GetBlockHash(), h.base_time + 1900, 13, h.powbits));
    auto* b4 = h.Accept(CsmHeader(b3->GetBlockHash(), h.base_time + 2500, 14, h.powbits));
    sink.bodyless = {b4->GetBlockHash()};

    BOOST_REQUIRE(h.csm->TestPersistFailedNoDisconnect(a2->GetBlockHash()));
    BOOST_REQUIRE(h.csm->TestPersistFailedNoDisconnect(a3->GetBlockHash()));
    h.csm->SeedCandidatesAfterRecovery();
    BOOST_REQUIRE(InCandidates(h, b4->GetBlockHash()));
    BOOST_REQUIRE(!InCandidates(h, b3->GetBlockHash()));

    h.Activate();
    BOOST_CHECK_MESSAGE(h.Tip() == b3 && h.Tip()->nHeight == 3,
                        "dropping bodyless leaf B4 after tip retreat to A1 must re-offer and activate interior B3");
  }

  // Subcase 2: leaf B4 is admission-deferred while only the leaf was seeded after recovery;
  // rolling back failed active tips A3->A2->A1 must still re-offer and activate interior B3.
  {
    CsmHarness h;
    DeferLeafSink sink;
    h.csm->SetCommitSink(&sink);

    auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
    auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
    auto* a3 = h.Accept(CsmHeader(a2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
    h.Activate();
    BOOST_REQUIRE(h.Tip() == a3 && h.Tip()->nHeight == 3);

    auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 21, h.powbits));
    auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1300, 22, h.powbits));
    auto* b3 = h.Accept(CsmHeader(b2->GetBlockHash(), h.base_time + 1900, 23, h.powbits));
    auto* b4 = h.Accept(CsmHeader(b3->GetBlockHash(), h.base_time + 2500, 24, h.powbits));
    sink.deferred = {b4->GetBlockHash()};

    BOOST_REQUIRE(h.csm->TestPersistFailedNoDisconnect(a2->GetBlockHash()));
    BOOST_REQUIRE(h.csm->TestPersistFailedNoDisconnect(a3->GetBlockHash()));
    h.csm->SeedCandidatesAfterRecovery();
    BOOST_REQUIRE(InCandidates(h, b4->GetBlockHash()));
    BOOST_REQUIRE(!InCandidates(h, b3->GetBlockHash()));

    h.Activate();
    BOOST_CHECK_MESSAGE(h.Tip() == b3 && h.Tip()->nHeight == 3,
                        "deferring leaf B4 after tip retreat to A1 must re-offer and activate interior B3");
  }
}

BOOST_AUTO_TEST_SUITE_END()
