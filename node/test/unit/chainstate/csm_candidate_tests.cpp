// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the chain state manager's activation-candidate set and block invalidation.
// Covers: a losing fork is retained as a candidate; InvalidateBlock marks the target and all
// descendants failed (BLOCK_FAILED_VALID) and repopulates candidates excluding the failed subtree;
// a competing fork activates once the main chain is invalidated; AcceptBlockHeader rejects a header
// descending from a failed block; ReconsiderBlock reverses invalidation; the candidate container
// keeps its work ordering; lighter or tie-losing blocks are not admitted; a condemned leaf leaves the
// set; the best-invalid record keeps the heaviest failed block until reconsider; recovery seeding, deferred admission and failed-mark write errors are
// handled without stranding a valid heavier branch or continuing on a non-durable mark.

#include "util/csm_setup.h"

#include <boost/test/unit_test.hpp>

using specie::test::CsmHarness;
using specie::test::CsmHeader;

namespace {
bool Failed(const ::CBlockIndex* pi) {
  return (pi->nStatus & BLOCK_FAILED_VALID) != 0;
}

bool InCandidates(CsmHarness& h, const uint256& hash) {
  for (const auto& c : h.csm->DebugCandidateHashes())
    if (c == hash)
      return true;
  return false;
}
}

BOOST_AUTO_TEST_SUITE(csm_candidate)

BOOST_AUTO_TEST_CASE(candidates_repopulate_excluding_invalidated) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a1);

  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 11, h.powbits));
  auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1300, 12, h.powbits));
  auto* b3 = h.Accept(CsmHeader(b2->GetBlockHash(), h.base_time + 1900, 13, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b3);

  BOOST_REQUIRE(h.csm->InvalidateBlock(b3->GetBlockHash()));
  BOOST_CHECK(h.Tip() != b3);
  BOOST_CHECK(h.Tip() == b2);
  const auto cands = h.csm->DebugCandidateHashes();
  BOOST_CHECK(!cands.empty());
  for (const auto& c : cands)
    BOOST_CHECK(c != b3->GetBlockHash());
  BOOST_CHECK(!Failed(b2));
}

BOOST_AUTO_TEST_CASE(ancestor_failed_propagation) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* a3 = h.Accept(CsmHeader(a2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a3);

  BOOST_REQUIRE(h.csm->InvalidateBlock(a1->GetBlockHash()));
  BOOST_CHECK(Failed(a1));
  BOOST_CHECK(Failed(a2));
  BOOST_CHECK(Failed(a3));

  BOOST_CHECK(!InCandidates(h, a1->GetBlockHash()));
  BOOST_CHECK(!InCandidates(h, a2->GetBlockHash()));
  BOOST_CHECK(!InCandidates(h, a3->GetBlockHash()));

  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 0);
  BOOST_CHECK(h.Tip() == h.Lookup(h.genesis_hash));
}

BOOST_AUTO_TEST_CASE(parent_readded_after_child_invalidation) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a2);

  BOOST_REQUIRE(h.csm->InvalidateBlock(a2->GetBlockHash()));
  BOOST_CHECK(h.Tip() == a1);
  BOOST_CHECK(!Failed(a1));
  BOOST_CHECK(h.Tip()->IsValid(BLOCK_VALID_TREE));
}

BOOST_AUTO_TEST_CASE(competing_fork_activates_after_main_invalidation) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* a3 = h.Accept(CsmHeader(a2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 660, 11, h.powbits));
  auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1260, 12, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a3);

  BOOST_REQUIRE(h.csm->InvalidateBlock(a1->GetBlockHash()));
  BOOST_CHECK(InCandidates(h, b2->GetBlockHash()));

  BOOST_CHECK_MESSAGE(
      h.Tip() != b2,
      "InvalidateBlock must not adopt the competing fork by itself -- weld 2 is the best candidate but the "
      "tip may only move when ActivateBestChain runs");

  h.Activate();
  BOOST_CHECK(h.Tip() == b2);
}

BOOST_AUTO_TEST_CASE(reject_descendant_of_failed) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a1);

  BOOST_REQUIRE(h.csm->InvalidateBlock(a1->GetBlockHash()));

  specie::validation::ValidationState st;
  ::CBlockHeader a2 = CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits);
  ::CBlockIndex* pa2 = h.csm->AcceptBlockHeader(a2, st);
  BOOST_CHECK(pa2 == nullptr);
  BOOST_CHECK(st.IsInvalid());
  BOOST_CHECK_EQUAL(st.GetRejectReason(), "bad-prevblk");
  BOOST_CHECK(h.Lookup(a2.GetHash()) == nullptr);
}

BOOST_AUTO_TEST_CASE(invalidate_genesis_refused) {
  CsmHarness h;
  BOOST_CHECK(!h.csm->InvalidateBlock(h.genesis_hash));
  BOOST_CHECK(h.Tip() == h.Lookup(h.genesis_hash));
  BOOST_CHECK(!Failed(h.Lookup(h.genesis_hash)));
}

BOOST_AUTO_TEST_CASE(invalidate_unknown_refused) {
  CsmHarness h;
  h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  uint256 fake;
  std::memset(fake.begin(), 0x12, 32);
  BOOST_CHECK(!h.csm->InvalidateBlock(fake));
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 1);
}

BOOST_AUTO_TEST_CASE(invalidate_off_chain_fork) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a2);
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 11, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a2);

  BOOST_REQUIRE(h.csm->InvalidateBlock(b1->GetBlockHash()));
  BOOST_CHECK(h.Tip() == a2);
  BOOST_CHECK(Failed(b1));
  BOOST_CHECK(!Failed(a1) && !Failed(a2));
}

BOOST_AUTO_TEST_CASE(invalidate_multi_fork_best_valid_wins) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* a3 = h.Accept(CsmHeader(a2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  auto* a4 = h.Accept(CsmHeader(a3->GetBlockHash(), h.base_time + 2400, 4, h.powbits));
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 11, h.powbits));
  auto* c1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 800, 21, h.powbits));
  auto* c2 = h.Accept(CsmHeader(c1->GetBlockHash(), h.base_time + 1400, 22, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a4);

  BOOST_REQUIRE(h.csm->InvalidateBlock(a1->GetBlockHash()));
  h.Activate();
  BOOST_CHECK(h.Tip() == c2);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 2);
  BOOST_CHECK(!Failed(b1));
}

BOOST_AUTO_TEST_CASE(reconsider_restores_invalidated_chain) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* a3 = h.Accept(CsmHeader(a2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a3);

  BOOST_REQUIRE(h.csm->InvalidateBlock(a2->GetBlockHash()));
  BOOST_CHECK(Failed(a2) && Failed(a3));
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 1);

  BOOST_REQUIRE(h.csm->ReconsiderBlock(a2->GetBlockHash()));
  BOOST_CHECK(!Failed(a2));
  BOOST_CHECK(!Failed(a3));
  BOOST_CHECK(InCandidates(h, a3->GetBlockHash()));

  BOOST_CHECK_MESSAGE(
      h.Tip() == a1 && h.Tip()->nHeight == 1,
      "ReconsiderBlock must not re-activate: the tip stays A1 until ActivateBestChain runs, even though "
      "is now an eligible candidate carrying more work");

  h.Activate();
  BOOST_CHECK(h.Tip() == a3);
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 3);
}

BOOST_AUTO_TEST_CASE(reconsider_descendant_clears_failed_ancestors) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* a3 = h.Accept(CsmHeader(a2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a3);

  BOOST_REQUIRE(h.csm->InvalidateBlock(a1->GetBlockHash()));
  BOOST_CHECK(Failed(a1) && Failed(a2) && Failed(a3));
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 0);

  BOOST_REQUIRE(h.csm->ReconsiderBlock(a3->GetBlockHash()));
  BOOST_CHECK_MESSAGE(!Failed(a1), "ancestor a1 must be un-failed when reconsidering its descendant a3");
  BOOST_CHECK_MESSAGE(!Failed(a2), "ancestor a2 must be un-failed when reconsidering its descendant a3");
  BOOST_CHECK(!Failed(a3));

  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == a3 && h.Tip()->nHeight == 3,
                      "chain restores to a3 only if the ancestor-clear let a1->a2->a3 reconnect");
}

BOOST_AUTO_TEST_CASE(reconsider_unknown_and_noop) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a1);

  uint256 fake;
  std::memset(fake.begin(), 0x34, 32);
  BOOST_CHECK(!h.csm->ReconsiderBlock(fake));

  BOOST_CHECK(h.csm->ReconsiderBlock(a1->GetBlockHash()));
  BOOST_CHECK(!Failed(a1));
  BOOST_CHECK(h.Tip() == a1);
}

BOOST_AUTO_TEST_CASE(active_tip_candidates_container) {
  using specie::chainstate::ActiveTipCandidates;
  ::CBlockIndex a, b, c;
  a.nChainWork = arith_uint256(10);
  a.nSequenceId = 1;
  b.nChainWork = arith_uint256(20);
  b.nSequenceId = 2;
  c.nChainWork = arith_uint256(30);
  c.nSequenceId = 3;

  ActiveTipCandidates s;
  BOOST_CHECK(s.Empty());
  s.Add(&a);
  s.Add(&b);
  s.Add(&c);
  BOOST_CHECK_EQUAL(s.Size(), 3u);

  s.Add(&b);
  BOOST_CHECK_EQUAL(s.Size(), 3u);

  BOOST_CHECK(*s.All().begin() == &a);
  BOOST_CHECK(*s.All().rbegin() == &c);

  ::CBlockIndex other;
  other.nChainWork = arith_uint256(99);
  other.nSequenceId = 9;
  s.Remove(&other);
  BOOST_CHECK_EQUAL(s.Size(), 3u);

  s.Remove(&b);
  BOOST_CHECK_EQUAL(s.Size(), 2u);

  s.Add(&b);
  s.RemoveWorseThan(&b);
  BOOST_CHECK_EQUAL(s.Size(), 2u);
  BOOST_CHECK(*s.All().begin() == &b);

  s.Clear();
  BOOST_CHECK(s.Empty());
}

BOOST_AUTO_TEST_CASE(genesis_enters_candidates_with_a_final_sequence_id) {
  CsmHarness h;
  const ::CBlockIndex* g = h.csm->LookupBlockIndex(h.genesis_hash);
  BOOST_REQUIRE(g);
  BOOST_CHECK_MESSAGE(
      g->nSequenceId != SEQ_ID_INIT_FROM_DISK,
      "genesis must be stamped a final nSequenceId at Initialize (via AddTipCandidate), not left at the "
      "SEQ_ID_INIT_FROM_DISK sentinel that a later re-add would mutate while genesis is already in the set");
  const int32_t id0 = g->nSequenceId;
  const size_t n0 = h.csm->DebugCandidateCount();
  BOOST_REQUIRE_EQUAL(n0, size_t{1});

  h.csm->SetCoverageGate([](const ::CBlockIndex&) { return true; });
  h.csm->ReconsiderCoverage();

  BOOST_CHECK_MESSAGE(
      g->nSequenceId == id0,
      "a coverage re-run must NOT re-stamp genesis's nSequenceId — that mutates a live comparator key of an "
      "element already in the candidate set (got "
          << g->nSequenceId << ", was " << id0 << ")");
  BOOST_CHECK_MESSAGE(h.csm->DebugCandidateCount() == n0, "the re-run must not duplicate genesis in the candidate set");
}

BOOST_AUTO_TEST_CASE(recovery_seeds_a_heavier_valid_branch_with_a_failed_child) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  auto* a3 = h.Accept(CsmHeader(a2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a3);

  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 11, h.powbits));
  auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1300, 12, h.powbits));
  auto* b3 = h.Accept(CsmHeader(b2->GetBlockHash(), h.base_time + 1900, 13, h.powbits));
  auto* b4 = h.Accept(CsmHeader(b3->GetBlockHash(), h.base_time + 2500, 14, h.powbits));
  auto* b5 = h.Accept(CsmHeader(b4->GetBlockHash(), h.base_time + 3100, 15, h.powbits));
  auto* x = h.Accept(CsmHeader(b5->GetBlockHash(), h.base_time + 3700, 16, h.powbits));
  BOOST_REQUIRE(h.csm->InvalidateBlock(x->GetBlockHash()));
  BOOST_REQUIRE(Failed(x));
  BOOST_REQUIRE(!Failed(b5));
  BOOST_REQUIRE(h.Tip() == a3);

  h.csm->SeedCandidatesAfterRecovery();
  BOOST_CHECK_MESSAGE(
      InCandidates(h, b5->GetBlockHash()),
      "the heavier valid B5 (whose only child X is FAILED) must be seeded — not hidden by the failed edge");
  h.csm->ActivateBestChain();
  BOOST_CHECK_MESSAGE(
      h.Tip() == b5,
      "startup activation re-adopts the heavier valid branch; without the fix it strands on positional gate");
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 5);
}

BOOST_AUTO_TEST_CASE(admission_defer_retains_candidate_and_connects_after_recovery) {
  using V = specie::chainstate::AdmissionVerdict;
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_REQUIRE_EQUAL(h.Tip()->nHeight, 2);

  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 660, 11, h.powbits));
  auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1260, 12, h.powbits));
  auto* b3 = h.Accept(CsmHeader(b2->GetBlockHash(), h.base_time + 1860, 13, h.powbits));
  const uint256 b3_hash = b3->GetBlockHash();
  BOOST_REQUIRE(InCandidates(h, b3_hash));

  h.commit_sink.admission_verdict[b3_hash] = V::DEFER;
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == a2, "a DEFER'd heavier branch must not be selected — tip stays on A2");
  BOOST_CHECK_MESSAGE(InCandidates(h, b3_hash),
                      "the DEFER'd candidate MUST be RETAINED in the set (retain-and-skip), not permanently removed");

  h.commit_sink.admission_verdict.erase(b3_hash);
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == b3,
      "after recovery a plain re-activation MUST connect the retained heavier branch — no resubmission needed");
  BOOST_CHECK_EQUAL(h.Tip()->nHeight, 3);
}

BOOST_AUTO_TEST_CASE(automatic_invalidation_under_failed_mark_write_stops_activation) {
  CsmHarness h;
  specie::test::RecordingSignalSink sig;
  h.SetSignalSink(&sig);

  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 21, h.powbits));
  auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1200, 22, h.powbits));
  auto* c1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 660, 31, h.powbits));
  BOOST_REQUIRE(b1 && b2 && c1);
  const uint256 c1_hash = c1->GetBlockHash();

  h.commit_sink.reject_at_connect.insert(b1->GetBlockHash());
  h.commit_sink.fail_invalid_persist = true;

  h.Activate();

  BOOST_CHECK_MESSAGE(
      h.Tip()->GetBlockHash() == h.genesis_hash,
      "a failed automatic FAILED-mark write must stop activation — tip must not advance to the next-best branch");
  for (const auto& ch : sig.connected_hashes)
    BOOST_CHECK_MESSAGE(
        ch != c1_hash,
        "NO subsequent connect after the failed automatic invalidation — C1 must not have been connected");
  BOOST_CHECK_MESSAGE(sig.disconnected.empty(), "no subsequent disconnect either");

  h.commit_sink.fail_invalid_persist = false;
  BOOST_CHECK(h.csm->HadFatalError());
  BOOST_CHECK_MESSAGE(!h.csm->ActivateBestChain(),
                      "once a failed FAILED-mark write latches fatal, subsequent activation stays refused");
  BOOST_CHECK_MESSAGE(h.Tip()->GetBlockHash() == h.genesis_hash, "tip stays at genesis after the fatal latch");

  CsmHarness h_ok;
  auto* ob1 = h_ok.Accept(CsmHeader(h_ok.genesis_hash, h_ok.base_time + 600, 21, h_ok.powbits));
  auto* ob2 = h_ok.Accept(CsmHeader(ob1->GetBlockHash(), h_ok.base_time + 1200, 22, h_ok.powbits));
  auto* oc1 = h_ok.Accept(CsmHeader(h_ok.genesis_hash, h_ok.base_time + 660, 31, h_ok.powbits));
  BOOST_REQUIRE(ob1 && ob2 && oc1);
  h_ok.commit_sink.reject_at_connect.insert(ob1->GetBlockHash());
  BOOST_CHECK(h_ok.csm->ActivateBestChain());
  BOOST_CHECK_MESSAGE(h_ok.Tip()->GetBlockHash() == oc1->GetBlockHash(),
                      "with a healthy persist the automatic path retries and connects the next-best C1");
}

BOOST_AUTO_TEST_CASE(a_block_worse_than_the_tip_is_not_admitted_as_a_candidate) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  auto* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a2);
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 11, h.powbits));
  BOOST_REQUIRE(b1);
  BOOST_CHECK_MESSAGE(!InCandidates(h, b1->GetBlockHash()), "a lighter fork block is never a tip candidate");
  auto* c2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 1300, 21, h.powbits));
  BOOST_REQUIRE(c2);
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == a2, "an equal-work block seen after the tip does not displace it");
}

BOOST_AUTO_TEST_CASE(condemning_a_candidate_leaf_removes_it_from_the_candidate_set) {
  CsmHarness h;
  auto* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a1);
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 11, h.powbits));
  auto* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1300, 12, h.powbits));
  BOOST_REQUIRE(InCandidates(h, b2->GetBlockHash()));

  BOOST_REQUIRE(h.csm->MarkHeaderFailedOnStructuralReject(b2->GetBlockHash()));
  BOOST_CHECK(Failed(b2));
  BOOST_CHECK_MESSAGE(!InCandidates(h, b2->GetBlockHash()), "the condemned leaf leaves the candidate set");
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == a1, "the condemned heavier leaf is not activated");
}

BOOST_AUTO_TEST_CASE(best_invalid_keeps_the_heaviest_and_is_cleared_by_reconsider) {
  CsmHarness h;
  auto* a3 = h.BuildBranch(h.genesis_hash, h.base_time, 3, 10);
  auto* a1 = a3->pprev->pprev;
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a3);
  auto* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 700, 40, h.powbits));
  BOOST_REQUIRE(b1);

  BOOST_REQUIRE(h.csm->InvalidateBlock(a1->GetBlockHash()));
  BOOST_CHECK_MESSAGE(h.csm->GetBestInvalid() == a3, "the best invalid block is the heaviest failed descendant");
  h.Activate();
  BOOST_REQUIRE(h.Tip() == b1);

  auto* c1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 800, 50, h.powbits));
  BOOST_REQUIRE(c1);
  BOOST_REQUIRE(h.csm->InvalidateBlock(c1->GetBlockHash()));
  BOOST_CHECK_MESSAGE(h.csm->GetBestInvalid() == a3, "a lighter invalid block does not replace the heavier one");

  BOOST_REQUIRE(h.csm->ReconsiderBlock(a1->GetBlockHash()));
  BOOST_CHECK_MESSAGE(h.csm->GetBestInvalid() == nullptr, "reconsidering the best invalid chain clears the record");
}

BOOST_AUTO_TEST_SUITE_END()
