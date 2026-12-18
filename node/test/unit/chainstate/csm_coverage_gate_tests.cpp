// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// csm_coverage_gate_tests: rule:aggproof coverage must withhold a block, never condemn it.
// A block that no aggregate proof covers yet is unavailable, not invalid. The coverage gate enforces
// this at candidate admission, but coverage can also be lost between admission and activation.
// ConnectTip therefore stops with ABORT_UNCOVERED instead of reporting the block as invalid. Marking
// it invalid would flag the block and its whole descendant subtree BLOCK_FAILED_VALID, durably,
// destroying a valid chain that a later proof could rescue.
// The tests check that an uncovered block is not admitted as a candidate, is withheld and left
// unmarked, that a mid-reorg or mid-extension coverage loss keeps the covered tip, that a branch over
// an uncovered interior ancestor is dropped before any tip move, that uncovered interior ancestors
// with bodies do not trip CheckBlockIndex, and that the block connects once coverage returns.

#include "util/csm_setup.h"

#include <boost/test/unit_test.hpp>

using specie::test::CsmHarness;
using specie::test::CsmHeader;

BOOST_AUTO_TEST_SUITE(csm_coverage_gate)

BOOST_AUTO_TEST_CASE(uncovered_block_at_connect_is_withheld_not_condemned) {
  CsmHarness h;

  bool covered = true;
  h.csm->SetCoverageGate([&covered](const ::CBlockIndex&) { return covered; });

  ::CBlockIndex* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  BOOST_REQUIRE_MESSAGE(b1 != nullptr, "the block is accepted + admitted while covered");

  covered = false;
  h.Activate();

  BOOST_CHECK_MESSAGE(h.Tip() != b1, "an uncovered block is WITHHELD from the tip — the k-deferred HALT");
  BOOST_CHECK_MESSAGE(!(b1->nStatus & BLOCK_FAILED_VALID),
                      "withholding must NOT mark the block BLOCK_FAILED_VALID — it is unavailable, "
                      "not invalid, and a later proof must still be able to rescue it");

  covered = true;
  h.csm->ReconsiderCoverage();
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == b1, "once coverage arrives the withheld block CONNECTS (it was never condemned)");
}

BOOST_AUTO_TEST_CASE(mid_reorg_coverage_abort_does_not_strand_below_oldtip) {
  CsmHarness h;

  std::set<const ::CBlockIndex*> bset;
  bool b_covered = true;
  h.csm->SetCoverageGate([&](const ::CBlockIndex& idx) { return bset.count(&idx) ? b_covered : true; });

  ::CBlockIndex* a_tip = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() == a_tip, "the node settles on the covered branch A (tip = A2)");

  ::CBlockIndex* b_tip = h.BuildBranch(h.genesis_hash, h.base_time + 100, 4, 20);
  for (const ::CBlockIndex* p = b_tip; p && p->GetBlockHash() != h.genesis_hash; p = p->pprev)
    bset.insert(p);
  BOOST_REQUIRE(b_tip->nChainWork > a_tip->nChainWork);

  b_covered = false;
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == a_tip,
      "a since-uncovered heavier branch must NOT strand the tip below the valid covered oldTip — got tip @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1) << ", expected A2 @ " << (int)a_tip->nHeight);

  b_covered = true;
  h.csm->ReconsiderCoverage();
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == b_tip,
                      "once coverage returns the heavier branch B is re-admitted and connects (tip = B4)");
}

BOOST_AUTO_TEST_CASE(covered_candidate_over_an_uncovered_interior_ancestor_does_not_strand_or_abort) {
  CsmHarness h;

  const ::CBlockIndex* uncovered_r = nullptr;
  h.csm->SetCoverageGate([&uncovered_r](const ::CBlockIndex& idx) { return &idx != uncovered_r; });

  ::CBlockIndex* a_tip = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a_tip);

  ::CBlockIndex* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 100, 20, h.powbits));
  ::CBlockIndex* r = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 200, 21, h.powbits));
  uncovered_r = r;
  ::CBlockIndex* b3 = h.Accept(CsmHeader(r->GetBlockHash(), h.base_time + 300, 22, h.powbits));
  ::CBlockIndex* b4 = h.Accept(CsmHeader(b3->GetBlockHash(), h.base_time + 400, 23, h.powbits));
  BOOST_REQUIRE(b4->nChainWork > a_tip->nChainWork);

  specie::test::RecordingSignalSink sig;
  h.SetSignalSink(&sig);
  h.Activate();
  BOOST_CHECK_MESSAGE(sig.disconnected.empty() && sig.connected.empty(),
                      "the selection walk drops the branch over the uncovered ancestor before any tip move");
  h.SetSignalSink(nullptr);
  BOOST_CHECK_MESSAGE(h.Tip() == a_tip,
                      "a covered candidate over an uncovered INTERIOR ancestor must not strand the tip — got @ "
                          << (h.Tip() ? (int)h.Tip()->nHeight : -1) << ", expected A2 @ " << (int)a_tip->nHeight);

  uncovered_r = nullptr;
  h.csm->ReconsiderCoverage();
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == b4, "once the interior ancestor R is covered, B connects (tip = B4)");
}

BOOST_AUTO_TEST_CASE(uncovered_interior_ancestor_with_bodies_does_not_abort_checkblockindex) {
  CsmHarness h;

  const ::CBlockIndex* uncovered_r = nullptr;
  h.csm->SetCoverageGate([&uncovered_r](const ::CBlockIndex& idx) { return &idx != uncovered_r; });

  const auto give_body = [&](::CBlockIndex* p) { h.csm->ReceivedBlockTransactions(p, 1); };
  give_body(const_cast<::CBlockIndex*>(h.Lookup(h.genesis_hash)));

  ::CBlockIndex* a1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 10, 10, h.powbits));
  ::CBlockIndex* a2 = h.Accept(CsmHeader(a1->GetBlockHash(), h.base_time + 20, 11, h.powbits));
  give_body(a1);
  give_body(a2);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a2);

  ::CBlockIndex* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 100, 20, h.powbits));
  ::CBlockIndex* r = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 200, 21, h.powbits));
  ::CBlockIndex* b3 = h.Accept(CsmHeader(r->GetBlockHash(), h.base_time + 300, 22, h.powbits));
  ::CBlockIndex* b4 = h.Accept(CsmHeader(b3->GetBlockHash(), h.base_time + 400, 23, h.powbits));
  give_body(b1);
  give_body(r);
  give_body(b3);
  give_body(b4);
  BOOST_REQUIRE(b4->nChainWork > a2->nChainWork);
  BOOST_REQUIRE_MESSAGE(r->HaveNumChainTxs() && b3->HaveNumChainTxs(),
                        "precondition: the re-park's would-be parents (R, B3) carry chain-tx counts");

  uncovered_r = r;
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == a2,
                      "a covered candidate over a BODIED uncovered interior ancestor keeps the covered tip WITHOUT a "
                      "count-bearing re-park (the old re-park SIGABRTs CheckBlockIndex here)");

  uncovered_r = nullptr;
  h.csm->ReconsiderCoverage();
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == b4,
                      "once R is covered the heavier B connects — re-admission needs no m_blocks_unlinked");
}

BOOST_AUTO_TEST_CASE(mid_reorg_coverage_flip_between_select_and_connect_reconnects_the_old_tip) {
  CsmHarness h;

  ::CBlockIndex* a_tip = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);

  const uint256 a2h = a_tip->GetBlockHash();
  std::set<const ::CBlockIndex*> bset;
  specie::chainstate::ChainstateManager* csm = h.csm.get();
  h.csm->SetCoverageGate([csm, a2h, &bset](const ::CBlockIndex& idx) {
    if (!bset.count(&idx))
      return true;
    const ::CBlockIndex* t = csm->GetTip();
    return t && t->GetBlockHash() == a2h;
  });

  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() == a_tip, "the node settles on the honest covered branch A (tip = A2)");

  ::CBlockIndex* b_tip = h.BuildBranch(h.genesis_hash, h.base_time + 100, 4, 20);
  for (const ::CBlockIndex* p = b_tip; p && p->GetBlockHash() != h.genesis_hash; p = p->pprev)
    bset.insert(p);
  BOOST_REQUIRE(b_tip->nChainWork > a_tip->nChainWork);

  h.Activate();

  BOOST_CHECK_MESSAGE(
      h.Tip() == a_tip,
      "a coverage flip between select and connect, AFTER the disconnect, must reconnect the honest tip — not "
      "strand on the fork prefix; got tip @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1) << ", expected A2 @ " << (int)a_tip->nHeight);

  bset.clear();
  h.csm->ReconsiderCoverage();
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == b_tip,
      "once coverage is stable the heavier B is adopted — the mid-reorg abort never condemned it (tip = B4)");
}

BOOST_AUTO_TEST_CASE(linear_extension_coverage_flip_between_select_and_connect_halts_at_the_covered_prefix) {
  CsmHarness h;

  ::CBlockIndex* a_tip = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() == a_tip, "settles on the honest covered tip A2");
  const int N = a_tip->nHeight;

  const ::CBlockIndex* c2 = nullptr;
  specie::chainstate::ChainstateManager* csm = h.csm.get();
  h.csm->SetCoverageGate([csm, &c2, N](const ::CBlockIndex& idx) {
    if (&idx != c2)
      return true;
    const ::CBlockIndex* t = csm->GetTip();
    return t && t->nHeight <= N;
  });

  ::CBlockIndex* c_tip = h.BuildBranch(a_tip->GetBlockHash(), a_tip->GetBlockTime(), 2, 20);
  ::CBlockIndex* c1 = c_tip->pprev;
  c2 = c_tip;
  BOOST_REQUIRE(c_tip->nChainWork > a_tip->nChainWork);

  h.Activate();

  BOOST_CHECK_MESSAGE(
      h.Tip() == c1,
      "a coverage flip between select and connect on a SIMPLE EXTENSION halts at the connected covered prefix "
      "C1 — not the uncovered leaf C2, and not unwound back to A2; got tip @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1) << ", expected C1 @ " << (c1 ? (int)c1->nHeight : -1));
  BOOST_CHECK_MESSAGE(
      !(c2->nStatus & BLOCK_FAILED_VALID),
      "the withheld leaf C2 is NOT condemned — it is unavailable, not invalid; a later proof must rescue it");

  c2 = nullptr;
  h.csm->ReconsiderCoverage();
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == c_tip,
                      "once coverage returns the withheld extension is adopted — tip = C2 @ " << (int)c_tip->nHeight);
}

BOOST_AUTO_TEST_CASE(a_stalled_leaf_is_re_admitted_on_a_plain_activation_when_coverage_returns) {
  CsmHarness h;

  ::CBlockIndex* a_tip = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);

  const uint256 a2h = a_tip->GetBlockHash();
  std::set<const ::CBlockIndex*> bset;
  bool b_stable_covered = false;
  specie::chainstate::ChainstateManager* csm = h.csm.get();
  h.csm->SetCoverageGate([csm, a2h, &bset, &b_stable_covered](const ::CBlockIndex& idx) {
    if (!bset.count(&idx))
      return true;
    if (b_stable_covered)
      return true;
    const ::CBlockIndex* t = csm->GetTip();
    return t && t->GetBlockHash() == a2h;
  });

  h.Activate();
  BOOST_REQUIRE(h.Tip() == a_tip);

  ::CBlockIndex* b_tip = h.BuildBranch(h.genesis_hash, h.base_time + 100, 4, 20);
  for (const ::CBlockIndex* p = b_tip; p && p->GetBlockHash() != h.genesis_hash; p = p->pprev)
    bset.insert(p);
  BOOST_REQUIRE(b_tip->nChainWork > a_tip->nChainWork);

  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() == a_tip, "the stall reconnects the honest tip");

  b_stable_covered = true;
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == b_tip,
      "a stalled leaf must be re-admitted on a plain activation once coverage returns (no ReconsiderCoverage "
      "needed) — got tip @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1) << ", expected B4 @ " << (int)b_tip->nHeight);
}

BOOST_AUTO_TEST_CASE(an_uncovered_block_is_not_admitted_as_a_candidate) {
  CsmHarness h;
  bool covered = false;
  h.csm->SetCoverageGate([&covered](const ::CBlockIndex&) { return covered; });
  ::CBlockIndex* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  BOOST_REQUIRE(b1);
  bool listed = false;
  for (const auto& c : h.csm->DebugCandidateHashes())
    listed = listed || c == b1->GetBlockHash();
  BOOST_CHECK_MESSAGE(!listed, "admission refuses an uncovered block");
  covered = true;
  h.csm->ReconsiderCoverage();
  listed = false;
  for (const auto& c : h.csm->DebugCandidateHashes())
    listed = listed || c == b1->GetBlockHash();
  BOOST_CHECK_MESSAGE(listed, "a coverage re-run admits it once covered");
}

BOOST_AUTO_TEST_CASE(reconsider_coverage_skips_historical_blocks_below_tip) {
  CsmHarness h;
  ::CBlockIndex* tip = h.BuildBranch(h.genesis_hash, h.base_time, 15, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == tip);

  bool allow_new = false;
  int gate_calls = 0;
  h.csm->SetCoverageGate([&](const ::CBlockIndex&) {
    ++gate_calls;
    return allow_new;
  });

  // With nothing pending coverage, ReconsiderCoverage must not scan historical blocks below tip.
  h.csm->ReconsiderCoverage();
  BOOST_CHECK_EQUAL(gate_calls, 0);

  // Add one uncovered extension block; it enters the pending set with a single gate check.
  ::CBlockIndex* next = h.Accept(CsmHeader(tip->GetBlockHash(), tip->GetBlockTime() + 600, 99, h.powbits));
  BOOST_REQUIRE(next);
  BOOST_CHECK_EQUAL(gate_calls, 1);
  h.Activate();
  BOOST_CHECK(h.Tip() == tip);

  // Once covered, ReconsiderCoverage checks only the pending block, not the 15 below tip.
  allow_new = true;
  gate_calls = 0;
  h.csm->ReconsiderCoverage();
  BOOST_CHECK_EQUAL(gate_calls, 1);
  h.Activate();
  BOOST_CHECK(h.Tip() == next);
}

BOOST_AUTO_TEST_CASE(mid_reorg_total_verifier_outage_still_reconnects_latched_old_tip) {
  CsmHarness h;

  std::set<const ::CBlockIndex*> aset;
  bool track_a_calls = false;
  int gate_calls_on_a = 0;
  bool outage_armed = false;
  const ::CBlockIndex* a_tip = nullptr;
  specie::chainstate::ChainstateManager* csm = h.csm.get();

  h.csm->SetCoverageGate([&](const ::CBlockIndex& idx) {
    if (track_a_calls && aset.count(&idx))
      ++gate_calls_on_a;
    // Once armed, simulate a total verifier outage as soon as the reorg unwinds off a_tip:
    // every live gate query (for both A and B) returns false.
    if (outage_armed && csm->GetTip() != a_tip)
      return false;
    return true;
  });

  a_tip = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  for (const ::CBlockIndex* p = a_tip; p && p->GetBlockHash() != h.genesis_hash; p = p->pprev)
    aset.insert(p);
  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() == a_tip, "branch A connects while covered");

  ::CBlockIndex* b_tip = h.BuildBranch(h.genesis_hash, h.base_time + 100, 4, 20);
  BOOST_REQUIRE(b_tip->nChainWork > a_tip->nChainWork);

  track_a_calls = true;
  outage_armed = true;
  h.Activate();

  BOOST_CHECK_MESSAGE(
      h.Tip() == a_tip,
      "coverage latched at connect must reconnect the prior tip even when the live gate fails for every block; got @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1) << ", expected A2 @ " << (int)a_tip->nHeight);
  BOOST_CHECK_EQUAL(gate_calls_on_a, 0);

  outage_armed = false;
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == b_tip, "once the outage clears a plain activation adopts the heavier branch B");
}

BOOST_AUTO_TEST_CASE(recovery_relatches_active_chain_against_mid_reorg_outage) {
  CsmHarness h;

  ::CBlockIndex* a_tip = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a_tip);

  // Simulate post-restart re-seeding: SeedCandidatesAfterRecovery clears and rebuilds latches
  // from the active chain.
  {
    LOCK(::cs_main);
    h.csm->SeedCandidatesAfterRecovery();
  }

  bool outage_armed = false;
  specie::chainstate::ChainstateManager* csm = h.csm.get();
  h.csm->SetCoverageGate([&](const ::CBlockIndex&) {
    if (outage_armed && csm->GetTip() != a_tip)
      return false;
    return true;
  });

  ::CBlockIndex* b_tip = h.BuildBranch(h.genesis_hash, h.base_time + 100, 4, 20);
  BOOST_REQUIRE(b_tip->nChainWork > a_tip->nChainWork);

  outage_armed = true;
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == a_tip,
                      "recovered active chain stays latched so a post-restart mid-reorg outage reconnects A2");

  outage_armed = false;
  h.Activate();
  BOOST_CHECK(h.Tip() == b_tip);
}

BOOST_AUTO_TEST_SUITE_END()
