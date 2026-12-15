// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Fork-choice safety when a candidate block's stored body does not reproduce its header roots
// (a body mismatch at connect time).
// Header-first sync can store a valid-PoW block whose execRoot, ringRoot or baseFee are wrong. Such
// a block is not condemned, since the local body may be torn, but it must be dropped from
// candidate selection. Otherwise it stays the heaviest candidate, the honest tip is disconnected
// toward it, and the tip strands below the honest chain.
// The tests check that the honest tip is kept, that the leaf is parked and not marked failed, and
// that reconsiderblock rescues a healed block, with and without descendants.
// Every connect outcome that means 'cannot connect now' needs a matching selection treatment.

#include "util/csm_setup.h"

#include <boost/test/unit_test.hpp>

#include <set>

using specie::test::CsmHarness;
using specie::chainstate::IStateCommitSink;

namespace {

struct ScriptedMismatchSink : IStateCommitSink {
  const ::CBlockIndex* mismatch_at = nullptr;
  IStateCommitSink::Result OnConnect(::CBlockIndex& idx) override {
    return (&idx == mismatch_at) ? Result::BODY_MISMATCH : Result::COMMITTED;
  }
  IStateCommitSink::Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
};

struct HealableMismatchSink : IStateCommitSink {
  const ::CBlockIndex* mismatch_at = nullptr;
  bool heal = false;
  IStateCommitSink::Result OnConnect(::CBlockIndex& idx) override {
    return (&idx == mismatch_at && !heal) ? Result::BODY_MISMATCH : Result::COMMITTED;
  }
  IStateCommitSink::Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
};

const ::CBlockIndex* AtHeight(const ::CBlockIndex* tip, int height) {
  while (tip && tip->nHeight > height)
    tip = tip->pprev;
  return tip;
}

}

BOOST_AUTO_TEST_SUITE(csm_reconstruct_fail)

BOOST_AUTO_TEST_CASE(a_reconstruct_fail_leaf_does_not_strand_the_honest_tip) {
  ScriptedMismatchSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);

  ::CBlockIndex* a_tip = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() == a_tip, "the node settles on the honest branch A (tip = A2)");

  ::CBlockIndex* b_tip = h.BuildBranch(h.genesis_hash, h.base_time + 100, 5, 20);
  BOOST_REQUIRE(b_tip->nChainWork > a_tip->nChainWork);
  sink.mismatch_at = AtHeight(b_tip, 2);
  BOOST_REQUIRE(sink.mismatch_at && sink.mismatch_at->nHeight == 2);

  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == a_tip,
                      "an unconnectable heavier leaf must NOT strand the tip below the honest chain — got tip @ "
                          << (h.Tip() ? (int)h.Tip()->nHeight : -1) << ", expected A2 @ " << (int)a_tip->nHeight);
}

BOOST_AUTO_TEST_CASE(a_reconstruct_fail_leaf_is_parked_not_condemned) {
  ScriptedMismatchSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);

  ::CBlockIndex* a_tip = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a_tip);

  ::CBlockIndex* b_tip = h.BuildBranch(h.genesis_hash, h.base_time + 100, 5, 20);
  BOOST_REQUIRE(b_tip->nChainWork > a_tip->nChainWork);
  const ::CBlockIndex* b2 = AtHeight(b_tip, 2);
  sink.mismatch_at = b2;
  h.Activate();

  BOOST_REQUIRE_MESSAGE(h.Tip() == a_tip, "the honest tip is kept");
  BOOST_CHECK_MESSAGE(
      !(b2->nStatus & BLOCK_FAILED_VALID),
      "a BODY_MISMATCH leaf must be PARKED (recoverable), never BLOCK_FAILED_VALID — condemning a torn local "
      "body durably kills a possibly-valid block and bans the honest peer (the self-eclipse the ABORT_BODY_"
      "MISMATCH disposition prevents)");
  BOOST_CHECK_MESSAGE(!(b_tip->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)),
                      "and the subtree above the mismatch is not condemned either");
}

BOOST_AUTO_TEST_CASE(an_honest_extension_is_adopted_over_a_reconstruct_failed_leaf) {
  ScriptedMismatchSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);

  ::CBlockIndex* a2 = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a2);

  ::CBlockIndex* b_tip = h.BuildBranch(h.genesis_hash, h.base_time + 100, 5, 20);
  sink.mismatch_at = AtHeight(b_tip, 2);
  h.Activate();
  BOOST_REQUIRE(h.Tip() == a2);

  ::CBlockIndex* a4 = h.BuildBranch(a2->GetBlockHash(), h.base_time + 2000, 2, 30);
  BOOST_REQUIRE(a4->nHeight == 4 && a4->nChainWork < b_tip->nChainWork);
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == a4,
      "a lighter-than-the-leaf honest extension must be adopted — the reconstruct-failed leaf must not block it "
      "(got tip @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1) << ", expected A4 @ 4)");
}

BOOST_AUTO_TEST_CASE(reconsiderblock_rescues_a_reconstruct_failed_parked_block) {
  HealableMismatchSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);

  ::CBlockIndex* x_tip = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  ::CBlockIndex* x1 = x_tip->pprev;
  sink.mismatch_at = x_tip;
  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() == x1,
                        "X2 is parked reconstruct-failed; the tip settles at its connectable prefix X1 @ 1");

  sink.heal = true;
  BOOST_REQUIRE(h.csm->ReconsiderBlock(x_tip->GetBlockHash()));
  h.Activate();

  BOOST_CHECK_MESSAGE(
      h.Tip() == x_tip,
      "after re-fetch + reconsiderblock, the previously parked block is re-admitted and connects (tip at height 2) — "
      "reconsiderblock must NOT be a silent no-op for a reconstruct-failed block; got tip @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1));
}

BOOST_AUTO_TEST_CASE(probe_parked_middle_block_with_an_unconnected_descendant) {
  HealableMismatchSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);
  ::CBlockIndex* x3 = h.BuildBranch(h.genesis_hash, h.base_time, 3, 20);
  sink.mismatch_at = x3->pprev;
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == x3->pprev->pprev,
                      "tip settles at X1 @ 1; got @ " << (h.Tip() ? (int)h.Tip()->nHeight : -1));
}

BOOST_AUTO_TEST_CASE(reconsiderblock_on_the_parked_block_itself_rescues_the_three_block_chain) {
  HealableMismatchSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);

  ::CBlockIndex* x3 = h.BuildBranch(h.genesis_hash, h.base_time, 3, 20);
  ::CBlockIndex* x2 = x3->pprev;
  ::CBlockIndex* x1 = x2->pprev;
  sink.mismatch_at = x2;
  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() == x1,
                        "X2 parked, tip settles at X1 @ 1; got @ " << (h.Tip() ? (int)h.Tip()->nHeight : -1));

  h.csm->SetCheckBlockIndex(true);
  sink.heal = true;
  BOOST_REQUIRE(h.csm->ReconsiderBlock(x2->GetBlockHash()));
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == x3,
      "reconsidering the parked X2 itself re-admits it and the healed chain connects through to X3 @ 3; "
      "got @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1));
}

BOOST_AUTO_TEST_CASE(reconsiderblock_on_a_descendant_rescues_its_parked_ancestor) {
  HealableMismatchSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);

  ::CBlockIndex* x3 = h.BuildBranch(h.genesis_hash, h.base_time, 3, 20);
  ::CBlockIndex* x2 = x3->pprev;
  ::CBlockIndex* x1 = x2->pprev;
  sink.mismatch_at = x2;
  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() == x1,
                        "X2 is parked reconstruct-failed, so the tip settles at X1 @ 1; got @ "
                            << (h.Tip() ? (int)h.Tip()->nHeight : -1));
  BOOST_REQUIRE_MESSAGE(!(x2->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)),
                        "a BODY_MISMATCH parks without condemning: the parked block must carry no BLOCK_FAILED_*");

  sink.heal = true;
  BOOST_REQUIRE(h.csm->ReconsiderBlock(x3->GetBlockHash()));
  h.Activate();

  BOOST_CHECK_MESSAGE(h.Tip() == x3,
                      "reconsidering the DESCENDANT X3 must clear its parked ANCESTOR X2 from m_reconstruct_failed and "
                      "re-admit it, so the healed chain connects to X3 @ 3; got @ "
                          << (h.Tip() ? (int)h.Tip()->nHeight : -1));
}

BOOST_AUTO_TEST_CASE(reconsiderblock_on_a_still_torn_body_reparks_without_stalling) {
  HealableMismatchSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);

  ::CBlockIndex* x3 = h.BuildBranch(h.genesis_hash, h.base_time, 3, 40);
  ::CBlockIndex* x2 = x3->pprev;
  ::CBlockIndex* x1 = x2->pprev;
  sink.mismatch_at = x2;
  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() == x1, "X2 parked, tip at X1 @ 1; got @ " << (h.Tip() ? (int)h.Tip()->nHeight : -1));

  BOOST_REQUIRE_MESSAGE(h.csm->ReconsiderBlock(x2->GetBlockHash()),
                        "reconsiderblock reports success even when the body turns out to be still torn");
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == x1,
      "the still-torn X2 must RE-PARK and leave the tip at its connectable prefix X1 @ 1 -- not connect "
      "a torn block, and not strand the chain lower; got @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1));
  BOOST_CHECK_MESSAGE(!(x2->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)),
                      "a re-park still parks rather than condemns: the parked block must carry no BLOCK_FAILED_*");

  sink.heal = true;
  BOOST_REQUIRE(h.csm->ReconsiderBlock(x2->GetBlockHash()));
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == x3,
      "after the body heals, a SECOND reconsider connects through to X3 @ 3 -- the earlier failed attempt "
      "must not have poisoned the parked set; got @ "
          << (h.Tip() ? (int)h.Tip()->nHeight : -1));
}

namespace {
enum class Br { G, A, B, S };
struct Cell {
  const char* name;
  int len_a;
  int len_b;
  int park;
  int target;
  Br target_br;
  bool heal;
  int pre_h;
  Br pre_br;
  int post_h;
  Br post_br;
  const char* rule;
  int sib_from;
  int sib_len;
};
const Cell CELLS[] = {
    {"lin park2 no-reconsider", 0, 3, 2, 0, Br::B, false, 1, Br::B, 1, Br::B, "R1", 0, 0},
    {"lin park2 target=self heal", 0, 3, 2, 2, Br::B, true, 1, Br::B, 3, Br::B, "R2", 0, 0},
    {"lin park2 target=desc heal", 0, 3, 2, 3, Br::B, true, 1, Br::B, 3, Br::B, "rescue (the stall)", 0, 0},
    {"lin park2 target=anc  heal", 0, 3, 2, 1, Br::B, true, 1, Br::B, 3, Br::B, "rescue (ancestry walk)", 0, 0},
    {"lin park2 target=self torn", 0, 3, 2, 2, Br::B, false, 1, Br::B, 1, Br::B, "torn", 0, 0},
    {"lin park2 target=desc torn", 0, 3, 2, 3, Br::B, false, 1, Br::B, 1, Br::B, "torn", 0, 0},
    {"lin park3=leaf target=self heal", 0, 3, 3, 3, Br::B, true, 2, Br::B, 3, Br::B, "R2", 0, 0},
    {"lin park3=leaf target=self torn", 0, 3, 3, 3, Br::B, false, 2, Br::B, 2, Br::B, "torn", 0, 0},
    {"lin park1=first target=desc heal", 0, 3, 1, 3, Br::B, true, 0, Br::G, 3, Br::B, "R2", 0, 0},
    {"lin park1=first target=self torn", 0, 3, 1, 1, Br::B, false, 0, Br::G, 0, Br::G, "torn", 0, 0},
    {"fork parkB2 no-reconsider", 2, 5, 2, 0, Br::B, false, 2, Br::A, 2, Br::A, "R1", 0, 0},
    {"fork parkB2 target=desc heal", 2, 5, 2, 5, Br::B, true, 2, Br::A, 5, Br::B, "rescue (the stall, forked)", 0, 0},
    {"fork parkB2 target=self heal", 2, 5, 2, 2, Br::B, true, 2, Br::A, 5, Br::B, "R2", 0, 0},
    {"fork parkB2 target=anc  heal", 2, 5, 2, 1, Br::B, true, 2, Br::A, 5, Br::B, "rescue (ancestry walk)", 0, 0},
    {"fork parkB2 target=OTHER heal", 2, 5, 2, 2, Br::A, true, 2, Br::A, 2, Br::A, "no-op", 0, 0},
    {"fork parkB2 target=desc torn", 2, 5, 2, 5, Br::B, false, 2, Br::A, 2, Br::A, "torn", 0, 0},
    {"fork parkB4 target=desc heal", 2, 5, 4, 5, Br::B, true, 3, Br::B, 5, Br::B, "R2", 0, 0},
    {"fork parkB4 target=desc torn", 2, 5, 4, 5, Br::B, false, 3, Br::B, 3, Br::B, "torn", 0, 0},
    {"fork parkB5=leaf target=self heal", 2, 5, 5, 5, Br::B, true, 4, Br::B, 5, Br::B, "R2", 0, 0},
    {"fork parkB5=leaf target=self torn", 2, 5, 5, 5, Br::B, false, 4, Br::B, 4, Br::B, "torn", 0, 0},
    {"shared-anc target=short-fork heal", 0, 3, 1, 3, Br::B, true, 0, Br::G, 5, Br::S, "rescue (sibling fork)", 1, 4},
    {"shared-anc target=shared-anc heal", 0, 3, 1, 1, Br::B, true, 0, Br::G, 5, Br::S, "rescue (control)", 1, 4},
    {"shared-anc target=short-fork torn", 0, 3, 1, 3, Br::B, false, 0, Br::G, 0, Br::G, "torn", 1, 4},
    {"shared-anc lighter-sibling heal", 0, 3, 1, 3, Br::B, true, 0, Br::G, 3, Br::B, "rescue (heaviest wins)", 1, 1},
};
Br BranchOf(const ::CBlockIndex* tip,
            const ::CBlockIndex* a_mark,
            const ::CBlockIndex* b_mark,
            const ::CBlockIndex* s_mark) {
  if (!tip || tip->nHeight == 0)
    return Br::G;
  auto below = [tip](const ::CBlockIndex* m) {
    return m && tip->nHeight >= m->nHeight && AtHeight(tip, m->nHeight) == m;
  };
  if (below(s_mark))
    return Br::S;
  if (below(b_mark))
    return Br::B;
  if (below(a_mark))
    return Br::A;
  return Br::G;
}
const char* BrName(Br b) {
  return b == Br::A ? "A" : b == Br::B ? "B" : b == Br::S ? "S(sibling)" : "genesis";
}
}

BOOST_AUTO_TEST_CASE(the_park_times_reconsider_matrix_under_both_sweep_settings) {
  int ran = 0;
  for (const Cell& c : CELLS) {
    for (int sweep = 0; sweep < 2; ++sweep) {
      const std::string tag = std::string(c.name) + (sweep ? " [sweep on]" : " [sweep off]");
      BOOST_TEST_MESSAGE("cell: " << tag);
      HealableMismatchSink sink;
      CsmHarness h;
      h.csm->SetCommitSink(&sink);
      h.csm->SetCheckBlockIndex(sweep != 0);

      ::CBlockIndex* a_tip = c.len_a ? h.BuildBranch(h.genesis_hash, h.base_time, c.len_a, 10) : nullptr;
      ::CBlockIndex* b_tip = h.BuildBranch(h.genesis_hash, h.base_time + 100, c.len_b, 20);
      ::CBlockIndex* s_tip = nullptr;
      if (c.sib_from) {
        const ::CBlockIndex* at = AtHeight(b_tip, c.sib_from);
        BOOST_REQUIRE_MESSAGE(at, tag << ": B must reach the fork height " << c.sib_from);
        s_tip = h.BuildBranch(at->GetBlockHash(), at->nTime + 50, c.sib_len, 60);
        BOOST_REQUIRE_MESSAGE(s_tip, tag << ": the sibling fork must build");
      }
      const ::CBlockIndex* a_mark = a_tip ? AtHeight(a_tip, 1) : nullptr;
      const ::CBlockIndex* b_mark = AtHeight(b_tip, c.sib_from ? c.sib_from + 1 : 1);
      const ::CBlockIndex* s_mark = s_tip ? AtHeight(s_tip, c.sib_from + 1) : nullptr;

      sink.mismatch_at = AtHeight(b_tip, c.park);
      BOOST_REQUIRE_MESSAGE(sink.mismatch_at, tag << ": B must reach height " << c.park);
      h.Activate();

      BOOST_REQUIRE_MESSAGE(
          h.Tip() && h.Tip()->nHeight == c.pre_h && BranchOf(h.Tip(), a_mark, b_mark, s_mark) == c.pre_br,
          tag << ": the parked prefix says the tip is branch " << BrName(c.pre_br) << " @ " << c.pre_h
              << " while block " << c.park << " is parked; got branch "
              << BrName(BranchOf(h.Tip(), a_mark, b_mark, s_mark)) << " @ " << (h.Tip() ? h.Tip()->nHeight : -1));

      if (c.target != 0) {
        sink.heal = c.heal;
        const ::CBlockIndex* tgt = AtHeight(c.target_br == Br::A   ? a_tip
                                            : c.target_br == Br::S ? s_tip
                                                                   : b_tip,
                                            c.target);
        BOOST_REQUIRE_MESSAGE(tgt, tag << ": the target block must exist");
        BOOST_REQUIRE_MESSAGE(h.csm->ReconsiderBlock(tgt->GetBlockHash()),
                              tag << ": reconsiderblock must report success for a known block");
        h.Activate();
      }

      BOOST_CHECK_MESSAGE(h.Tip() && h.Tip()->nHeight == c.post_h &&
                              BranchOf(h.Tip(), a_mark, b_mark, s_mark) == c.post_br,
                          tag << ": " << c.rule << " says the tip is branch " << BrName(c.post_br) << " @ " << c.post_h
                              << "; got branch " << BrName(BranchOf(h.Tip(), a_mark, b_mark, s_mark)) << " @ "
                              << (h.Tip() ? h.Tip()->nHeight : -1)
                              << " -- a mismatch here is a rule or a defect, NOT an expectation to adjust");
      ++ran;
    }
  }
  BOOST_CHECK_MESSAGE(ran == 2 * (int)(sizeof(CELLS) / sizeof(CELLS[0])),
                      "every cell must run under both sweep settings; ran " << ran);
  BOOST_TEST_MESSAGE("park x reconsider matrix: " << ran << " cells executed");
}

BOOST_AUTO_TEST_CASE(review_reconsider_descendant_rescues_all_forks_below_the_healed_ancestor) {
  HealableMismatchSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);
  h.csm->SetCheckBlockIndex(true);
  ::CBlockIndex* shared = h.BuildBranch(h.genesis_hash, h.base_time, 1, 80);
  BOOST_REQUIRE(shared);
  ::CBlockIndex* short_tip = h.BuildBranch(shared->GetBlockHash(), shared->nTime, 2, 100);
  ::CBlockIndex* heavy_tip = h.BuildBranch(shared->GetBlockHash(), shared->nTime + 100, 4, 120);
  BOOST_REQUIRE(short_tip && heavy_tip);
  BOOST_REQUIRE(heavy_tip->nChainWork > short_tip->nChainWork);
  sink.mismatch_at = shared;
  h.Activate();
  BOOST_REQUIRE(h.Tip() && h.Tip()->nHeight == 0);
  sink.heal = true;
  BOOST_REQUIRE(h.csm->ReconsiderBlock(short_tip->GetBlockHash()));
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == heavy_tip,
                      "healing the shared ancestor makes BOTH downloaded forks connectable; expected the heavier tip @ "
                          << heavy_tip->nHeight << ", got @ " << (h.Tip() ? h.Tip()->nHeight : -1));
  BOOST_REQUIRE(h.csm->ReconsiderBlock(shared->GetBlockHash()));
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == heavy_tip, "control: reconsidering the shared ancestor must restore the heavier fork");
}

BOOST_AUTO_TEST_CASE(a_rescued_chain_keeps_advancing_when_the_next_block_arrives) {
  HealableMismatchSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);
  h.csm->SetCheckBlockIndex(true);

  ::CBlockIndex* shared = h.BuildBranch(h.genesis_hash, h.base_time, 1, 90);
  BOOST_REQUIRE(shared);
  ::CBlockIndex* light = h.BuildBranch(shared->GetBlockHash(), shared->nTime, 2, 110);
  ::CBlockIndex* heavy = h.BuildBranch(shared->GetBlockHash(), shared->nTime + 100, 4, 130);
  BOOST_REQUIRE(light && heavy);
  BOOST_REQUIRE(heavy->nChainWork > light->nChainWork);

  sink.mismatch_at = shared;
  h.Activate();
  BOOST_REQUIRE_MESSAGE(h.Tip() && h.Tip()->nHeight == 0,
                        "both forks sit above the parked shared block, so nothing connects; got @ "
                            << (h.Tip() ? h.Tip()->nHeight : -1));

  sink.heal = true;
  BOOST_REQUIRE(h.csm->ReconsiderBlock(light->GetBlockHash()));
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == heavy,
                      "healing the shared ancestor makes both forks connectable, so the heavier wins @ "
                          << heavy->nHeight << "; got @ " << (h.Tip() ? h.Tip()->nHeight : -1));

  ::CBlockIndex* next = h.BuildBranch(heavy->GetBlockHash(), heavy->nTime, 1, 150);
  BOOST_REQUIRE(next && next->nHeight == heavy->nHeight + 1);
  h.Activate();
  BOOST_CHECK_MESSAGE(
      h.Tip() == next,
      "the rescued chain must keep advancing as blocks arrive -- tip @ "
          << next->nHeight << " expected; got @ " << (h.Tip() ? h.Tip()->nHeight : -1)
          << ". Mutated (no shallowest-ancestor pass) this is where the stall shows its LIFETIME: a tip left "
             "on the lighter fork here means new blocks do not rescue it");
}

BOOST_AUTO_TEST_CASE(the_other_two_shapes_also_keep_advancing_after_a_rescue) {
  {
    HealableMismatchSink sink;
    CsmHarness h;
    h.csm->SetCommitSink(&sink);
    h.csm->SetCheckBlockIndex(true);
    ::CBlockIndex* x3 = h.BuildBranch(h.genesis_hash, h.base_time, 3, 60);
    ::CBlockIndex* x2 = x3->pprev;
    sink.mismatch_at = x2;
    h.Activate();
    BOOST_REQUIRE_MESSAGE(h.Tip() == x2->pprev, "shape A: tip settles at X1");
    sink.heal = true;
    BOOST_REQUIRE(h.csm->ReconsiderBlock(x2->GetBlockHash()));
    h.Activate();
    BOOST_CHECK_MESSAGE(h.Tip() == x3, "shape A: the rescue reaches X3");
    ::CBlockIndex* next = h.BuildBranch(x3->GetBlockHash(), x3->nTime, 1, 62);
    h.Activate();
    BOOST_CHECK_MESSAGE(h.Tip() == next,
                        "shape A: the rescued chain must keep advancing; expected @ "
                            << next->nHeight << ", got @ " << (h.Tip() ? h.Tip()->nHeight : -1));
  }
  {
    HealableMismatchSink sink;
    CsmHarness h;
    h.csm->SetCommitSink(&sink);
    h.csm->SetCheckBlockIndex(true);
    ::CBlockIndex* y3 = h.BuildBranch(h.genesis_hash, h.base_time, 3, 70);
    sink.mismatch_at = y3->pprev->pprev;
    h.Activate();
    BOOST_REQUIRE_MESSAGE(h.Tip() && h.Tip()->nHeight == 0, "shape B: nothing connects above genesis");
    sink.heal = true;
    BOOST_REQUIRE(h.csm->ReconsiderBlock(y3->GetBlockHash()));
    h.Activate();
    BOOST_CHECK_MESSAGE(h.Tip() == y3, "shape B: the rescue reaches Y3");
    ::CBlockIndex* next = h.BuildBranch(y3->GetBlockHash(), y3->nTime, 1, 72);
    h.Activate();
    BOOST_CHECK_MESSAGE(h.Tip() == next,
                        "shape B: the rescued chain must keep advancing; expected @ "
                            << next->nHeight << ", got @ " << (h.Tip() ? h.Tip()->nHeight : -1));
  }
}

BOOST_AUTO_TEST_SUITE_END()
