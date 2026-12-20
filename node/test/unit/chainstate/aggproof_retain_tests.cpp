// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that a block lacking aggregate coverage is retained, not invalidated (rule:aggproof).
// A block that cannot connect yet for want of an aggregate proof is not connected, is not marked
// failed, and its peer is not punished (BlockSubmitOutcome::AGG_PENDING), so a late proof can still
// connect it. Condemning it would fork the node off the network over a merely late proof.
// See node/specs/PROOF-HANDLING-SPEC.md section 4.4.
// Also covers failed-round episode accounting, the pull trigger, the verification cursor across
// reorgs and restarts, the verifier-unavailable (local fault) versus invalid-proof distinction, and
// admission walking back through older candidates within the AGG_LAG window.
// Each case is written to fail if the withhold-versus-condemn distinction is not implemented.

#include <node/node_context.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/aggregate_store.hpp>
#include <chainstate/block_submit_outcome.h>
#include <consensus/consensus_constants.h>
#include <consensus/fold/aggregate_verifier.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/block.hpp>
#include <kernel/cs_main.h>
#include <sync.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <map>
#include <optional>
#include <span>
#include <vector>

namespace {
using Outcome = specie::chainstate::BlockSubmitOutcome;

struct AcceptingVerifier final : specie::consensus::fold::AggregateVerifier {
  int calls{0};
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>) override {
    ++calls;
    return 0;
  }
};

struct VkUnavailableVerifier final : specie::consensus::fold::AggregateVerifier {
  int calls{0};
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>) override {
    ++calls;
    return specie::consensus::fold::VK_UNAVAILABLE;
  }
};

struct UnavailableVerifier final : specie::consensus::fold::AggregateVerifier {
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>) override {
    return specie::consensus::fold::VERIFIER_UNAVAILABLE;
  }
};

struct ScriptedVerifier final : specie::consensus::fold::AggregateVerifier {
  std::map<std::vector<uint8_t>, int32_t> rc_by_agg;
  std::vector<std::vector<uint8_t>> seen;
  int32_t Verify(uint32_t,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t> agg) override {
    std::vector<uint8_t> key(agg.begin(), agg.end());
    seen.push_back(key);
    const auto it = rc_by_agg.find(key);
    return it == rc_by_agg.end() ? specie::consensus::fold::VERIFIER_UNAVAILABLE : it->second;
  }
  bool verified(const std::vector<uint8_t>& agg) const {
    return std::find(seen.begin(), seen.end(), agg) != seen.end();
  }
};

specie::tx::Word OwnerId(uint8_t n) {
  specie::tx::Word w{};
  w[0] = n;
  return w;
}

bool GrindRealPoW(CBlockHeader& hdr, const specie::chainstate::ChainParams& params) {
  uint256 out;
  for (uint32_t n = 0; n < 2000000; ++n) {
    hdr.nNonce = n;
    if (specie::consensus::CheckProofOfWork(hdr, hdr.nBits, params, specie::crypto::POWVerifyMode::MINING, &out)) {
      return true;
    }
  }
  return false;
}

std::optional<std::vector<uint8_t>> SolvedBlock(specie::node::NodeContext& node,
                                                const specie::chainstate::ChainParams& params,
                                                const specie::tx::Word& owner) {
  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  if (!tmpl || tmpl->size() <= CBlockHeader::HEADER_SIZE)
    return std::nullopt;
  CBlockHeader hdr;
  if (!hdr.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE))
    return std::nullopt;
  if (!GrindRealPoW(hdr, params))
    return std::nullopt;
  const auto ser = hdr.Serialize();
  std::copy(ser.begin(), ser.end(), tmpl->begin());
  return tmpl;
}

bool IndexMarkedFailed(specie::node::NodeContext& node, const uint256& hash) {
  LOCK(::cs_main);
  const ::CBlockIndex* idx = node.Chainstate().LookupBlockIndex(hash);
  return idx && (idx->nStatus & BLOCK_FAILED_VALID) != 0;
}
}

BOOST_AUTO_TEST_SUITE(aggproof_retain)

BOOST_AUTO_TEST_CASE(coverage_miss_retains_the_block_and_does_not_punish) {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-aggproof-retain-basic";
  std::filesystem::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const specie::tx::Word owner = OwnerId(1);

  BOOST_REQUIRE_MESSAGE(node.MineTo(LAG), "the exempt ramp mines with no producer");
  BOOST_REQUIRE_EQUAL(node.Height(), LAG);

  auto blk = SolvedBlock(node, *params, owner);
  BOOST_REQUIRE_MESSAGE(blk.has_value(), "assembled + solved a real block at AGG_LAG+1");

  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(blk->data(), CBlockHeader::HEADER_SIZE));
  const uint256 blk_hash = hdr.GetHash();

  const Outcome r = node.SubmitBlock(*blk);

  BOOST_CHECK_MESSAGE(r != Outcome::CONNECTED, "a block without coverage must not connect");
  BOOST_CHECK_MESSAGE(r == Outcome::AGG_PENDING,
                      "a coverage miss is reported as AGG_PENDING, got " << static_cast<int>(r));
  BOOST_CHECK_EQUAL(node.Height(), LAG);

  BOOST_CHECK_MESSAGE(r != Outcome::INVALID,
                      "a coverage miss is NOT a consensus fault — INVALID punishes a peer for our missing proof");

  BOOST_CHECK_MESSAGE(
      !IndexMarkedFailed(node, blk_hash),
      "a coverage miss must NOT mark the block BLOCK_FAILED_VALID — a late proof could never rescue it");

  node.SetAggproofEnforce(false);
  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(late_coverage_connects_the_retained_block) {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-aggproof-retain-late";
  std::filesystem::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(LAG));

  auto blk = SolvedBlock(node, *params, OwnerId(1));
  BOOST_REQUIRE(blk.has_value());
  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(blk->data(), CBlockHeader::HEADER_SIZE));
  const uint256 blk_hash = hdr.GetHash();

  BOOST_REQUIRE(node.SubmitBlock(*blk) == Outcome::AGG_PENDING);
  BOOST_REQUIRE_EQUAL(node.Height(), LAG);
  BOOST_REQUIRE_MESSAGE(!IndexMarkedFailed(node, blk_hash), "precondition: retained, not failed");

  const uint256 ancestor = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* a = node.Chainstate().LookupBlockIndex(blk_hash);
    BOOST_REQUIRE(a && a->pprev);
    const ::CBlockIndex* anc = a->GetAncestor(a->nHeight - static_cast<int>(specie::consensus::AGG_LAG));
    BOOST_REQUIRE(anc);
    return anc->GetBlockHash();
  }();
  const std::vector<uint8_t> agg{0xA9, 0x9E, 0x01, 0x02};
  AcceptingVerifier accepting;
  node.SetAggregateVerifier(&accepting);
  BOOST_CHECK_EQUAL(node.VerifyAndStoreAggregate(ancestor, agg), 0);

  const int calls_before = accepting.calls;
  BOOST_CHECK_EQUAL(node.VerifyAndStoreAggregate(ancestor, agg), specie::chainstate::AGG_ALREADY_HELD);
  BOOST_CHECK_MESSAGE(accepting.calls == calls_before,
                      "already-held must short-circuit before the verifier (no re-verify of a stored aggregate)");

  BOOST_CHECK_MESSAGE(node.Height() == LAG + 1,
                      "once coverage arrives the retained block MUST connect on the next activation pass "
                      "(a memoized gate verdict, or permanent invalidation, would leave it stuck forever)");

  node.SetAggregateVerifier(nullptr);
  node.SetAggproofEnforce(false);
  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(failed_rounds_episode_accounting) {
  using specie::chainstate::AggRoundOutcome;
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-aggproof-failed-rounds";
  std::filesystem::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(LAG));
  auto blk = SolvedBlock(node, *params, OwnerId(1));
  BOOST_REQUIRE(blk.has_value());
  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(blk->data(), CBlockHeader::HEADER_SIZE));
  const uint256 blk_hash = hdr.GetHash();
  BOOST_REQUIRE(node.SubmitBlock(*blk) == Outcome::AGG_PENDING);

  const uint64_t e0 = node.CurrentAggEpoch();
  BOOST_CHECK_EQUAL(node.GetAggproofStatus().failed_rounds, 0);
  node.NoteAggRoundOutcome(e0, AggRoundOutcome::NotSupplied);
  node.NoteAggRoundOutcome(e0, AggRoundOutcome::NotSupplied);
  BOOST_CHECK_EQUAL(node.GetAggproofStatus().failed_rounds, 2);
  node.NoteAggRoundOutcome(e0, AggRoundOutcome::LocalFault);
  BOOST_CHECK_MESSAGE(
      node.GetAggproofStatus().failed_rounds == 2,
      "a LOCAL fault (no VK / store-write) must NOT count toward failed_rounds — it is not 'the network cannot supply'");
  node.NoteAggRoundOutcome(e0, AggRoundOutcome::Supplied);
  BOOST_CHECK_MESSAGE(node.GetAggproofStatus().failed_rounds == 2, "a Supplied round is neutral for failed_rounds");

  node.NoteAggRoundOutcome(e0 + 99, AggRoundOutcome::NotSupplied);
  BOOST_CHECK_MESSAGE(node.GetAggproofStatus().failed_rounds == 2, "a stale-epoch outcome must not increment");

  const uint256 ancestor = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* a = node.Chainstate().LookupBlockIndex(blk_hash);
    BOOST_REQUIRE(a && a->pprev);
    const ::CBlockIndex* anc = a->GetAncestor(a->nHeight - LAG);
    BOOST_REQUIRE(anc);
    return anc->GetBlockHash();
  }();
  AcceptingVerifier accepting;
  node.SetAggregateVerifier(&accepting);
  const std::vector<uint8_t> agg{0xA9, 0x9E, 0x01, 0x02};
  BOOST_CHECK_EQUAL(node.VerifyAndStoreAggregate(ancestor, agg), 0);
  BOOST_CHECK_MESSAGE(
      node.GetAggproofStatus().failed_rounds == 0,
      "coverage advancing on the blocking branch must RESET failed_rounds at the event, not lazily at the next read");
  const uint64_t e1 = node.CurrentAggEpoch();
  BOOST_CHECK_MESSAGE(e1 != e0, "a reset advances the episode sequence (stamping in-flight rounds stale)");

  node.NoteAggRoundOutcome(e0, AggRoundOutcome::NotSupplied);
  BOOST_CHECK_MESSAGE(node.GetAggproofStatus().failed_rounds == 0,
                      "a round from the ended episode (old stamp) must not contaminate the new episode");
  node.NoteAggRoundOutcome(e1, AggRoundOutcome::NotSupplied);
  BOOST_CHECK_EQUAL(node.GetAggproofStatus().failed_rounds, 1);

  node.SetAggregateVerifier(nullptr);
  node.SetAggproofEnforce(false);
  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(failed_rounds_verifier_unavailable_is_a_local_fault) {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-fr-verifier-unavail";
  std::filesystem::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(LAG >= 2);
  BOOST_REQUIRE(node.MineTo(LAG));
  auto blk = SolvedBlock(node, *params, OwnerId(1));
  BOOST_REQUIRE(blk.has_value());
  BOOST_REQUIRE(node.SubmitBlock(*blk) == Outcome::AGG_PENDING);
  const uint64_t e0 = node.CurrentAggEpoch();

  const uint256 known_anc = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* t = node.Chainstate().ActiveTip();
    return t->GetAncestor(LAG - 1)->GetBlockHash();
  }();
  UnavailableVerifier down;
  node.SetAggregateVerifier(&down);
  const int32_t rc = node.VerifyStoreAndNoteAggRound(known_anc,
                                                     std::vector<uint8_t>{0x01, 0x02},
                                                     e0,
                                                     known_anc,
                                                     node.CoverageForAnnouncement(known_anc));
  BOOST_CHECK_EQUAL(rc, specie::consensus::fold::VERIFIER_UNAVAILABLE);
  BOOST_CHECK_MESSAGE(
      node.GetAggproofStatus().failed_rounds == 0,
      "a local verifier outage (VERIFIER_UNAVAILABLE, -1) is OUR fault, not the network's — it must NOT "
      "increment failed_rounds, even though it shares the -1 code with unknown-ancestor");

  node.SetAggregateVerifier(nullptr);
  node.SetAggproofEnforce(false);
  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(failed_rounds_stored_without_advance_is_a_failure) {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-fr-stored-no-advance";
  std::filesystem::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggproofEnforce(true);
  AcceptingVerifier accepting;
  node.SetAggregateVerifier(&accepting);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(LAG >= 4);
  BOOST_REQUIRE(node.MineTo(LAG));
  uint256 high_anc, low_anc;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* tip = node.Chainstate().ActiveTip();
    const ::CBlockIndex* hi = tip->GetAncestor(LAG - 1);
    const ::CBlockIndex* lo = tip->GetAncestor(LAG - 3);
    BOOST_REQUIRE(hi && lo && lo->nHeight >= 1 && lo->nHeight < hi->nHeight);
    high_anc = hi->GetBlockHash();
    low_anc = lo->GetBlockHash();
  }
  BOOST_REQUIRE_EQUAL(node.VerifyAndStoreAggregate(high_anc, std::vector<uint8_t>{0x01}), 0);
  const uint64_t e1 = node.CurrentAggEpoch();
  const int64_t before = node.GetAggproofStatus().failed_rounds;

  const uint256 tgt = WITH_LOCK(::cs_main, return node.Chainstate().ActiveTip()->GetBlockHash());
  const int64_t tgt_cov = node.CoverageForAnnouncement(tgt);

  const int32_t rc = node.VerifyStoreAndNoteAggRound(low_anc, std::vector<uint8_t>{0x02}, e1, tgt, tgt_cov);
  BOOST_CHECK_EQUAL(rc, 0);
  BOOST_CHECK_MESSAGE(
      node.GetAggproofStatus().failed_rounds == before + 1,
      "an rc-0 reply that stored below the cursor advanced no coverage on the blocking branch — the round "
      "FAILED to supply a usable aggregate for the target and must count, not be treated as Supplied");

  node.SetAggregateVerifier(nullptr);
  node.SetAggproofEnforce(false);
  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(failed_rounds_same_branch_extension_does_not_miss_reset) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-fr-ext-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-fr-ext-B";
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);

  std::vector<std::vector<uint8_t>> chain;
  {
    specie::node::NodeContext B(*params, dirB);
    BOOST_REQUIRE(B.Startup());
    for (int i = 0; i < LAG + 6; ++i) {
      auto blk = SolvedBlock(B, *params, OwnerId(2));
      BOOST_REQUIRE(blk.has_value());
      BOOST_REQUIRE(B.SubmitBlock(*blk) == Outcome::CONNECTED);
      chain.push_back(*blk);
    }
  }

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  A.SetAggproofEnforce(true);
  for (int h = 1; h <= LAG + 2; ++h)
    A.SubmitBlock(chain[h - 1]);
  const uint256 best_at_fail = [&] {
    LOCK(::cs_main);
    return A.Chainstate().GetBestHeader()->GetBlockHash();
  }();

  const uint64_t e0 = A.CurrentAggEpoch();
  A.NoteAggRoundOutcome(e0, specie::chainstate::AggRoundOutcome::NotSupplied);
  A.NoteAggRoundOutcome(e0, specie::chainstate::AggRoundOutcome::NotSupplied);
  BOOST_REQUIRE_EQUAL(A.GetAggproofStatus().failed_rounds, 2);

  for (int h = LAG + 3; h <= LAG + 6; ++h)
    A.SubmitBlock(chain[h - 1]);
  const uint256 best_after_ext = [&] {
    LOCK(::cs_main);
    return A.Chainstate().GetBestHeader()->GetBlockHash();
  }();
  BOOST_REQUIRE_MESSAGE(best_after_ext != best_at_fail, "non-vacuity: the best-header must actually have extended");

  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  const uint256 cover_anc = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* bh = A.Chainstate().GetBestHeader();
    return bh->GetAncestor(bh->nHeight - LAG)->GetBlockHash();
  }();
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(cover_anc, std::vector<uint8_t>{0x01}), 0);
  BOOST_CHECK_MESSAGE(
      A.GetAggproofStatus().failed_rounds == 0,
      "coverage advanced on the SAME branch the outage was blocking — the episode is over and failed_rounds "
      "must reset; a same-branch header extension must not be mistaken for a retarget that preserves the count");
  BOOST_CHECK_MESSAGE(
      A.CurrentAggEpoch() != e0,
      "the reset must advance the episode sequence (stamping any still-outstanding round from it stale)");

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
}

BOOST_AUTO_TEST_CASE(failed_rounds_first_success_stales_outstanding_requests) {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-fr-first-success";
  std::filesystem::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(LAG));
  auto blk = SolvedBlock(node, *params, OwnerId(1));
  BOOST_REQUIRE(blk.has_value());
  BOOST_REQUIRE(node.SubmitBlock(*blk) == Outcome::AGG_PENDING);

  const uint64_t e_issue = node.CurrentAggEpoch();

  AcceptingVerifier accepting;
  node.SetAggregateVerifier(&accepting);
  const uint256 cover = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* bh = node.Chainstate().GetBestHeader();
    return bh->GetAncestor(bh->nHeight - LAG)->GetBlockHash();
  }();
  BOOST_REQUIRE_EQUAL(node.VerifyAndStoreAggregate(cover, std::vector<uint8_t>{0x01}), 0);
  BOOST_CHECK_MESSAGE(
      node.CurrentAggEpoch() != e_issue,
      "the first advancing proof must advance the episode sequence — else a request that issued before it is "
      "never stamped stale");

  node.NoteAggRoundOutcome(e_issue, specie::chainstate::AggRoundOutcome::NotSupplied);
  BOOST_CHECK_MESSAGE(
      node.GetAggproofStatus().failed_rounds == 0,
      "a late failure from a request that issued before the recovery must not contaminate the recovered episode");

  node.SetAggregateVerifier(nullptr);
  node.SetAggproofEnforce(false);
  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(failed_rounds_other_branch_progress_is_not_success) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-fr-otherbranch-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-fr-otherbranch-B";
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);

  std::vector<std::vector<uint8_t>> forkB;
  {
    specie::node::NodeContext B(*params, dirB);
    BOOST_REQUIRE(B.Startup());
    for (int i = 0; i < LAG + 6; ++i) {
      auto blk = SolvedBlock(B, *params, OwnerId(2));
      BOOST_REQUIRE(blk.has_value());
      BOOST_REQUIRE(B.SubmitBlock(*blk) == Outcome::CONNECTED);
      forkB.push_back(*blk);
    }
  }

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  A.SetAggproofEnforce(true);
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  BOOST_REQUIRE(A.MineTo(LAG));
  for (const auto& blk : forkB)
    A.SubmitBlock(blk);

  uint256 bestB, activeA;
  {
    LOCK(::cs_main);
    bestB = A.Chainstate().GetBestHeader()->GetBlockHash();
    activeA = A.Chainstate().ActiveTip()->GetBlockHash();
  }
  BOOST_REQUIRE_MESSAGE(bestB != activeA,
                        "non-vacuity: the best-header (request) branch must differ from the active branch");

  const uint64_t e0 = A.CurrentAggEpoch();
  const int64_t bestB_cov = A.CoverageForAnnouncement(bestB);
  const int64_t before = A.GetAggproofStatus().failed_rounds;

  const uint256 a_anc = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* t = A.Chainstate().ActiveTip();
    return t->GetAncestor(LAG - 2)->GetBlockHash();
  }();
  const uint64_t sweeps0 = A.Chainstate().ReconsiderCoverageCalls();
  const int32_t rc = A.VerifyStoreAndNoteAggRound(a_anc, std::vector<uint8_t>{0x07}, e0, bestB, bestB_cov);
  BOOST_REQUIRE_EQUAL(rc, 0);
  BOOST_REQUIRE_MESSAGE(
      A.Chainstate().ReconsiderCoverageCalls() > sweeps0,
      "non-vacuity: the proof must actually have advanced a cursor (the active branch) — otherwise this is not "
      "the 'progress on another branch' case");
  BOOST_CHECK_MESSAGE(
      A.GetAggproofStatus().failed_rounds == before + 1,
      "a proof for the ACTIVE branch did not cover the REQUESTED best-header branch — the round failed to "
      "supply a usable aggregate for the request's branch and must count, not be read as success");

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
}

std::vector<std::vector<uint8_t>> BuildBranchOwned(const specie::chainstate::ChainParams& params,
                                                   const std::filesystem::path& dir,
                                                   int n,
                                                   int owner) {
  std::filesystem::remove_all(dir);
  std::vector<std::vector<uint8_t>> chain;
  specie::node::NodeContext B(params, dir);
  BOOST_REQUIRE(B.Startup());
  for (int i = 0; i < n; ++i) {
    auto blk = SolvedBlock(B, params, OwnerId(owner));
    BOOST_REQUIRE(blk.has_value());
    BOOST_REQUIRE(B.SubmitBlock(*blk) == Outcome::CONNECTED);
    chain.push_back(*blk);
  }
  return chain;
}

std::vector<std::vector<uint8_t>> BuildHeavierBranch(const specie::chainstate::ChainParams& params,
                                                     const std::filesystem::path& dir,
                                                     int n) {
  return BuildBranchOwned(params, dir, n, 2);
}

BOOST_AUTO_TEST_CASE(failed_rounds_first_progress_after_retarget_resets) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-fr-retarget-reset-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-fr-retarget-reset-B";
  std::filesystem::remove_all(dirA);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const auto forkB = BuildHeavierBranch(*params, dirB, LAG + 6);

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  A.SetAggproofEnforce(true);
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  BOOST_REQUIRE(A.MineTo(LAG));
  auto blkA = SolvedBlock(A, *params, OwnerId(1));
  BOOST_REQUIRE(blkA.has_value());
  BOOST_REQUIRE(A.SubmitBlock(*blkA) == Outcome::AGG_PENDING);

  const uint64_t e0 = A.CurrentAggEpoch();
  A.NoteAggRoundOutcome(e0, specie::chainstate::AggRoundOutcome::NotSupplied);
  BOOST_REQUIRE_EQUAL(A.GetAggproofStatus().failed_rounds, 1);

  for (const auto& blk : forkB)
    A.SubmitBlock(blk);
  CBlockHeader b_tip_hdr;
  BOOST_REQUIRE(b_tip_hdr.Deserialize(forkB.back().data(), CBlockHeader::HEADER_SIZE));
  BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return A.Chainstate().GetBestHeader()->GetBlockHash()) ==
                            b_tip_hdr.GetHash(),
                        "non-vacuity: best-header must have switched to the heavier B branch");

  const uint256 b_cover = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* bh = A.Chainstate().GetBestHeader();
    return bh->GetAncestor(bh->nHeight - LAG)->GetBlockHash();
  }();
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(b_cover, std::vector<uint8_t>{0x01}), 0);
  BOOST_CHECK_MESSAGE(
      A.GetAggproofStatus().failed_rounds == 0,
      "the first coverage advance on the RETARGETED branch must reset the count — the baseline for the new "
      "branch has to be established before its coverage mutates, or the advance is swallowed by the rebaseline");
  BOOST_CHECK_MESSAGE(A.CurrentAggEpoch() != e0, "the reset must advance the episode sequence");

  A.NoteAggRoundOutcome(e0, specie::chainstate::AggRoundOutcome::NotSupplied);
  BOOST_CHECK_MESSAGE(A.GetAggproofStatus().failed_rounds == 0,
                      "a late failure from the pre-retarget episode must not contaminate the recovered episode");

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
}

BOOST_AUTO_TEST_CASE(failed_rounds_proof_for_original_target_after_retarget_is_success) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-fr-retarget-success-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-fr-retarget-success-B";
  std::filesystem::remove_all(dirA);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const auto forkB = BuildHeavierBranch(*params, dirB, LAG + 6);

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  A.SetAggproofEnforce(true);
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  BOOST_REQUIRE(A.MineTo(LAG));
  auto blkA = SolvedBlock(A, *params, OwnerId(1));
  BOOST_REQUIRE(blkA.has_value());
  BOOST_REQUIRE(A.SubmitBlock(*blkA) == Outcome::AGG_PENDING);

  const uint256 tgtA = WITH_LOCK(::cs_main, return A.Chainstate().GetBestHeader()->GetBlockHash());
  const uint64_t e0 = A.CurrentAggEpoch();
  const int64_t tgtA_cov = A.CoverageForAnnouncement(tgtA);

  for (const auto& blk : forkB)
    A.SubmitBlock(blk);
  BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return A.Chainstate().GetBestHeader()->GetBlockHash()) != tgtA,
                        "non-vacuity: best-header must have retargeted off A");

  A.NoteAggRoundOutcome(e0, specie::chainstate::AggRoundOutcome::NotSupplied);
  BOOST_REQUIRE_EQUAL(A.GetAggproofStatus().failed_rounds, 1);

  const uint256 a_cover = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* a = A.Chainstate().LookupBlockIndex(tgtA);
    return a->GetAncestor(a->nHeight - LAG)->GetBlockHash();
  }();
  const int32_t rc = A.VerifyStoreAndNoteAggRound(a_cover, std::vector<uint8_t>{0x02}, e0, tgtA, tgtA_cov);
  BOOST_REQUIRE_EQUAL(rc, 0);
  BOOST_CHECK_MESSAGE(
      A.GetAggproofStatus().failed_rounds == 1,
      "a proof advancing the ORIGINAL target after a retarget is a success for its request — it must neither "
      "increment failed_rounds (it is not a failure) nor reset it (B's outage continues)");

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
}

BOOST_AUTO_TEST_CASE(old_aggregate_below_the_cursor_does_not_re_sweep) {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-aggproof-retain-p5f2";
  std::filesystem::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggproofEnforce(true);
  AcceptingVerifier accepting;
  node.SetAggregateVerifier(&accepting);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(LAG >= 4);
  BOOST_REQUIRE(node.MineTo(LAG));

  uint256 high_anc, low_anc;
  {
    LOCK(::cs_main);
    const ::CBlockIndex* tip = node.Chainstate().ActiveTip();
    BOOST_REQUIRE(tip);
    const ::CBlockIndex* hi = tip->GetAncestor(LAG - 1);
    const ::CBlockIndex* lo = tip->GetAncestor(LAG - 3);
    BOOST_REQUIRE(hi && lo && lo->nHeight >= 1 && lo->nHeight < hi->nHeight);
    high_anc = hi->GetBlockHash();
    low_anc = lo->GetBlockHash();
  }

  const uint64_t c0 = node.Chainstate().ReconsiderCoverageCalls();
  BOOST_CHECK_EQUAL(node.VerifyAndStoreAggregate(high_anc, std::vector<uint8_t>{0x01}), 0);
  const uint64_t c1 = node.Chainstate().ReconsiderCoverageCalls();
  BOOST_CHECK_MESSAGE(c1 > c0, "a coverage-ADVANCING aggregate must trigger the ReconsiderCoverage sweep");

  const uint64_t c2 = node.Chainstate().ReconsiderCoverageCalls();
  BOOST_CHECK_EQUAL(node.VerifyAndStoreAggregate(low_anc, std::vector<uint8_t>{0x02}), 0);
  const uint64_t c3 = node.Chainstate().ReconsiderCoverageCalls();
  BOOST_CHECK_MESSAGE(
      c3 == c2,
      "an aggregate at/below the coverage cursor makes no block newly connectable, so it must NOT re-run "
      "the whole-index ReconsiderCoverage sweep (three-output-spend variant) — it is still stored, just not reconsidered");

  node.SetAggregateVerifier(nullptr);
  node.SetAggproofEnforce(false);
  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(gate_accepts_any_aggregate_at_or_above_the_floor) {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-aggproof-floor";
  std::filesystem::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggproofEnforce(true);
  AcceptingVerifier accepting;
  node.SetAggregateVerifier(&accepting);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(LAG));

  const uint256 anc4 = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* t = node.Chainstate().GetTip();
    BOOST_REQUIRE(t);
    const ::CBlockIndex* a = t->GetAncestor(4);
    BOOST_REQUIRE(a);
    return a->GetBlockHash();
  }();
  BOOST_REQUIRE_EQUAL(node.VerifyAndStoreAggregate(anc4, std::vector<uint8_t>{0x01, 0x02}), 0);

  auto blk = SolvedBlock(node, *params, OwnerId(1));
  BOOST_REQUIRE(blk.has_value());
  const auto r = node.SubmitBlock(*blk);

  BOOST_CHECK_MESSAGE(
      r == Outcome::CONNECTED,
      "floor rule: coverage at height 4 is >= the floor (1) for block 7 and strictly subsumes agg(1) — "
      "the gate must accept it. An exact-key gate refuses a node holding something STRONGER than required");
  BOOST_CHECK_EQUAL(node.Height(), LAG + 1);

  node.SetAggregateVerifier(nullptr);
  node.SetAggproofEnforce(false);
  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(uncoverable_heavier_branch_causes_no_disconnect) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-i12a-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-i12a-B";
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  std::vector<std::vector<uint8_t>> forkchain;
  {
    specie::node::NodeContext B(*params, dirB);
    BOOST_REQUIRE(B.Startup());
    for (int i = 0; i < 12; ++i) {
      auto blk = SolvedBlock(B, *params, OwnerId(2));
      BOOST_REQUIRE(blk.has_value());
      BOOST_REQUIRE(B.SubmitBlock(*blk) == Outcome::CONNECTED);
      forkchain.push_back(*blk);
    }
    BOOST_REQUIRE_EQUAL(B.Height(), 12);
  }

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  BOOST_REQUIRE(A.MineTo(10));
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  A.SetAggproofEnforce(true);
  const uint256 a6 = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* t = A.Chainstate().GetTip();
    return t->GetAncestor(6)->GetBlockHash();
  }();
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a6, std::vector<uint8_t>{0x01}), 0);
  const uint256 a_tip_before = [&] {
    LOCK(::cs_main);
    return A.Chainstate().GetTip()->GetBlockHash();
  }();
  BOOST_REQUIRE_EQUAL(A.Height(), 10);

  for (const auto& blk : forkchain)
    A.SubmitBlock(blk);

  CBlockHeader fork_tip_hdr;
  BOOST_REQUIRE(fork_tip_hdr.Deserialize(forkchain.back().data(), CBlockHeader::HEADER_SIZE));
  {
    LOCK(::cs_main);
    const ::CBlockIndex* fork_tip = A.Chainstate().LookupBlockIndex(fork_tip_hdr.GetHash());
    BOOST_REQUIRE_MESSAGE(fork_tip != nullptr,
                          "non-vacuity: A must have ACCEPTED the fork branch — otherwise this tests nothing");
    BOOST_REQUIRE_MESSAGE(fork_tip->nHeight == 12, "non-vacuity: the fork really is 12 blocks");
    const ::CBlockIndex* own = A.Chainstate().GetTip();
    BOOST_REQUIRE_MESSAGE(fork_tip->nChainWork > own->nChainWork,
                          "non-vacuity: the fork must carry MORE work than A's tip, or there is nothing to resist");
    BOOST_REQUIRE_MESSAGE((fork_tip->nStatus & BLOCK_FAILED_VALID) == 0,
                          "non-vacuity: the fork must not have been marked INVALID — then it would be refused for the "
                          "wrong reason, and would be violated besides");
  }

  BOOST_CHECK_MESSAGE(A.Height() == 10,
                      "an uncoverable heavier branch must not cause a disconnect (height now " << A.Height() << ")");
  const uint256 a_tip_after = [&] {
    LOCK(::cs_main);
    return A.Chainstate().GetTip()->GetBlockHash();
  }();
  BOOST_CHECK_MESSAGE(a_tip_after == a_tip_before, "the active tip must not have moved");

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
}

BOOST_AUTO_TEST_CASE(agg_pull_trigger_reads_best_headers_branch_coverage) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-aggpull-branch-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-aggpull-branch-B";
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  std::vector<std::vector<uint8_t>> forkchain;
  {
    specie::node::NodeContext B(*params, dirB);
    BOOST_REQUIRE(B.Startup());
    for (int i = 0; i < 12; ++i) {
      auto blk = SolvedBlock(B, *params, OwnerId(2));
      BOOST_REQUIRE(blk.has_value());
      BOOST_REQUIRE(B.SubmitBlock(*blk) == Outcome::CONNECTED);
      forkchain.push_back(*blk);
    }
  }

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  BOOST_REQUIRE(A.MineTo(10));
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  A.SetAggproofEnforce(true);
  const uint256 a_tip = [&] {
    LOCK(::cs_main);
    return A.Chainstate().GetTip()->GetBlockHash();
  }();
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a_tip, std::vector<uint8_t>{0x01}), 0);

  for (const auto& blk : forkchain)
    A.SubmitBlock(blk);

  CBlockHeader b_tip_hdr;
  BOOST_REQUIRE(b_tip_hdr.Deserialize(forkchain.back().data(), CBlockHeader::HEADER_SIZE));
  const int64_t agg_lag = static_cast<int64_t>(specie::consensus::AGG_LAG);
  const int64_t b_height = 12;
  BOOST_REQUIRE_EQUAL(A.BestHeaderHeight(), b_height);

  const int64_t cov_branch = A.CoverageForAnnouncement(b_tip_hdr.GetHash());
  const int64_t cov_active = A.CoverageHeight();

  BOOST_CHECK_MESSAGE(cov_branch + agg_lag <= b_height,
                      "branch-aware coverage(B) must NOT reach B's tip — the pull must fire (cov_branch=" << cov_branch
                                                                                                          << ")");
  BOOST_CHECK_MESSAGE(
      cov_active + agg_lag > b_height,
      "active-branch coverage FALSELY satisfies the trigger for B — CoverageHeight() suppressed the needed pull "
      "(cov_active="
          << cov_active << ")");

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
}

BOOST_AUTO_TEST_CASE(coverage_to_a_lower_work_prefix_does_not_switch) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-i12b-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-i12b-B";
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  std::vector<std::vector<uint8_t>> forkchain;
  {
    specie::node::NodeContext B(*params, dirB);
    BOOST_REQUIRE(B.Startup());
    for (int i = 0; i < 12; ++i) {
      auto blk = SolvedBlock(B, *params, OwnerId(2));
      BOOST_REQUIRE(blk.has_value());
      BOOST_REQUIRE(B.SubmitBlock(*blk) == Outcome::CONNECTED);
      forkchain.push_back(*blk);
    }
  }

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  BOOST_REQUIRE(A.MineTo(10));
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  A.SetAggproofEnforce(true);
  {
    LOCK(::cs_main);
    const uint256 a6 = A.Chainstate().GetTip()->GetAncestor(6)->GetBlockHash();
    BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a6, std::vector<uint8_t>{0x01}), 0);
  }
  for (const auto& blk : forkchain)
    A.SubmitBlock(blk);
  BOOST_REQUIRE_EQUAL(A.Height(), 10);

  auto fork_hash_at = [&](int h) {
    CBlockHeader hh;
    BOOST_REQUIRE(hh.Deserialize(forkchain[h - 1].data(), CBlockHeader::HEADER_SIZE));
    return hh.GetHash();
  };

  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(fork_hash_at(3), std::vector<uint8_t>{0x02}), 0);
  BOOST_CHECK_MESSAGE(A.Height() == 10,
                      "the fork is connectable only to height 9, below A's tip at 10 — switching would LOSE work "
                      "(height now "
                          << A.Height() << ")");

  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(fork_hash_at(6), std::vector<uint8_t>{0x03}), 0);
  BOOST_CHECK_MESSAGE(A.Height() == 12,
                      "positive control: with the fork connectable to 12 the node MUST switch — otherwise (a) proves "
                      "nothing (height now "
                          << A.Height() << ")");

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
}

BOOST_AUTO_TEST_CASE(restart_restores_agg_active_from_disk) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggproof-restart-cursor";
  fs::remove_all(dir);
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);

  int64_t before = -1;
  {
    auto params = specie::chainstate::ChainParams::CreateRegTest();
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    AcceptingVerifier verif;
    node.SetAggregateVerifier(&verif);
    BOOST_REQUIRE(node.MineTo(LAG));

    const uint256 tip_hash = WITH_LOCK(::cs_main, return node.Chainstate().ActiveTip()->GetBlockHash());
    BOOST_REQUIRE_EQUAL(node.VerifyAndStoreAggregate(tip_hash, std::vector<uint8_t>{0xAA, 0xBB}), 0);
    const uint256 low =
        WITH_LOCK(::cs_main, return node.Chainstate().ActiveTip()->GetAncestor(LAG - 2)->GetBlockHash());
    before = node.CoverageForAnnouncement(low);
    BOOST_REQUIRE_MESSAGE(before > 0, "no descendant coverage before restart — nothing to lose");
  }

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  AcceptingVerifier verif;
  node.SetAggregateVerifier(&verif);
  BOOST_REQUIRE(node.Startup());

  const uint256 low2 = WITH_LOCK(::cs_main, return node.Chainstate().ActiveTip()->GetAncestor(LAG - 2)->GetBlockHash());
  BOOST_CHECK_MESSAGE(
      node.CoverageForAnnouncement(low2) == before,
      "descendant coverage after restart is "
          << node.CoverageForAnnouncement(low2) << ", was " << before
          << " — the cursor was not restored from the durable store, so the restarted node can no longer "
             "connect a branch it did not fold itself");
}

BOOST_AUTO_TEST_CASE(restart_discards_rejected_aggregate_and_accepts_replacement) {
  const auto dir = fs::temp_directory_path() / "specie-agg-restart-replace";
  fs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  uint256 older, tip;
  const std::vector<uint8_t> good{0x11}, damaged{0x22}, replacement{0x33};
  {
    specie::node::NodeContext node(*params, dir);
    BOOST_REQUIRE(node.Startup());
    BOOST_REQUIRE(node.MineTo(2));
    LOCK(::cs_main);
    tip = node.Chainstate().ActiveTip()->GetBlockHash();
    older = node.Chainstate().ActiveTip()->pprev->GetBlockHash();
  }
  specie::chainstate::AggregateStore store(dir / "aggregates");
  BOOST_REQUIRE(store.Write(older, good));
  for (const int32_t initial :
       {1, specie::consensus::fold::VERIFIER_UNAVAILABLE, specie::consensus::fold::VK_UNAVAILABLE}) {
    BOOST_REQUIRE(store.Write(tip, damaged));
    ScriptedVerifier verifier;
    verifier.rc_by_agg = {{good, 0}, {damaged, initial}, {replacement, 0}};
    specie::node::NodeContext node(*params, dir);
    node.SetAggregateVerifier(&verifier);
    BOOST_REQUIRE(node.Startup());
    BOOST_CHECK_EQUAL(node.AggActiveHeightForTest(), 1);
    if (initial == 1) {
      BOOST_CHECK(!node.HasAggregate(tip));
      BOOST_CHECK_EQUAL(node.CoverageHeight(), 1);
      uint256 served;
      std::vector<uint8_t> bytes;
      BOOST_REQUIRE(node.ActiveAggregate(served, bytes));
      BOOST_CHECK(served == older && bytes == good);
    } else {
      BOOST_CHECK(node.HasAggregate(tip));
      BOOST_CHECK_EQUAL(node.VerifyAndStoreAggregate(tip, replacement), specie::chainstate::AGG_ALREADY_HELD);
      std::vector<uint8_t> bytes;
      BOOST_REQUIRE(store.Read(tip, bytes));
      BOOST_CHECK(bytes == damaged);
      verifier.rc_by_agg[damaged] = 1;
    }
    BOOST_CHECK_EQUAL(node.VerifyAndStoreAggregate(tip, replacement), 0);
    BOOST_CHECK_EQUAL(node.AggActiveHeightForTest(), 2);
    std::vector<uint8_t> persisted;
    BOOST_REQUIRE(store.Read(tip, persisted));
    BOOST_CHECK(persisted == replacement);
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(three_branches_pull_pair_is_matched_and_episode_tracks_it) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-3branch-A";
  const auto dirB2 = std::filesystem::temp_directory_path() / "specie-3branch-B2";
  const auto dirB3 = std::filesystem::temp_directory_path() / "specie-3branch-B3";
  std::filesystem::remove_all(dirA);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);

  const auto forkB2 = BuildBranchOwned(*params, dirB2, LAG + 6, 2);
  const auto forkB3 = BuildBranchOwned(*params, dirB3, LAG + 8, 3);

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  BOOST_REQUIRE(A.MineTo(LAG + 4));
  const uint256 a_cov = WITH_LOCK(::cs_main, return A.Chainstate().ActiveTip()->GetAncestor(4)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a_cov, std::vector<uint8_t>{0x10}), 0);
  A.SetAggproofEnforce(true);

  for (const auto& blk : forkB2)
    A.SubmitBlock(blk);
  for (const auto& blk : forkB3)
    A.SubmitBlock(blk);

  CBlockHeader b2_hdr, b3_hdr;
  BOOST_REQUIRE(b2_hdr.Deserialize(forkB2.back().data(), CBlockHeader::HEADER_SIZE));
  BOOST_REQUIRE(b3_hdr.Deserialize(forkB3.back().data(), CBlockHeader::HEADER_SIZE));
  const uint256 b2_tip = b2_hdr.GetHash();
  const uint256 b3_tip = b3_hdr.GetHash();

  const uint256 b2_cov1 =
      WITH_LOCK(::cs_main, return A.Chainstate().LookupBlockIndex(b2_tip)->GetAncestor(1)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(b2_cov1, std::vector<uint8_t>{0x11}), 0);

  BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return A.Chainstate().GetBestHeader()->GetBlockHash()) == b3_tip,
                        "non-vacuity: the best-known header must be the THIRD branch, the one holding no aggregate");
  BOOST_REQUIRE_MESSAGE(WITH_LOCK(::cs_main, return A.Chainstate().ActiveTip()->nHeight) == LAG + 4,
                        "non-vacuity: A must still be the active chain — no switch, so all three branches coexist");
  BOOST_REQUIRE_EQUAL(A.CoverageForAnnouncement(b2_tip), 1);
  BOOST_REQUIRE_EQUAL(A.CoverageForAnnouncement(b3_tip), -1);

  uint256 target;
  int64_t cov = -99;
  BOOST_REQUIRE_MESSAGE(A.AggPullTarget(target, cov),
                        "the trigger must be live: coverage(B3) none + AGG_LAG cannot extend height 14");
  BOOST_CHECK_MESSAGE(target == b3_tip,
                      "pull target is " << target.ToString() << ", expected the best-known header "
                                        << b3_tip.ToString());
  BOOST_CHECK_MESSAGE(
      cov == -1,
      "the round captured coverage "
          << cov
          << " for a pull aimed at B3, whose coverage is none — a pair "
             "mismatched across branches, which stays true after the OTHER branch is covered and makes every "
             "not-newer reply a failed round (4.3)");

  const uint64_t e0 = A.CurrentAggEpoch();
  A.NoteAggRoundOutcome(e0, specie::chainstate::AggRoundOutcome::NotSupplied);
  BOOST_REQUIRE_EQUAL(A.GetAggproofStatus().failed_rounds, 1);

  const uint256 b2_cov3 =
      WITH_LOCK(::cs_main, return A.Chainstate().LookupBlockIndex(b2_tip)->GetAncestor(3)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(b2_cov3, std::vector<uint8_t>{0x12}), 0);
  BOOST_REQUIRE_EQUAL(A.CoverageForAnnouncement(b2_tip), 3);
  BOOST_CHECK_MESSAGE(A.GetAggproofStatus().failed_rounds == 1,
                      "failed_rounds is "
                          << A.GetAggproofStatus().failed_rounds
                          << " — coverage advanced on weld 2, a branch "
                             "no pull was aimed at, and that cleared an outage about (4.5: not on unrelated progress)");

  const uint256 b3_cov1 =
      WITH_LOCK(::cs_main, return A.Chainstate().LookupBlockIndex(b3_tip)->GetAncestor(1)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(b3_cov1, std::vector<uint8_t>{0x13}), 0);
  BOOST_REQUIRE_EQUAL(A.CoverageForAnnouncement(b3_tip), 1);
  BOOST_CHECK_MESSAGE(
      A.GetAggproofStatus().failed_rounds == 0,
      "failed_rounds is "
          << A.GetAggproofStatus().failed_rounds
          << " after the blocking branch's own "
             "coverage advanced — the episode is baselined on some other branch, so the proof-starvation alarm "
             "cannot be cleared by the proof that resolves it");

  {
    LOCK(::cs_main);
    A.Chainstate().TestJumpOutOfIbd();
  }
  A.SetMonotonicNowForTest(1000);
  BOOST_REQUIRE_MESSAGE(
      A.GetAggproofStatus().halted,
      "non-vacuity: the node must read HALTED here — enforcing, out of IBD, and best-known height 14 beyond "
      "what coverage lets it connect — or blocked_seconds is trivially 0 and asserts nothing");
  A.SetMonotonicNowForTest(1030);
  BOOST_REQUIRE_EQUAL(A.GetAggproofStatus().blocked_seconds, 30);

  const uint256 a_cov5 = WITH_LOCK(::cs_main, return A.Chainstate().ActiveTip()->GetAncestor(5)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a_cov5, std::vector<uint8_t>{0x14}), 0);
  A.SetMonotonicNowForTest(1045);
  BOOST_REQUIRE_EQUAL(A.GetAggproofStatus().coverage_height, 5);
  BOOST_CHECK_MESSAGE(
      A.GetAggproofStatus().blocked_seconds == 45,
      "blocked_seconds is "
          << A.GetAggproofStatus().blocked_seconds
          << ", expected 45 — coverage advanced on "
             "the ACTIVE chain, a branch no pull was aimed at, and that restarted the timer measuring a B3 outage. "
             "A producer extending the chain we are not blocked on then holds blocked_seconds near zero forever and "
             "the stall warning never fires (4.5: not on unrelated progress)");

  const uint256 b3_cov2 =
      WITH_LOCK(::cs_main, return A.Chainstate().LookupBlockIndex(b3_tip)->GetAncestor(2)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(b3_cov2, std::vector<uint8_t>{0x15}), 0);
  BOOST_REQUIRE_EQUAL(A.CoverageForAnnouncement(b3_tip), 2);
  A.SetMonotonicNowForTest(1060);
  BOOST_CHECK_MESSAGE(
      A.GetAggproofStatus().blocked_seconds == 0,
      "blocked_seconds is "
          << A.GetAggproofStatus().blocked_seconds
          << " after the blocking branch's own "
             "coverage advanced — the proof that resolves the outage does not clear the duration it is measured by, "
             "so a healthy acquisition keeps reporting a growing stall (4.5: both fields clear on that advance)");

  const uint256 a_cov8 = WITH_LOCK(::cs_main, return A.Chainstate().ActiveTip()->GetAncestor(8)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a_cov8, std::vector<uint8_t>{0x16}), 0);
  A.SetMonotonicNowForTest(1090);
  const auto st = A.GetAggproofStatus();
  BOOST_REQUIRE_EQUAL(st.coverage_height, 8);
  BOOST_REQUIRE_EQUAL(st.max_connectable_height, 14);
  BOOST_REQUIRE_EQUAL(st.blocking_coverage_height, 2);
  BOOST_CHECK_MESSAGE(
      st.halted,
      "halted is false with the best-known header at 14 on a branch covered only to 2 — the halt was decided "
      "against the ACTIVE chain's cap, which unrelated progress had just lifted to 14. The node cannot "
      "connect a single block of the branch it is blocked on and reports healthy");
  BOOST_CHECK_MESSAGE(
      st.blocked_seconds == 30,
      "blocked_seconds is "
          << st.blocked_seconds
          << ", expected 30 — clearing the halt took the duration "
             "with it (the timer is gated on halted), so unrelated progress silences the proof-starvation alarm "
             "through whichever branch feeds the timer");
  A.SetMonotonicNowForTest(-1);

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB2);
  std::filesystem::remove_all(dirB3);
}

BOOST_AUTO_TEST_CASE(producer_commit_clears_the_outage_it_resolves) {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-producer-commit-clears";
  std::filesystem::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.MineTo(LAG + 8));
  node.SetAggproofEnforce(true);
  {
    LOCK(::cs_main);
    node.Chainstate().TestJumpOutOfIbd();
  }

  node.SetMonotonicNowForTest(1000);
  const auto before = node.GetAggproofStatus();
  BOOST_REQUIRE_MESSAGE(
      before.halted,
      "non-vacuity: enforcing, out of IBD, tip at LAG+8 with no coverage at all — the node must read halted");
  BOOST_REQUIRE_EQUAL(before.blocking_coverage_height, -1);
  const uint64_t e0 = node.CurrentAggEpoch();
  node.NoteAggRoundOutcome(e0, specie::chainstate::AggRoundOutcome::NotSupplied);
  node.SetMonotonicNowForTest(1030);
  const auto blocked = node.GetAggproofStatus();
  BOOST_REQUIRE_EQUAL(blocked.failed_rounds, 1);
  BOOST_REQUIRE_EQUAL(blocked.blocked_seconds, 30);

  const uint256 a4 = WITH_LOCK(::cs_main, return node.Chainstate().ActiveTip()->GetAncestor(4)->GetBlockHash());
  BOOST_REQUIRE(node.CommitAggregate(a4, std::vector<uint8_t>{0x21}));
  node.SetMonotonicNowForTest(1045);
  const auto after = node.GetAggproofStatus();
  BOOST_REQUIRE_MESSAGE(
      after.halted,
      "non-vacuity: coverage 4 caps connectivity at 10 and the tip is at 14, so the node must STILL be halted "
      "— otherwise the timer below is zero for a reason that has nothing to do with the episode");
  BOOST_CHECK_MESSAGE(
      after.blocking_coverage_height == 4,
      "blocking_coverage_height is "
          << after.blocking_coverage_height
          << " after the producer stored an "
             "aggregate for height 4 — coverage is being read from the cursor pair alone, and this path raises no "
             "cursor, so a node proving for itself reads as having no coverage whatsoever");
  BOOST_CHECK_MESSAGE(
      after.failed_rounds == 0,
      "failed_rounds is "
          << after.failed_rounds
          << " after OUR OWN proof advanced the blocking branch — the "
             "episode cannot see the producer's progress, so a proving node's own fix never clears its alarm (4.5)");
  BOOST_CHECK_MESSAGE(after.blocked_seconds == 0,
                      "blocked_seconds is " << after.blocked_seconds
                                            << " after the blocking branch advanced — the same cause, "
                                               "the duration half of the same rule");

  node.SetMonotonicNowForTest(-1);
  node.SetAggproofEnforce(false);
  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(announcement_is_judged_against_its_own_branch_not_the_cursor) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-i15-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-i15-B";
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  std::vector<std::vector<uint8_t>> forkchain;
  {
    specie::node::NodeContext B(*params, dirB);
    BOOST_REQUIRE(B.Startup());
    for (int i = 0; i < 9; ++i) {
      auto blk = SolvedBlock(B, *params, OwnerId(2));
      BOOST_REQUIRE(blk.has_value());
      BOOST_REQUIRE(B.SubmitBlock(*blk) == Outcome::CONNECTED);
      forkchain.push_back(*blk);
    }
  }

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  BOOST_REQUIRE(A.MineTo(10));
  for (const auto& blk : forkchain)
    A.SubmitBlock(blk);

  const uint256 a_tip = WITH_LOCK(::cs_main, return A.Chainstate().GetTip()->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a_tip, std::vector<uint8_t>{0x01}), 0);
  BOOST_REQUIRE_EQUAL(A.CoverageHeight(), 10);

  CBlockHeader h8, h9;
  BOOST_REQUIRE(h8.Deserialize(forkchain[7].data(), CBlockHeader::HEADER_SIZE));
  BOOST_REQUIRE(h9.Deserialize(forkchain[8].data(), CBlockHeader::HEADER_SIZE));
  const uint256 fork8 = h8.GetHash(), fork9 = h9.GetHash();
  {
    LOCK(::cs_main);
    const ::CBlockIndex* i8 = A.Chainstate().LookupBlockIndex(fork8);
    const ::CBlockIndex* i9 = A.Chainstate().LookupBlockIndex(fork9);
    BOOST_REQUIRE_MESSAGE(i8 && i9, "A does not know the fork blocks — the test would prove nothing");
    BOOST_REQUIRE_EQUAL(i8->nHeight, 8);
    BOOST_REQUIRE_EQUAL(i9->nHeight, 9);
  }

  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(fork8, std::vector<uint8_t>{0x02}), 0);

  BOOST_CHECK_EQUAL(A.CoverageForAnnouncement(fork9), 8);
  BOOST_CHECK_MESSAGE(9 > A.CoverageForAnnouncement(fork9),
                      "a fork block at height 9 must QUALIFY against its own branch's coverage (8). Against the bare "
                      "cursor (10) it is skipped, and the backoff reset is suppressed with it.");

  BOOST_CHECK_EQUAL(A.CoverageForAnnouncement(a_tip), 10);
}

BOOST_AUTO_TEST_CASE(vk_unavailable_is_not_reported_as_an_invalid_proof) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggproof-vk-unavailable";
  fs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(LAG));
  const uint256 tip = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());

  struct RejectingVerifier final : specie::consensus::fold::AggregateVerifier {
    int32_t Verify(uint32_t,
                   std::span<const uint8_t>,
                   uint64_t,
                   std::span<const uint8_t>,
                   std::span<const uint8_t>,
                   std::span<const uint8_t>,
                   std::span<const uint8_t>) override {
      return 4;
    }
  } rejecting;
  node.SetAggregateVerifier(&rejecting);
  const int32_t bad = node.VerifyAndStoreAggregate(tip, std::vector<uint8_t>{0x01});
  BOOST_REQUIRE_MESSAGE(bad > 0 && bad != specie::consensus::fold::VK_UNAVAILABLE,
                        "a genuinely invalid proof must remain a punishable positive rc (got " << bad << ")");

  VkUnavailableVerifier missing_vk;
  node.SetAggregateVerifier(&missing_vk);
  const int32_t rc = node.VerifyAndStoreAggregate(tip, std::vector<uint8_t>{0x01});
  BOOST_REQUIRE_MESSAGE(missing_vk.calls > 0, "the verifier was never consulted — the test proves nothing");

  BOOST_CHECK_EQUAL(rc, specie::consensus::fold::VK_UNAVAILABLE);
  BOOST_CHECK_MESSAGE(rc != bad,
                      "the VK gap and a genuine reject are indistinguishable at the relay boundary, so the net layer "
                      "cannot avoid banning honest peers when it is this node that is behind");

  BOOST_CHECK(!node.HasAggregate(tip));
}

BOOST_AUTO_TEST_CASE(cursor_does_not_survive_a_reorg_off_its_branch) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-stale-cursor-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-stale-cursor-B";
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  std::vector<std::vector<uint8_t>> forkchain;
  {
    specie::node::NodeContext B(*params, dirB);
    BOOST_REQUIRE(B.Startup());
    for (int i = 0; i < 20; ++i) {
      auto blk = SolvedBlock(B, *params, OwnerId(2));
      BOOST_REQUIRE(blk.has_value());
      BOOST_REQUIRE(B.SubmitBlock(*blk) == Outcome::CONNECTED);
      forkchain.push_back(*blk);
    }
  }

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  BOOST_REQUIRE(A.MineTo(10));

  const uint256 a_tip = WITH_LOCK(::cs_main, return A.Chainstate().GetTip()->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a_tip, std::vector<uint8_t>{0x01}), 0);
  BOOST_REQUIRE_EQUAL(A.CoverageHeight(), 10);

  for (const auto& blk : forkchain)
    A.SubmitBlock(blk);
  BOOST_REQUIRE_MESSAGE(A.Height() == 20,
                        "A did not adopt the heavier branch — nothing was reorged, so "
                        "this test would prove nothing (height "
                            << A.Height() << ")");
  const uint256 new_tip = WITH_LOCK(::cs_main, return A.Chainstate().GetTip()->GetBlockHash());
  BOOST_REQUIRE(new_tip != a_tip);

  {
    LOCK(::cs_main);
    const ::CBlockIndex* old_idx = A.Chainstate().LookupBlockIndex(a_tip);
    const ::CBlockIndex* tip_idx = A.Chainstate().GetTip();
    BOOST_REQUIRE(old_idx && tip_idx);
    BOOST_REQUIRE_MESSAGE(tip_idx->GetAncestor(old_idx->nHeight) != old_idx,
                          "the old cursor block is still an ancestor of the tip — not a real reorg");
  }

  uint256 served_ancestor;
  std::vector<uint8_t> served;
  if (A.ActiveAggregate(served_ancestor, served)) {
    BOOST_CHECK_MESSAGE(served_ancestor != a_tip,
                        "served the aggregate for the ABANDONED branch — this advertises a chain we no longer follow");
  }

  const int64_t cov = A.CoverageHeight();
  BOOST_CHECK_MESSAGE(cov < 10,
                      "coverage reports "
                          << cov
                          << " after reorging away from the covered branch — that is phantom "
                             "coverage on a branch we left, and it suppresses the pull trigger until restart");
}

BOOST_AUTO_TEST_CASE(mint_verifier_unavailable_is_aggpending_provably_bad_is_failed) {
  using MintOutcome = specie::node::NodeContext::MintOutcome;
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-aggproof-mint-transient";
  std::filesystem::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(LAG));

  const uint256 ancestor = [&] {
    LOCK(::cs_main);
    const ::CBlockIndex* tip = node.Chainstate().GetTip();
    BOOST_REQUIRE(tip);
    const ::CBlockIndex* anc = tip->GetAncestor((LAG + 1) - static_cast<int>(specie::consensus::AGG_LAG));
    BOOST_REQUIRE(anc);
    return anc->GetBlockHash();
  }();
  BOOST_REQUIRE(node.AggStore() && node.AggStore()->Write(ancestor, std::vector<uint8_t>{0xAB, 0xCD}));

  UnavailableVerifier unavailable;
  node.SetAggregateVerifier(&unavailable);
  std::string h1;
  BOOST_CHECK_MESSAGE(
      node.GenerateBlock(OwnerId(1), {}, h1) == MintOutcome::AggPending,
      "present aggregate + rc<0 (VERIFIER_UNAVAILABLE) is a TRANSIENT our-fault -> AggPending, not terminal "
      "Failed (which retires a -prove node's miner permanently on a proverd hiccup)");
  BOOST_CHECK_EQUAL(node.Height(), LAG);

  VkUnavailableVerifier vk_absent;
  node.SetAggregateVerifier(&vk_absent);
  std::string h2;
  BOOST_CHECK_MESSAGE(
      node.GenerateBlock(OwnerId(1), {}, h2) == MintOutcome::Failed,
      "present aggregate + rc == VK_UNAVAILABLE (a positive, non-self-healed verdict) stays terminal Failed — "
      "the sign-split must not turn a permanent local-config gap into an endless retry");

  node.SetAggregateVerifier(nullptr);
  node.SetAggproofEnforce(false);
  std::filesystem::remove_all(dir);
}

namespace {
struct F4Fixture {
  std::filesystem::path dir;
  std::unique_ptr<specie::chainstate::ChainParams> params;
  std::unique_ptr<specie::node::NodeContext> node;
  int LAG{static_cast<int>(specie::consensus::AGG_LAG)};

  explicit F4Fixture(const char* tag) {
    dir = std::filesystem::temp_directory_path() / tag;
    std::filesystem::remove_all(dir);
    params = specie::chainstate::ChainParams::CreateRegTest();
    node = std::make_unique<specie::node::NodeContext>(*params, dir);
    BOOST_REQUIRE(node->Startup());
    node->SetAggproofEnforce(true);
    BOOST_REQUIRE(node->MineTo(LAG));
  }
  ~F4Fixture() {
    node->SetAggregateVerifier(nullptr);
    node->SetAggproofEnforce(false);
    node.reset();
    std::filesystem::remove_all(dir);
  }
  uint256 at(int h) {
    LOCK(::cs_main);
    const ::CBlockIndex* tip = node->Chainstate().GetTip();
    BOOST_REQUIRE(tip);
    const ::CBlockIndex* a = tip->GetAncestor(h);
    BOOST_REQUIRE(a);
    return a->GetBlockHash();
  }
  void store(const uint256& anc, std::vector<uint8_t> bytes) {
    BOOST_REQUIRE(node->AggStore() && node->AggStore()->Write(anc, bytes));
  }
  bool has(const uint256& anc) { return node->AggStore() && node->AggStore()->Has(anc); }
  specie::node::NodeContext::MintOutcome mint() {
    std::string hh;
    return node->GenerateBlock(OwnerId(1), {}, hh);
  }
};
}

BOOST_AUTO_TEST_CASE(f4_newest_invalid_older_valid_admits_in_one_pass) {
  using MintOutcome = specie::node::NodeContext::MintOutcome;
  F4Fixture f("specie-aggproof-f4-newest-bad-older-good");
  const uint256 newest = f.at(f.LAG);
  const uint256 older = f.at(f.LAG - 1);
  f.store(newest, {0xBA, 0xD0});
  f.store(older, {0x60, 0x0D});
  ScriptedVerifier v;
  v.rc_by_agg[{0xBA, 0xD0}] = 4;
  v.rc_by_agg[{0x60, 0x0D}] = 0;
  f.node->SetAggregateVerifier(&v);

  BOOST_CHECK_MESSAGE(
      f.mint() == MintOutcome::Connected,
      "an older in-window VALID aggregate must admit the block even though the newest one is provably bad");
  BOOST_CHECK_EQUAL(f.node->Height(), f.LAG + 1);
  BOOST_CHECK_MESSAGE(!f.has(newest), "the provably-bad newest aggregate must be self-healed (erased) in the walk");
  BOOST_CHECK_MESSAGE(f.has(older), "the valid aggregate that admitted the block must be preserved");
  BOOST_CHECK_MESSAGE(v.verified({0x60, 0x0D}), "the walk must have reached and verified the older valid aggregate");
}

BOOST_AUTO_TEST_CASE(f4_multiple_invalid_candidates_walk_continues_to_valid) {
  using MintOutcome = specie::node::NodeContext::MintOutcome;
  F4Fixture f("specie-aggproof-f4-multi-bad");
  const uint256 b6 = f.at(f.LAG);
  const uint256 b5 = f.at(f.LAG - 1);
  const uint256 b4 = f.at(f.LAG - 2);
  const uint256 g3 = f.at(f.LAG - 3);
  f.store(b6, {0x06});
  f.store(b5, {0x05});
  f.store(b4, {0x04});
  f.store(g3, {0x03});
  ScriptedVerifier v;
  v.rc_by_agg[{0x06}] = 4;
  v.rc_by_agg[{0x05}] = 5;
  v.rc_by_agg[{0x04}] = 4;
  v.rc_by_agg[{0x03}] = 0;
  f.node->SetAggregateVerifier(&v);

  BOOST_CHECK_MESSAGE(f.mint() == MintOutcome::Connected,
                      "the walk must continue past multiple provably-bad candidates to an older valid one");
  BOOST_CHECK_EQUAL(f.node->Height(), f.LAG + 1);
  BOOST_CHECK_MESSAGE(!f.has(b6) && !f.has(b5) && !f.has(b4),
                      "every provably-bad candidate stepped over must be erased");
  BOOST_CHECK_MESSAGE(f.has(g3), "the admitting valid aggregate must be preserved");
}

BOOST_AUTO_TEST_CASE(f4_local_fault_never_erases_the_aggregate) {
  using MintOutcome = specie::node::NodeContext::MintOutcome;
  F4Fixture f("specie-aggproof-f4-local-fault");
  const uint256 anc = f.at(f.LAG);
  f.store(anc, {0x6F, 0x6B});

  UnavailableVerifier down;
  f.node->SetAggregateVerifier(&down);
  BOOST_CHECK_MESSAGE(f.mint() == MintOutcome::AggPending,
                      "VERIFIER_UNAVAILABLE (rc<0) is a transient our-side fault -> AggPending, not terminal");
  BOOST_CHECK_EQUAL(f.node->Height(), f.LAG);
  BOOST_CHECK_MESSAGE(f.has(anc), "a transient (rc<0) fault must NEVER erase the stored aggregate");

  VkUnavailableVerifier no_vk;
  f.node->SetAggregateVerifier(&no_vk);
  BOOST_CHECK_MESSAGE(
      f.mint() == MintOutcome::Failed,
      "VK_UNAVAILABLE is a permanent local config gap -> Failed; it shares the positive range but is NOT a reject");
  BOOST_CHECK_MESSAGE(f.has(anc),
                      "VK_UNAVAILABLE must NEVER erase the stored aggregate (it is not a verdict about the bytes)");
}

BOOST_AUTO_TEST_CASE(f4_walk_stays_within_agg_lag_window) {
  using MintOutcome = specie::node::NodeContext::MintOutcome;
  F4Fixture f("specie-aggproof-f4-window-bound");
  const uint256 below_floor = f.at(0);
  f.store(below_floor, {0x00});
  ScriptedVerifier v;
  v.rc_by_agg[{0x00}] = 0;
  f.node->SetAggregateVerifier(&v);

  BOOST_CHECK_MESSAGE(f.mint() == MintOutcome::AggPending,
                      "a valid aggregate BELOW the floor must not admit the block — the walk is bounded by AGG_LAG");
  BOOST_CHECK_EQUAL(f.node->Height(), f.LAG);
  BOOST_CHECK_MESSAGE(!v.verified({0x00}), "the walk must never read an ancestor below the AGG_LAG floor");
  BOOST_CHECK_MESSAGE(f.has(below_floor), "the out-of-window aggregate must be left untouched");

  // The floor itself (height N - AGG_LAG = 1) is inside the window.
  const uint256 at_floor = f.at(1);
  f.store(at_floor, {0x01});
  v.rc_by_agg[{0x01}] = 0;
  BOOST_CHECK_MESSAGE(f.mint() == MintOutcome::Connected, "a valid aggregate exactly at the floor admits the block");
  BOOST_CHECK_EQUAL(f.node->Height(), f.LAG + 1);
  BOOST_CHECK(v.verified({0x01}));
  BOOST_CHECK(!v.verified({0x00}));
}

static void AssertWithheldMintStampsNtxThenConnects(specie::node::NodeContext& node, int LAG, int expect_txs) {
  BOOST_CHECK_MESSAGE(node.Height() == LAG, "withheld mint leaves the tip unmoved; got h=" << node.Height());
  uint256 staged_hash;
  long staged_ntx = -1;
  uint32_t st = 0;
  bool found = false;
  {
    LOCK(::cs_main);
    for (const auto& [h, bi] : node.Chainstate().BlockManagerForRecovery().GetBlockIndex())
      if (bi.nHeight == LAG + 1) {
        staged_hash = bi.GetBlockHash();
        staged_ntx = static_cast<long>(bi.nTx);
        st = bi.nStatus;
        found = true;
      }
  }
  BOOST_REQUIRE_MESSAGE(found, "the withheld block is staged in the index at height LAG+1");
  BOOST_CHECK_MESSAGE(!(st & BLOCK_FAILED_VALID),
                      "staged withheld block is NOT condemned (coverage withholds, never condemns)");
  BOOST_CHECK_MESSAGE(staged_ntx == expect_txs + 1,
                      "withheld block's nTx must be (coinbase + body txs) == "
                          << (expect_txs + 1) << " even while withheld; got " << staged_ntx
                          << " (0 means ReceivedBlockTransactions ran AFTER the aggproof gate — the race this pins)");

  AcceptingVerifier accepting;
  node.SetAggregateVerifier(&accepting);
  const uint256 anc = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetAncestor(1)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(node.VerifyAndStoreAggregate(anc, std::vector<uint8_t>{0xAB, 0xCD}), 0);
  {
    LOCK(::cs_main);
    node.Chainstate().ReconsiderCoverage();
    node.Chainstate().ActivateBestChain(nullptr);
  }

  BOOST_CHECK_MESSAGE(node.Height() == LAG + 1,
                      "the withheld block connected once coverage arrived; got h=" << node.Height());
  LOCK(::cs_main);
  const ::CBlockIndex* tip = node.Chainstate().GetTip();
  BOOST_REQUIRE(tip && tip->pprev);
  BOOST_CHECK_MESSAGE(tip->GetBlockHash() == staged_hash,
                      "the SAME staged block connected (reconsider, not a re-mint)");
  BOOST_CHECK_MESSAGE(static_cast<long>(tip->nTx) == expect_txs + 1, "nTx is retained through the connect");
  BOOST_CHECK_MESSAGE(tip->HaveNumChainTxs() && tip->m_chain_tx_count == tip->pprev->m_chain_tx_count + tip->nTx,
                      "cumulative chain-tx count agrees with the connected chain");
}

BOOST_AUTO_TEST_CASE(withheld_mint_stamps_ntx_before_gate_connect_assembled) {
  F4Fixture fx("specie-aggproof-ntx-connectassembled");
  const int LAG = fx.LAG;
  const bool minted =
      fx.node->ConnectCoinbaseBlock({{specie::tx::Emission(static_cast<uint64_t>(LAG) + 1), OwnerId(1)}});
  BOOST_CHECK_MESSAGE(!minted, "the mint is WITHHELD (no coverage) → ConnectCoinbaseBlock returns false");
  AssertWithheldMintStampsNtxThenConnects(*fx.node, LAG, 0);
}

BOOST_AUTO_TEST_CASE(withheld_mint_stamps_ntx_before_gate_generate_block) {
  using MintOutcome = specie::node::NodeContext::MintOutcome;
  F4Fixture fx("specie-aggproof-ntx-generateblock");
  const int LAG = fx.LAG;
  std::string hh;
  const MintOutcome out = fx.node->GenerateBlock(OwnerId(1), {}, hh);
  BOOST_CHECK_MESSAGE(out == MintOutcome::AggPending,
                      "the mint is WITHHELD (no coverage) → AggPending; got outcome " << static_cast<int>(out));
  AssertWithheldMintStampsNtxThenConnects(*fx.node, LAG, 0);
}

BOOST_AUTO_TEST_CASE(reconsider_coverage_does_not_reverify_folded_history_and_adopts_verified) {
  using MintOutcome = specie::node::NodeContext::MintOutcome;
  F4Fixture fx("specie-aggproof-reconsider-no-reverify");
  const int LAG = fx.LAG;
  AcceptingVerifier v;
  fx.node->SetAggregateVerifier(&v);

  // Simulate producer-stored aggregates written directly to AggStore (without P2P adoption)
  // across LAG + 1 blocks past the ramp so coverage advances into the second window.
  const int K = LAG + 1;
  for (int h = 1; h <= LAG; ++h)
    fx.store(fx.at(h), {0xAA, static_cast<uint8_t>(h)});

  for (int i = 0; i < K; ++i) {
    BOOST_REQUIRE(fx.mint() == MintOutcome::Connected);
    const int cur = fx.node->Height();
    fx.store(fx.at(cur), {0xAA, static_cast<uint8_t>(cur)});
  }
  BOOST_REQUIRE_EQUAL(fx.node->Height(), LAG + K);
  // Only two window boundary aggregates needed verification (heights LAG and 2*LAG).
  BOOST_CHECK_LE(v.calls, 2);

  // Repeated ReconsiderCoverage calls must not re-verify historical blocks below the tip.
  const int calls_before = v.calls;
  {
    LOCK(::cs_main);
    fx.node->Chainstate().ReconsiderCoverage();
    fx.node->Chainstate().ReconsiderCoverage();
  }
  BOOST_CHECK_EQUAL(v.calls, calls_before);

  // Because AggproofVerdict adopted the verified active-branch ancestor into m_agg_active,
  // AggPullTarget sees current coverage and does not re-pull already-held aggregates.
  uint256 pull_target;
  int64_t pull_cov = -1;
  BOOST_CHECK(!fx.node->AggPullTarget(pull_target, pull_cov));
}

BOOST_AUTO_TEST_CASE(commit_aggregate_invalidates_verified_memo_and_forces_reverify) {
  using MintOutcome = specie::node::NodeContext::MintOutcome;
  F4Fixture fx("specie-aggproof-commit-invalidates-memo");
  const int LAG = fx.LAG;
  ScriptedVerifier v;
  v.rc_by_agg[{0x60, 0x0D}] = 0;
  v.rc_by_agg[{0xBA, 0xD0}] = 4;
  fx.node->SetAggregateVerifier(&v);

  // Verify and adopt height 2 so m_agg_verified_ancestors and m_agg_active both record it.
  const uint256 a2 = fx.at(2);
  BOOST_REQUIRE_EQUAL(fx.node->VerifyAndStoreAggregate(a2, std::vector<uint8_t>{0x60, 0x0D}), 0);
  BOOST_REQUIRE_EQUAL(v.seen.size(), 1u);

  // Height LAG + 1 (floor_h = 1 <= 2) connects without re-verifying.
  BOOST_REQUIRE(fx.mint() == MintOutcome::Connected);
  BOOST_REQUIRE_EQUAL(fx.node->Height(), LAG + 1);
  BOOST_CHECK_EQUAL(v.seen.size(), 1u);

  // Overwrite height 2 via CommitAggregate with unverified invalid bytes; this must drop the
  // memo and cursor entry so AggproofVerdict re-verifies the new bytes instead of vouching.
  BOOST_REQUIRE(fx.node->CommitAggregate(a2, std::vector<uint8_t>{0xBA, 0xD0}));

  // Height LAG + 2 (floor_h = 2) must re-verify {0xBA, 0xD0}, reject it, and erase the bad entry.
  BOOST_CHECK(fx.mint() != MintOutcome::Connected);
  BOOST_CHECK_EQUAL(fx.node->Height(), LAG + 1);
  BOOST_CHECK_EQUAL(v.seen.size(), 2u);
  BOOST_CHECK(v.verified({0xBA, 0xD0}));
  BOOST_CHECK(!fx.has(a2));
}

BOOST_AUTO_TEST_CASE(readopt_does_not_vouch_for_bytes_overwritten_during_verify) {
  using MintOutcome = specie::node::NodeContext::MintOutcome;
  F4Fixture fx("specie-aggproof-readopt-race");
  const int LAG = fx.LAG;
  const uint256 a2 = fx.at(2);

  struct RacingVerifier final : specie::consensus::fold::AggregateVerifier {
    specie::node::NodeContext* node{nullptr};
    uint256 target{};
    bool injected{false};
    std::vector<std::vector<uint8_t>> seen;
    int32_t Verify(uint32_t,
                   std::span<const uint8_t>,
                   uint64_t,
                   std::span<const uint8_t>,
                   std::span<const uint8_t>,
                   std::span<const uint8_t>,
                   std::span<const uint8_t> agg) override {
      std::vector<uint8_t> key(agg.begin(), agg.end());
      seen.push_back(key);
      if (!injected && key == std::vector<uint8_t>{0x60, 0x0D}) {
        injected = true;
        // Producer overwrites stored bytes while VerifyStoreAggImpl holds no cs_main lock.
        (void)node->CommitAggregate(target, std::vector<uint8_t>{0xBA, 0xD0});
        return 0;
      }
      return (key == std::vector<uint8_t>{0x60, 0x0D}) ? 0 : 4;
    }
  };

  RacingVerifier v;
  v.node = fx.node.get();
  v.target = a2;
  fx.node->SetAggregateVerifier(&v);

  // Stage {0x60, 0x0D} unverified (like a producer write), then trigger the already-held readopt
  // path via VerifyAndStoreAggregate; during off-lock verification, CommitAggregate replaces it
  // with invalid bytes {0xBA, 0xD0}.
  BOOST_REQUIRE(fx.node->CommitAggregate(a2, std::vector<uint8_t>{0x60, 0x0D}));
  BOOST_CHECK_EQUAL(fx.node->VerifyAndStoreAggregate(a2, std::vector<uint8_t>{0x60, 0x0D}),
                    specie::chainstate::AGG_ALREADY_HELD);
  BOOST_REQUIRE(v.injected);

  // VerifyStoreAggImpl must NOT have vouched for {0xBA, 0xD0}; connecting LAG + 2 (floor_h = 2)
  // must re-verify {0xBA, 0xD0}, reject it, and refuse to connect.
  BOOST_CHECK(fx.mint() != MintOutcome::Connected);
  BOOST_CHECK_EQUAL(fx.node->Height(), LAG);
  BOOST_CHECK(std::find(v.seen.begin(), v.seen.end(), std::vector<uint8_t>{0xBA, 0xD0}) != v.seen.end());
  BOOST_CHECK(!fx.has(a2));
}

BOOST_AUTO_TEST_CASE(unknown_ancestor_rc_distinct_and_offbranch_preserves_acquiring_target) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-agg-hyg-A";
  const auto dirB2 = std::filesystem::temp_directory_path() / "specie-agg-hyg-B2";
  const auto dirB3 = std::filesystem::temp_directory_path() / "specie-agg-hyg-B3";
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB2);
  std::filesystem::remove_all(dirB3);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);

  const auto forkB2 = BuildBranchOwned(*params, dirB2, LAG + 6, 2);
  const auto forkB3 = BuildBranchOwned(*params, dirB3, LAG + 8, 3);

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  BOOST_REQUIRE(A.MineTo(LAG + 4));

  // Unknown ancestor returns AGG_UNKNOWN_ANCESTOR, distinct from VERIFIER_UNAVAILABLE.
  uint256 bogus;
  std::memset(bogus.data(), 0x5A, 32);
  const int32_t unk_rc = A.VerifyAndStoreAggregate(bogus, std::vector<uint8_t>{0x01});
  BOOST_CHECK_EQUAL(unk_rc, specie::chainstate::AGG_UNKNOWN_ANCESTOR);
  BOOST_CHECK_NE(unk_rc, specie::consensus::fold::VERIFIER_UNAVAILABLE);

  const uint256 a_cov = WITH_LOCK(::cs_main, return A.Chainstate().ActiveTip()->GetAncestor(4)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a_cov, std::vector<uint8_t>{0x10}), 0);
  A.SetAggproofEnforce(true);

  for (const auto& blk : forkB2)
    A.SubmitBlock(blk);
  for (const auto& blk : forkB3)
    A.SubmitBlock(blk);

  CBlockHeader b2_hdr, b3_hdr;
  BOOST_REQUIRE(b2_hdr.Deserialize(forkB2.back().data(), CBlockHeader::HEADER_SIZE));
  BOOST_REQUIRE(b3_hdr.Deserialize(forkB3.back().data(), CBlockHeader::HEADER_SIZE));
  const uint256 b2_tip = b2_hdr.GetHash();
  const uint256 b3_tip = b3_hdr.GetHash();

  const uint256 b3_cov2 =
      WITH_LOCK(::cs_main, return A.Chainstate().LookupBlockIndex(b3_tip)->GetAncestor(2)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(b3_cov2, std::vector<uint8_t>{0x11}), 0);
  BOOST_REQUIRE_EQUAL(A.CoverageForAnnouncement(b3_tip), 2);

  // An unrelated weaker side-branch aggregate must not overwrite m_agg_acquiring on B3.
  const uint256 b2_cov4 =
      WITH_LOCK(::cs_main, return A.Chainstate().LookupBlockIndex(b2_tip)->GetAncestor(4)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(b2_cov4, std::vector<uint8_t>{0x12}), 0);
  BOOST_CHECK_EQUAL(A.CoverageForAnnouncement(b3_tip), 2);

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB2);
  std::filesystem::remove_all(dirB3);
}

BOOST_AUTO_TEST_CASE(already_held_aggregate_is_readopted_and_reorg_rederives_agg_active) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-agg-readopt-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-agg-readopt-B";
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);

  const auto forkB = BuildBranchOwned(*params, dirB, LAG + 6, 2);

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  BOOST_REQUIRE(A.MineTo(LAG + 4));

  const uint256 a_cov = WITH_LOCK(::cs_main, return A.Chainstate().ActiveTip()->GetAncestor(LAG + 2)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a_cov, std::vector<uint8_t>{0x10}), 0);
  BOOST_REQUIRE_EQUAL(A.AggActiveHeightForTest(), LAG + 2);
  A.SetAggproofEnforce(true);

  for (const auto& blk : forkB)
    A.SubmitBlock(blk);
  BOOST_REQUIRE_EQUAL(A.Height(), LAG + 4);

  CBlockHeader b_hdr;
  BOOST_REQUIRE(b_hdr.Deserialize(forkB.back().data(), CBlockHeader::HEADER_SIZE));
  const uint256 b_tip = b_hdr.GetHash();
  const uint256 b_cov =
      WITH_LOCK(::cs_main, return A.Chainstate().LookupBlockIndex(b_tip)->GetAncestor(LAG)->GetBlockHash());

  // Seed B's aggregate on disk without adopting it (as after restart or branch switch).
  BOOST_REQUIRE(A.AggStore() && A.AggStore()->Write(b_cov, std::vector<uint8_t>{0x22}));
  BOOST_REQUIRE_EQUAL(A.CoverageForAnnouncement(b_tip), -1);

  // Re-receiving b_cov returns AGG_ALREADY_HELD, verifies+adopts it, switches tip to B,
  // and UpdateForReorg re-derives m_agg_active onto B@LAG (even though old A@LAG+2 was higher).
  const int32_t rc = A.VerifyAndStoreAggregate(b_cov, std::vector<uint8_t>{0x22});
  BOOST_CHECK_EQUAL(rc, specie::chainstate::AGG_ALREADY_HELD);
  BOOST_CHECK_EQUAL(A.Height(), LAG + 6);
  BOOST_CHECK_EQUAL(A.AggActiveHeightForTest(), LAG);

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
}

BOOST_AUTO_TEST_CASE(failed_reorg_coverage_gate_does_not_clobber_active_aggregate) {
  const auto dirA = std::filesystem::temp_directory_path() / "specie-agg-failed-reorg-A";
  const auto dirB = std::filesystem::temp_directory_path() / "specie-agg-failed-reorg-B";
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);

  // Branch B has height LAG + 5 (heavier than A@(LAG+4)). Corrupt stateRoot on B@(LAG+3)
  // (re-linking hashPrevBlock on B@(LAG+4..LAG+5), PoW checks skipped) so the reorg connects
  // B@1..B@(LAG+2) (invoking PassesCoverageGate on branch B for B@(LAG+1..LAG+2) and verifying
  // B@LAG mid-reorg), then fails ConnectTip on B@(LAG+3). Because B@(LAG+2) has less work than
  // A@(LAG+4), ActivateBestChain rolls all the way back to A@(LAG+4) (new_tip == old_tip,
  // skipping UpdateForReorg).
  auto forkB = BuildBranchOwned(*params, dirB, LAG + 5, 2);
  {
    const size_t bad_idx = static_cast<size_t>(LAG + 2);  // 0-based -> height LAG + 3
    CBlockHeader bh;
    BOOST_REQUIRE(bh.Deserialize(forkB[bad_idx].data(), CBlockHeader::HEADER_SIZE));
    bh.stateRoot.begin()[0] ^= 0x01;
    auto ser = bh.Serialize();
    std::memcpy(forkB[bad_idx].data(), ser.data(), CBlockHeader::HEADER_SIZE);
    uint256 prev = bh.GetHash();
    for (size_t i = bad_idx + 1; i < forkB.size(); ++i) {
      CBlockHeader ch;
      BOOST_REQUIRE(ch.Deserialize(forkB[i].data(), CBlockHeader::HEADER_SIZE));
      ch.hashPrevBlock = prev;
      auto cser = ch.Serialize();
      std::memcpy(forkB[i].data(), cser.data(), CBlockHeader::HEADER_SIZE);
      prev = ch.GetHash();
    }
  }

  specie::node::NodeContext A(*params, dirA);
  BOOST_REQUIRE(A.Startup());
  WITH_LOCK(::cs_main, A.Chainstate().TestSetSkipPoWChecks(true));
  AcceptingVerifier accepting;
  A.SetAggregateVerifier(&accepting);
  BOOST_REQUIRE(A.MineTo(LAG + 4));

  const std::string a_tip_hex = A.BestBlockHashHex();
  const uint256 a_cov = WITH_LOCK(::cs_main, return A.Chainstate().ActiveTip()->GetAncestor(LAG + 2)->GetBlockHash());
  BOOST_REQUIRE_EQUAL(A.VerifyAndStoreAggregate(a_cov, std::vector<uint8_t>{0x10}), 0);
  BOOST_REQUIRE_EQUAL(A.AggActiveHeightForTest(), LAG + 2);
  A.SetAggproofEnforce(true);

  // Submit B@1..B@(LAG+4) while no B aggregate is stored so the active tip stays on A.
  for (size_t i = 0; i + 1 < forkB.size(); ++i)
    A.SubmitBlock(forkB[i]);
  BOOST_REQUIRE_EQUAL(A.BestBlockHashHex(), a_tip_hex);

  // Write B@LAG's aggregate directly to AggStore (unadopted) so the coverage gate verifies it
  // mid-reorg while ActiveTip() is temporarily on branch B (connecting B@(LAG+1)..B@(LAG+2)).
  CBlockHeader b_penult;
  BOOST_REQUIRE(b_penult.Deserialize(forkB[forkB.size() - 2].data(), CBlockHeader::HEADER_SIZE));
  const uint256 b_cov =
      WITH_LOCK(::cs_main,
                return A.Chainstate().LookupBlockIndex(b_penult.GetHash())->GetAncestor(LAG)->GetBlockHash());
  BOOST_REQUIRE(A.AggStore() && A.AggStore()->Write(b_cov, std::vector<uint8_t>{0x22}));

  A.SubmitBlock(forkB.back());

  BOOST_CHECK_EQUAL(A.Height(), LAG + 4);
  BOOST_CHECK_EQUAL(A.BestBlockHashHex(), a_tip_hex);
  BOOST_CHECK_MESSAGE(A.AggActiveHeightForTest() == LAG + 2,
                      "failed reorg must not clobber m_agg_active onto the failed branch; got "
                          << A.AggActiveHeightForTest());
  uint256 pull_target;
  int64_t pull_cov = -1;
  BOOST_CHECK_MESSAGE(!A.AggPullTarget(pull_target, pull_cov),
                      "active branch A must still recognize its own coverage after the failed reorg");

  A.SetAggregateVerifier(nullptr);
  A.SetAggproofEnforce(false);
  std::filesystem::remove_all(dirA);
  std::filesystem::remove_all(dirB);
}

BOOST_AUTO_TEST_SUITE_END()
