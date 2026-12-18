// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that a coverage-driven activation runs the same post-connect bookkeeping as every other
// ActivateBestChain path. A relayed aggregate that unblocks a withheld block must trigger
// UpdateForReorg, the sole driver of tx-location indexing (GetConfirmedTx), mempool updates, the
// producer cursor and the -servemembership frontier. The test checks the block enters the session
// index (IndexedBlockCount) when it connects, not just that the tip advances. A second test checks
// that DisconnectTip drives the frontier follower back, and that ServeMembership returns health,
// proof and height under one lock. No real proof is used: a regtest MockAggregateVerifier accepts
// a deterministic sentinel.
#include <node/node_context.hpp>
#include <node/frontier_follower.hpp>
#include <chainstate/block.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/genesis_roots.h>
#include <consensus/fold/mock_aggregate.hpp>
#include <tx/transaction.hpp>

#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <span>
#include <string>
#include <vector>

using specie::tx::Word;
using O = specie::chainstate::BlockSubmitOutcome;
namespace fs = std::filesystem;

namespace {

std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> b(h.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = static_cast<uint8_t>(std::stoi(h.substr(2 * i, 2), nullptr, 16));
  return b;
}
std::vector<uint8_t> Reversed(std::vector<uint8_t> v) {
  std::reverse(v.begin(), v.end());
  return v;
}

uint256 IdFromDisplayHex(const std::string& disp) {
  const std::vector<uint8_t> in = Reversed(FromHex(disp));
  return uint256(std::span<const unsigned char>(in.data(), in.size()));
}

Word Owner() {
  Word w{};
  w[0] = 0x11;
  return w;
}

void GrindTemplate(std::vector<uint8_t>& blk) {
  auto p = specie::chainstate::ChainParams::CreateRegTest();
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
  bool found = false;
  uint256 s;
  for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
    h.nNonce = static_cast<uint32_t>(n);
    if (specie::consensus::CheckProofOfWork(h, h.nBits, *p, specie::crypto::POWVerifyMode::MINING, &s)) {
      found = true;
      break;
    }
  }
  BOOST_REQUIRE(found);
  const auto ser = h.Serialize();
  std::copy(ser.begin(), ser.end(), blk.begin());
}

}

BOOST_AUTO_TEST_SUITE(coverage_reorg_bookkeeping)

BOOST_AUTO_TEST_CASE(coverage_driven_connect_indexes_the_block) {
  const fs::path dir = fs::temp_directory_path() / "specie-coverage-reorg-bookkeeping";
  fs::remove_all(dir);

  specie::consensus::fold::MockAggregateVerifier verifier;

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  // spec: rule:aggproof
  node.SetAggregateVerifier(&verifier);
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE_MESSAGE(node.MineTo(LAG), "heights 1..AGG_LAG are exempt and connect with no producer");
  BOOST_REQUIRE_EQUAL(node.Height(), LAG);

  auto bytes = node.AssembleTemplateBlockBytes(Owner());
  BOOST_REQUIRE(bytes.has_value());
  GrindTemplate(*bytes);

  const O withheld = node.SubmitBlock(*bytes);
  BOOST_REQUIRE_MESSAGE(withheld == O::AGG_PENDING,
                        "the first block above the ramp must be WITHHELD for want of coverage (outcome "
                            << static_cast<int>(withheld) << ")");
  BOOST_REQUIRE_EQUAL(node.Height(), LAG);

  const std::size_t indexed_withheld = node.IndexedBlockCount();

  const std::string A_disp = *node.BlockHashAtHeightHex(1);
  const auto Ainfo = node.GetBlockHeaderInfo(A_disp);
  BOOST_REQUIRE(Ainfo.found);
  const std::vector<uint8_t> A_header = FromHex(Ainfo.header_hex);
  const auto groot = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> gid = Reversed(FromHex(*node.BlockHashAtHeightHex(0)));
  const auto sentinel = specie::consensus::fold::MockAggregateSentinel(A_header, groot, gid);
  const std::vector<uint8_t> agg(sentinel.begin(), sentinel.end());

  const uint256 a_id = IdFromDisplayHex(A_disp);
  const int32_t rc = node.VerifyAndStoreAggregate(a_id, agg);
  BOOST_REQUIRE_MESSAGE(rc == 0, "the mock verifier accepts the correct sentinel (rc " << rc << ")");

  BOOST_REQUIRE_MESSAGE(node.Height() == LAG + 1,
                        "delivering A's aggregate must connect the withheld block (coverage-driven activation)");
  {
    CBlockHeader wh;
    BOOST_REQUIRE(wh.Deserialize(bytes->data(), CBlockHeader::HEADER_SIZE));
    BOOST_CHECK_EQUAL(node.BestBlockHashHex(), wh.GetHash().ToString());
  }

  BOOST_CHECK_MESSAGE(node.IndexedBlockCount() == indexed_withheld + 1,
                      "a coverage-connected block must enter the session index ("
                          << indexed_withheld << " -> " << node.IndexedBlockCount()
                          << ") — UpdateForReorg must run on the coverage-driven activation path, "
                             "exactly as it does on every other ActivateBestChain path");

  node.SetAggregateVerifier(nullptr);
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(disconnect_tip_reconciles_the_frontier_follower) {
  const fs::path dir = fs::temp_directory_path() / "specie-n3-f3-disconnect-frontier";
  fs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  node.SetServeMembership(true);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.Frontier());

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int T = LAG + 3;
  node.SetAggproofEnforce(false);
  BOOST_REQUIRE(node.MineTo(T));
  BOOST_REQUIRE_EQUAL(node.Height(), T);
  BOOST_REQUIRE_EQUAL(node.Frontier()->Height(), T - LAG);

  BOOST_REQUIRE(node.DisconnectTip());
  BOOST_REQUIRE_EQUAL(node.Height(), T - 1);
  BOOST_CHECK_MESSAGE(
      node.Frontier()->Height() == (T - 1) - LAG,
      "DisconnectTip must drive the frontier follower back across the disconnect (was serving above the tip)");

  specie::ledger::MembershipProof p;
  int64_t h = -1;
  BOOST_CHECK(node.Frontier()->ServeMembership(Owner().data(), p, h) ==
              specie::node::FrontierFollower::ProofOutcome::Ok);
  BOOST_CHECK_MESSAGE(h == node.Frontier()->Height(),
                      "ServeMembership returns the height its proof is folded against (single lock hold)");
  BOOST_CHECK_EQUAL(h, static_cast<int64_t>((T - 1) - LAG));

  BOOST_REQUIRE(node.DisconnectTip());
  BOOST_REQUIRE_EQUAL(node.Height(), T - 2);
  BOOST_CHECK_EQUAL(node.Frontier()->Height(), (T - 2) - LAG);

  node.SetServeMembership(false);
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(submit_block_invalid_child_runs_reorg_effects_when_parent_activates) {
  const fs::path base = fs::temp_directory_path() / "specie-submit-invalid-child-reorg";
  fs::remove_all(base);

  specie::consensus::fold::MockAggregateVerifier verifier;
  auto params = specie::chainstate::ChainParams::CreateRegTest();

  specie::node::NodeContext node(*params, base / "node");
  node.SetServeMembership(true);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.Frontier());
  node.SetAggregateVerifier(&verifier);
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  // Build the ramp (1..LAG), P1 (LAG+1), and invalid child X (LAG+2) with real PoW on a scratch
  // node, then replay 1..LAG onto the node under test.
  specie::node::NodeContext scratch(*params, base / "scratch");
  BOOST_REQUIRE(scratch.Startup());
  scratch.SetAggproofEnforce(false);
  for (int h = 1; h <= LAG; ++h) {
    auto b = scratch.AssembleTemplateBlockBytes(Owner());
    BOOST_REQUIRE(b.has_value());
    GrindTemplate(*b);
    BOOST_REQUIRE(scratch.SubmitBlock(*b) == O::CONNECTED);
    BOOST_REQUIRE(node.SubmitBlock(*b) == O::CONNECTED);
  }
  BOOST_REQUIRE_EQUAL(node.Height(), LAG);
  BOOST_REQUIRE_EQUAL(node.Frontier()->Height(), 0);

  auto p1 = scratch.AssembleTemplateBlockBytes(Owner());
  BOOST_REQUIRE(p1.has_value());
  GrindTemplate(*p1);
  BOOST_REQUIRE(scratch.SubmitBlock(*p1) == O::CONNECTED);

  auto x = scratch.AssembleTemplateBlockBytes(Owner());
  BOOST_REQUIRE(x.has_value());
  BOOST_REQUIRE(x->size() > 80 + 48);
  (*x)[80] ^= 0xFF;
  GrindTemplate(*x);

  CBlockHeader p1_hdr, x_hdr;
  BOOST_REQUIRE(p1_hdr.Deserialize(p1->data(), CBlockHeader::HEADER_SIZE));
  BOOST_REQUIRE(x_hdr.Deserialize(x->data(), CBlockHeader::HEADER_SIZE));

  BOOST_REQUIRE(node.SubmitBlock(*p1) == O::AGG_PENDING);
  BOOST_REQUIRE_EQUAL(node.Height(), LAG);

  const auto groot = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> gid = Reversed(FromHex(*node.BlockHashAtHeightHex(0)));
  auto commit_mock_agg = [&](int h) {
    const std::string disp = *node.BlockHashAtHeightHex(h);
    const auto info = node.GetBlockHeaderInfo(disp);
    BOOST_REQUIRE(info.found);
    const auto sentinel = specie::consensus::fold::MockAggregateSentinel(FromHex(info.header_hex), groot, gid);
    const std::vector<uint8_t> agg(sentinel.begin(), sentinel.end());
    BOOST_REQUIRE(node.CommitAggregate(IdFromDisplayHex(disp), agg));
  };
  // Commit aggregates for A@1 and A@2 without activating (simulates the producer commit window).
  commit_mock_agg(1);
  commit_mock_agg(2);
  BOOST_REQUIRE_EQUAL(node.Height(), LAG);

  const std::size_t indexed_before = node.IndexedBlockCount();
  const O res = node.SubmitBlock(*x);
  BOOST_CHECK_MESSAGE(res == O::INVALID,
                      "child X with corrupt stateRoot must return INVALID (got " << static_cast<int>(res) << ")");
  BOOST_CHECK_EQUAL(node.Height(), LAG + 1);
  BOOST_CHECK_EQUAL(node.BestBlockHashHex(), p1_hdr.GetHash().ToString());
  BOOST_CHECK_MESSAGE(node.IndexedBlockCount() == indexed_before + 1,
                      "SubmitBlock returning INVALID after moving the tip to P1 must still run UpdateForReorg "
                      "(session index "
                          << indexed_before << " -> " << node.IndexedBlockCount() << ")");
  BOOST_CHECK_MESSAGE(node.Frontier()->Height() == 1,
                      "frontier follower must advance when SubmitBlock moves the tip before returning INVALID");

  node.SetAggregateVerifier(nullptr);
  node.SetServeMembership(false);
  fs::remove_all(base);
}

BOOST_AUTO_TEST_SUITE_END()
