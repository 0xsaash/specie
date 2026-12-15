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

BOOST_AUTO_TEST_SUITE_END()
