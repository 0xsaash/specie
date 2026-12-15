// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// aggproof_produce_tests: rule:aggproof production cases that use the mock proof path.
//
// Real -prove and -provemock both run the stateless producer machine (ProduceBundleUpTo over
// IStatelessFold). These tests cover the -provemock vertical slice and the no-producer safety stop,
// exercising EnableMockProof and the enforce gate.
//
// Driver invariants live in the stateless suites: reorg_sim_tests (reorg, resume, restart),
// node_producer_env_tests (cursor and coverage contiguity, halt-withhold-then-adopt),
// producer_trailing_tests (rewind, refold, pruned-journal stall) and node_fold_client_tests
// (bundle framing).

#include <node/node_context.hpp>
#include <chainstate/chainparams.hpp>
#include <consensus/consensus_constants.h>

#include <boost/test/unit_test.hpp>

#include <filesystem>

namespace {
namespace fs = std::filesystem;
}

BOOST_AUTO_TEST_SUITE(aggproof_produce)

BOOST_AUTO_TEST_CASE(provemock_mines_through_the_gate) {
  const fs::path dir = fs::temp_directory_path() / "specie-provemock";
  fs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  BOOST_REQUIRE(node.EnableMockProof());
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const int T = LAG + 3;
  BOOST_REQUIRE_MESSAGE(node.MineTo(T), "mock aggregate satisfies the enforce gate → mines through");
  BOOST_CHECK_EQUAL(node.Height(), T);

  node.WaitForProducerIdle();
  BOOST_CHECK_MESSAGE(node.CoverageHeight() >= T - LAG,
                      "provemock production covered the chain to >= T - AGG_LAG (" << (T - LAG) << "); got "
                                                                                   << node.CoverageHeight());

  node.SetAggproofEnforce(false);
  fs::remove_all(dir);
}

// SAFETY: the mock is not a proof, so EnableMockProof must REFUSE off regtest — a mainnet node must run the
BOOST_AUTO_TEST_CASE(provemock_refused_off_regtest) {
  const fs::path dir = fs::temp_directory_path() / "specie-provemock-main";
  fs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateMainNet();
  specie::node::NodeContext node(*params, dir);
  BOOST_CHECK_MESSAGE(!node.EnableMockProof(), "the mock must be refused on mainnet (not a proof path)");
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(no_producer_stops_the_miner_instead_of_hanging) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggproof-noprod";
  fs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggproofEnforce(true);

  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(LAG));

  BOOST_CHECK_MESSAGE(!node.MineTo(LAG + 1),
                      "with the gate on and no producer, MineTo must stop rather than spin waiting for coverage "
                      "that nothing local can supply");
  BOOST_CHECK_EQUAL(node.Height(), LAG);

  node.SetAggproofEnforce(false);
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
