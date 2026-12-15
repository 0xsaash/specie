// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Shared Boost test fixtures.
//
// BasicTestingSetup is the light fixture: temp datadir, args, deterministic RNG, base and chain
// params, trace logging and a NodeContext with only args wired. TestingSetup is the heavy fixture:
// it adds the full node graph (chainstate, mempool, peer manager, signals) through
// SpecieRegTestingSetup and points m_node into it. RegTestingSetup is an alias, since the test node
// is regtest-only.
//
// A translation unit including this header must be compiled with the p2p shim include directory
// before src and the rpc shim directory on the path, so <node/context.h> resolves to the shim.
#ifndef SPECIE_TEST_UTIL_SETUP_COMMON_H
#define SPECIE_TEST_UTIL_SETUP_COMMON_H

#include <test/util/random.h>

#include <common/args.h>
#include <key.h>
#include <node/context.h>
#include <random.h>
#include <util/chaintype.h>
#include <util/signalinterrupt.h>

#include <filesystem>
#include <memory>
#include <vector>

namespace specie::test {
struct SpecieRegTestingSetup;
}

// Fixture options; only extra_args takes effect, the rest are accepted so suites still compile.
struct TestOpts {
  std::vector<const char*> extra_args{};
  bool coins_db_in_memory{true};
  bool block_tree_db_in_memory{true};
  bool setup_net{true};
  bool setup_validation_interface{true};
  bool min_validation_cache{false};
};

// Light fixture: temp datadir, args, RNG, params and logging, with no node graph.
struct BasicTestingSetup {
  ECC_Context m_ecc_context;
  ArgsManager m_args;
  node::NodeContext m_node;
  FastRandomContext m_rng;
  std::filesystem::path m_path_root;
  util::SignalInterrupt m_interrupt;

  void SeedRandomForTest(SeedRand seed);
  explicit BasicTestingSetup(ChainType chainType = ChainType::REGTEST, TestOpts opts = {});
  ~BasicTestingSetup();
};

// Heavy fixture: the light fixture plus a live node graph wired into m_node.
struct TestingSetup : public BasicTestingSetup {
  std::unique_ptr<specie::test::SpecieRegTestingSetup> m_specie;

  explicit TestingSetup(ChainType chainType = ChainType::REGTEST, TestOpts opts = {});
  ~TestingSetup();
};

using RegTestingSetup = TestingSetup;

#endif
