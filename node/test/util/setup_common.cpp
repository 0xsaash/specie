// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of the shared test fixtures declared in setup_common.h.
// BasicTestingSetup sets up a deterministic RNG, a temp datadir on both the fixture args and the
// global args, base and chain params, trace logging and net-global reset. TestingSetup wraps the
// live SpecieRegTestingSetup node graph and points m_node into it, so net suites get a populated
// NodeContext. Teardown restores globals (log state, mock clock, args) so fixtures do not leak.

#include <test/util/setup_common.h>

#include <test/util/net.h>
#include "specie_net_testing_setup.h"

#include <chainstate/chainparams.hpp>
#include <chainparams.h>
#include <chainparamsbase.h>
#include <logging.h>
#include <net.h>
#include <netbase.h>
#include <uint256.h>
#include <validation.h>
#include <util/chaintype.h>
#include <util/fs.h>
#include <util/time.h>

#include <atomic>
#include <cstdint>
#include <string>
#include <system_error>

void BasicTestingSetup::SeedRandomForTest(SeedRand seed) {
  SeedRandomStateForTest(seed);
  m_rng.Reseed(GetRandHash());
}

BasicTestingSetup::BasicTestingSetup(ChainType chainType, TestOpts opts) : m_rng(true) {
  SeedRandomForTest(SeedRand::FIXED_SEED);

  static std::atomic<uint64_t> g_counter{0};
  m_path_root = std::filesystem::temp_directory_path() / ("specie-ut-" + std::to_string(g_counter.fetch_add(1)));
  std::error_code ec;
  std::filesystem::remove_all(m_path_root, ec);
  std::filesystem::create_directories(m_path_root);

  const std::string datadir_arg{fs::PathToString(m_path_root)};
  const bool select_chain{chainType != ChainType::MAIN};
  m_args.ForceSetArg("-datadir", datadir_arg);
  gArgs.ForceSetArg("-datadir", datadir_arg);
  if (select_chain) {
    m_args.ForceSetArg("-chain", ChainTypeToString(chainType));
    gArgs.ForceSetArg("-chain", ChainTypeToString(chainType));
  }
  for (const char* a : opts.extra_args) {
    const std::string s{a};
    const auto eq = s.find('=');
    if (eq == std::string::npos)
      gArgs.ForceSetArg(s, "1");
    else
      gArgs.ForceSetArg(s.substr(0, eq), s.substr(eq + 1));
  }
  fLogIPs = gArgs.GetBoolArg("-logips", false);

  m_args.ClearPathCache();
  gArgs.ClearPathCache();
  m_node.args = &gArgs;

  SelectBaseParams(select_chain ? chainType : ChainType::REGTEST);
  {
    auto regtest = specie::chainstate::ChainParams::CreateRegTest();
    SetGlobalChainParams(MakeSpecieChainParams(*regtest));
  }
  std::filesystem::create_directories(m_args.GetDataDirNet());

  LogInstance().DisconnectTestLogger();
  LogInstance().m_print_to_console = false;
  LogInstance().m_print_to_file = false;
  LogInstance().SetLogLevel(BCLog::Level::Trace);
  LogInstance().EnableCategory(BCLog::LogFlags::ALL);
  LogInstance().StartLogging();

  fDiscover = true;
  fListen = true;
  g_reachable_nets.Reset();
  ClearLocal();
}

BasicTestingSetup::~BasicTestingSetup() {
  LogInstance().DisconnectTestLogger();
  fLogIPs = false;
  SetMockTime(0s);
  gArgs.ClearArgs();
  std::error_code ec;
  std::filesystem::remove_all(m_path_root, ec);
}

TestingSetup::TestingSetup(ChainType chainType, TestOpts opts) : BasicTestingSetup(chainType, opts) {
  m_specie = std::make_unique<specie::test::SpecieRegTestingSetup>(m_path_root);

  m_node.connman = m_specie->connman.get();
  m_node.peerman = m_specie->peerman.get();
  m_node.banman = &m_specie->banman;
  m_node.addrman = &m_specie->addrman;
  m_node.mempool = &m_specie->mempool;
  m_node.warnings = &m_specie->warnings;
  m_node.chainman = m_specie->chainman.get();
  m_node.validation_signals = &m_specie->signals;
  m_node.netgroupman = &m_specie->netgroup;
  m_node.unode = m_specie->node.get();
}

TestingSetup::~TestingSetup() {
  m_specie.reset();
}
