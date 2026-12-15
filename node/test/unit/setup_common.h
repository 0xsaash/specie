// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Shared fixtures for the unified specie_unit_tests Boost binary, analogous to Bitcoin's
// test/util/setup_common.h. Two fixtures are provided.
//
// BasicSpecieSetup: a fresh temporary datadir and no node. For transport-only or pure
// data-structure suites (netbase, addrman, serialization).
// RegTestSpecieSetup: a fresh datadir plus the full node graph (chain state manager, coin state,
// body store, test connection manager and peer manager) via SpecieRegTestingSetup. For P2P and
// chainstate suites that need a live node.
//
// Translation units including this header must put src/p2p/shim before src in the include order;
// the specie_unit_tests target sets this for the whole binary.
#ifndef SPECIE_TEST_UNIT_SETUP_COMMON_H
#define SPECIE_TEST_UNIT_SETUP_COMMON_H

#include "util/specie_net_testing_setup.h"

#include <atomic>
#include <cstdint>
#include <filesystem>
#include <string>
#include <system_error>

namespace specie::test {

inline std::filesystem::path FreshTestDir(const char* tag) {
  static std::atomic<uint64_t> g_counter{0};
  auto dir = std::filesystem::temp_directory_path() /
             ("specie-ut-" + std::string(tag) + "-" + std::to_string(g_counter.fetch_add(1)));
  std::error_code ec;
  std::filesystem::remove_all(dir, ec);
  std::filesystem::create_directories(dir);
  return dir;
}

struct BasicSpecieSetup {
  std::filesystem::path datadir;
  BasicSpecieSetup() : datadir(FreshTestDir("basic")) {}
  ~BasicSpecieSetup() {
    std::error_code ec;
    std::filesystem::remove_all(datadir, ec);
  }
};

struct RegTestSpecieSetup {
  std::filesystem::path datadir;
  SpecieRegTestingSetup net;
  RegTestSpecieSetup() : datadir(FreshTestDir("regtest")), net(datadir) {}
  ~RegTestSpecieSetup() {
    std::error_code ec;
    std::filesystem::remove_all(datadir, ec);
  }
};

}

#endif
