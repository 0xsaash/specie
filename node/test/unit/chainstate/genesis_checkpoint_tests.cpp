// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Check fresh startup and restart when the genesis coin-state checkpoint cannot be written.
#if defined(__linux__)
#include <chainstate/chainparams.hpp>
#include <node/node_context.hpp>
#include <storage/block_db.hpp>
#include <test/util/setup_common.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <cerrno>
#include <filesystem>
#include <string>
#include <unistd.h>

namespace {
struct FailCoinLogWrite {
  explicit FailCoinLogWrite(const std::filesystem::path& dir) : directory(dir) { active = this; }
  ~FailCoinLogWrite() { active = nullptr; }
  const std::filesystem::path directory;
  bool hit{false};
  static inline thread_local FailCoinLogWrite* active{nullptr};
};
}

extern "C" ssize_t __real_write(int fd, const void* data, size_t count);
extern "C" ssize_t __wrap_write(int fd, const void* data, size_t count) {
  if (auto* fault = FailCoinLogWrite::active) {
    std::error_code ec;
    const auto file = std::filesystem::read_symlink("/proc/self/fd/" + std::to_string(fd), ec);
    // On a fresh database the genesis checkpoint is the first write to the LevelDB log.
    if (!ec && file.parent_path() == fault->directory && file.extension() == ".log") {
      fault->hit = true;
      errno = ENOSPC;
      return -1;
    }
  }
  return __real_write(fd, data, count);
}

BOOST_FIXTURE_TEST_SUITE(genesis_checkpoint, BasicTestingSetup)

BOOST_AUTO_TEST_CASE(failed_checkpoint_leaves_no_committed_genesis_and_can_retry) {
  const auto dir = std::filesystem::canonical(m_path_root);
  const auto params = specie::chainstate::ChainParams::CreateRegTest();
  {
    specie::node::NodeContext node(*params, dir);
    FailCoinLogWrite fault(dir / "coinstate");
    BOOST_CHECK(!node.Startup());
    BOOST_REQUIRE(fault.hit);
  }
  {
    specie::storage::BlockDB db(dir / "blockdb", false, false);
    BOOST_CHECK(!db.HasTipKey());
    BOOST_CHECK(!db.AnyIndexEntry());
  }
  {
    specie::node::NodeContext retry(*params, dir);
    BOOST_REQUIRE(retry.Startup());
    specie::storage::TipPointer tip{};
    BOOST_REQUIRE(retry.Db().ReadTip(tip));
    BOOST_CHECK_EQUAL(tip.height, 0U);
    BOOST_CHECK(std::ranges::equal(tip.hash, params->GenesisBlock().GetHash()));
    BOOST_CHECK(tip.root == retry.EnginePersistedRoot());
  }
  specie::node::NodeContext reopened(*params, dir);
  BOOST_REQUIRE(reopened.Startup());
  BOOST_CHECK_EQUAL(reopened.BestBlockHashHex(), params->GenesisBlock().GetHash().ToString());
}

BOOST_AUTO_TEST_SUITE_END()
#endif
