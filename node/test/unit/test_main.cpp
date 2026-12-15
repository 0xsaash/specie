// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Entry translation unit for specie_unit_tests, the single unified Boost.Test binary.
// This is the only TU that includes the header-only Boost.Test runtime; every other suite includes
// only the declarations header. No compiled Boost library is linked.
// It gives each process a private TMPDIR (specie-utroot-<pid>) so parallel test processes cannot
// collide on fixed-name datadirs, and sweeps leftover specie-* directories after every test case
// to bound disk use. It also defines the command-line passthrough hooks that vendored suites expect.

#define BOOST_TEST_MODULE Specie Unit Test Suite

#include <boost/test/included/unit_test.hpp>

#include <cstdlib>
#include <filesystem>
#include <functional>
#include <string>
#include <system_error>
#include <unistd.h>
#include <vector>

namespace {
std::filesystem::path g_private_tmp;

void SweepPrivateTmpDirs() {
  if (g_private_tmp.empty())
    return;
  std::error_code ec;
  for (std::filesystem::directory_iterator it(g_private_tmp, ec), end; !ec && it != end; it.increment(ec)) {
    std::error_code is_dir_ec;
    if (!it->is_directory(is_dir_ec) || is_dir_ec)
      continue;
    const std::string name = it->path().filename().string();
    if (name.rfind("specie-", 0) == 0 || name.rfind("specie-", 0) == 0) {
      std::error_code rm_ec;
      std::filesystem::remove_all(it->path(), rm_ec);
    }
  }
}

class TempDirSweeper : public boost::unit_test::test_observer {
public:
  void test_unit_finish(boost::unit_test::test_unit const& tu, unsigned long) override {
    if (tu.p_type == boost::unit_test::TUT_CASE)
      SweepPrivateTmpDirs();
  }
};

struct TempDirSweeperFixture {
  TempDirSweeperFixture() {
    std::error_code ec;
    const auto base = std::filesystem::temp_directory_path(ec);
    if (!ec) {
      auto root = base / ("specie-utroot-" + std::to_string(static_cast<long>(::getpid())));
      std::filesystem::remove_all(root, ec);
      std::filesystem::create_directories(root, ec);
      if (std::filesystem::exists(root)) {
        g_private_tmp = root;
        const std::string s = root.string();
        ::setenv("TMPDIR", s.c_str(), 1);
        ::setenv("TMP", s.c_str(), 1);
        ::setenv("TEMP", s.c_str(), 1);
      }
    }
    boost::unit_test::framework::register_observer(m_sweeper);
  }
  ~TempDirSweeperFixture() {
    boost::unit_test::framework::deregister_observer(m_sweeper);
    if (!g_private_tmp.empty()) {
      std::error_code ec;
      std::filesystem::remove_all(g_private_tmp, ec);
    }
  }
  TempDirSweeper m_sweeper;
};
}

BOOST_TEST_GLOBAL_FIXTURE(TempDirSweeperFixture);

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
  std::vector<const char*> args;
  for (int i = 1; i < boost::unit_test::framework::master_test_suite().argc; ++i) {
    args.push_back(boost::unit_test::framework::master_test_suite().argv[i]);
  }
  return args;
};

const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
  return boost::unit_test::framework::current_test_case().full_name();
};
