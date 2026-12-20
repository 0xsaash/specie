// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Check storage publication on filesystems with different directory sync behavior.
#if defined(__linux__)
#include <chainstate/aggregate_store.hpp>
#include <chainstate/body_store.hpp>

#include <boost/test/unit_test.hpp>

#include <cerrno>
#include <filesystem>
#include <sys/stat.h>

namespace {
thread_local int directories_before_failure{-1};
thread_local int directory_sync_error{EIO};

struct FailDirectorySync {
  explicit FailDirectorySync(int error = EIO, int after = 0) {
    directories_before_failure = after;
    directory_sync_error = error;
  }
  ~FailDirectorySync() { directories_before_failure = -1; }
};
}

extern "C" int __real_fsync(int fd);
extern "C" int __wrap_fsync(int fd) {
  if (directories_before_failure >= 0) {
    struct stat status{};
    if (::fstat(fd, &status) == 0 && S_ISDIR(status.st_mode)) {
      if (directories_before_failure == 0) {
        errno = directory_sync_error;
        return -1;
      }
      --directories_before_failure;
    }
  }
  return __real_fsync(fd);
}

BOOST_AUTO_TEST_SUITE(directory_commit)

BOOST_AUTO_TEST_CASE(aggregate_publication_requires_a_successful_directory_sync) {
  namespace fs = std::filesystem;
  const auto dir = fs::temp_directory_path() / "specie-aggregate-directory-sync";
  fs::remove_all(dir);
  specie::chainstate::AggregateStore store(dir);
  uint256 older{}, tip{};
  tip.begin()[0] = 1;
  const std::vector<uint8_t> data{1, 2, 3};
  std::vector<uint8_t> out;
  BOOST_REQUIRE(store.Write(older, data));
  {
    FailDirectorySync failing;
    BOOST_CHECK(!store.Write(tip, data));
    BOOST_CHECK(!store.Has(tip));
    BOOST_CHECK(!store.Size(tip));
    BOOST_CHECK(!store.Read(tip, out));
    BOOST_CHECK(store.Read(older, out) && out == data);
    specie::chainstate::AggregateStore reopened(dir);
    BOOST_CHECK(!reopened.Read(tip, out));
  }
  BOOST_CHECK(!store.Has(tip));
  BOOST_REQUIRE(store.Write(tip, data));
  specie::chainstate::AggregateStore reopened(dir);
  BOOST_CHECK(reopened.Read(tip, out) && out == data);
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(first_and_rotated_body_files_retry_the_uncommitted_position) {
  namespace fs = std::filesystem;
  using specie::chainstate::BodyStore;
  const auto dir = fs::temp_directory_path() / "specie-body-directory-sync";
  fs::remove_all(dir);
  const std::vector<uint8_t> first{1, 2}, second{3, 4};
  BodyStore store(dir, BodyStore::FRAME_OVERHEAD + first.size(), 128);
  {
    FailDirectorySync failing;
    BOOST_CHECK(store.WriteBody(first).IsNull());
  }
  const auto a = store.WriteBody(first);
  BOOST_REQUIRE(a == FlatFilePos(0, 0));
  {
    FailDirectorySync failing(EIO, 1);  // Commit the old file, then fail publication of the new file.
    BOOST_CHECK(store.WriteBody(second).IsNull());
  }
  const auto b = store.WriteBody(second);
  BOOST_REQUIRE(b == FlatFilePos(1, 0));
  std::vector<uint8_t> out;
  BOOST_CHECK(store.ReadBody(a, out) && out == first);
  BOOST_CHECK(store.ReadBody(b, out) && out == second);
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(unsupported_directory_sync_allows_block_and_aggregate_publication) {
  namespace fs = std::filesystem;
  using namespace specie::chainstate;
  const auto dir = fs::temp_directory_path() / "specie-unsupported-directory-sync";
  const std::vector<uint8_t> data{1, 2};
  const uint256 ancestor{};
  for (const int error : {EINVAL, EBADF}) {
    BOOST_TEST_CONTEXT("directory fsync errno " << error) {
      fs::remove_all(dir);
      FailDirectorySync unsupported(error);
      BodyStore bodies(dir / "blocks", BodyStore::FRAME_OVERHEAD + data.size(), 128);
      BOOST_CHECK(bodies.WriteBody(data) == FlatFilePos(0, 0));
      BOOST_CHECK(bodies.WriteBody(data) == FlatFilePos(1, 0));

      AggregateStore aggregates(dir / "aggregates");
      BOOST_CHECK(aggregates.Write(ancestor, data));
      AggregateStore reopened(dir / "aggregates");
      std::vector<uint8_t> out;
      BOOST_CHECK(reopened.Read(ancestor, out) && out == data);
    }
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
#endif
