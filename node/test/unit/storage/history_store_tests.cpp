// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the durable, byte-typed store behind the history accumulator archive
// (src/storage/history_store.hpp, spec §4.3). It checks four contracts:
// 1. Reader isolation: a concurrent reader always sees a coherent snapshot across rewrites, and a
//    retained generation survives exactly one flip before garbage collection.
// 2. An append is bound to the prior state and is additive; a same-height or competing branch is
//    refused.
// 3. A corrupt or out-of-bounds marker is reported Corrupt without driving a huge allocation.
// 4. Corrupt metadata is distinct from a fresh store, and append is refused until a rewrite recovers.
// It also forks a child that _exits before the publication flip, with no clean DB close, to check
// crash recovery. The store knows no MMR semantics, so synthetic words suffice.

#include <storage/history_store.hpp>

#include <boost/test/unit_test.hpp>

#include <sys/wait.h>

#include <atomic>
#include <cerrno>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <thread>
#include <vector>

using specie::storage::HistoryStore;
using Word = HistoryStore::Word;
using Levels = HistoryStore::Levels;
using LoadStatus = HistoryStore::LoadStatus;

namespace {

namespace sfs = std::filesystem;

Word MkWord(uint64_t tag, uint64_t a, uint64_t b) {
  Word w{};
  for (int i = 0; i < 8; ++i)
    w[i] = static_cast<uint8_t>(tag >> (8 * i));
  for (int i = 0; i < 8; ++i)
    w[8 + i] = static_cast<uint8_t>(a >> (8 * i));
  for (int i = 0; i < 8; ++i)
    w[16 + i] = static_cast<uint8_t>(b >> (8 * i));
  w[47] = 0xC3;
  return w;
}
Levels MkTree(uint64_t count, uint64_t branch) {
  size_t n = 0;
  while (n < 64 && (count >> n) != 0)
    ++n;
  Levels levels(n);
  for (size_t l = 0; l < n; ++l)
    for (uint64_t idx = 0; idx < (count >> l); ++idx)
      levels[l].push_back(MkWord(branch, l, idx));
  return levels;
}
Word Root(uint64_t count, uint64_t branch) {
  return MkWord(0xF00D, count, branch);
}

bool AppendFull(HistoryStore& s,
                uint64_t expect_count,
                const Word& expect_root,
                const Levels& full,
                uint64_t new_count,
                const Word& new_root) {
  size_t nlev = 0;
  while (nlev < 64 && (new_count >> nlev) != 0)
    ++nlev;
  Levels delta(nlev);
  for (size_t l = 0; l < nlev; ++l)
    for (uint64_t idx = (expect_count >> l); idx < (new_count >> l); ++idx)
      delta[l].push_back(full[l][idx]);
  std::vector<HistoryStore::PeakRef> peaks;
  uint64_t start = 0;
  for (int k = 63; k >= 0; --k) {
    if (((expect_count >> k) & 1) == 0)
      continue;
    const uint64_t idx = start >> k;
    peaks.push_back(HistoryStore::PeakRef{static_cast<uint8_t>(k), idx, full[k][idx]});
    start += (1ull << k);
  }
  return s.PersistAppend(expect_count, expect_root, delta, peaks, new_count, new_root);
}

sfs::path FreshDir(const char* name) {
  const sfs::path d = sfs::temp_directory_path() / name;
  sfs::remove_all(d);
  return d;
}

}

BOOST_AUTO_TEST_SUITE(history_store)

BOOST_AUTO_TEST_CASE(append_round_trips_and_survives_reopen) {
  const sfs::path dir = FreshDir("specie-histstore-roundtrip");
  const uint64_t count = 13;
  const Levels tree = MkTree(count, 1);
  const Word root = Root(count, 1);
  {
    HistoryStore s(dir, false, true);
    BOOST_REQUIRE(s.PersistRewrite(tree, count, root));
    const auto L = s.Load();
    BOOST_REQUIRE(L.status == LoadStatus::Loaded);
    BOOST_CHECK_EQUAL(L.count, count);
    BOOST_CHECK(L.root == root);
    BOOST_CHECK(L.levels == tree);
  }
  {
    HistoryStore s(dir, false, false);
    const auto L = s.Load();
    BOOST_REQUIRE(L.status == LoadStatus::Loaded);
    BOOST_CHECK_EQUAL(L.count, count);
    BOOST_CHECK(L.root == root);
    BOOST_CHECK(L.levels == tree);
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(torn_store_missing_node_is_corrupt_and_blocks_append) {
  const sfs::path dir = FreshDir("specie-histstore-torn");
  const uint64_t count = 13;
  const Levels tree = MkTree(count, 1);
  const Word root = Root(count, 1);
  {
    HistoryStore s(dir, false, true);
    BOOST_REQUIRE(s.PersistRewrite(tree, count, root));
    BOOST_REQUIRE(s.Load().status == LoadStatus::Loaded);
    s.EraseNodeForTest(0, 5);
  }
  {
    HistoryStore s(dir, false, false);
    const auto L = s.Load();
    BOOST_CHECK(L.status == LoadStatus::Corrupt);
    BOOST_CHECK(L.levels.empty());
    BOOST_CHECK(s.Corrupt());
    BOOST_CHECK(!AppendFull(s, count, root, tree, count + 1, Root(count + 1, 1)));
    const Levels tree2 = MkTree(count, 2);
    const Word root2 = Root(count, 2);
    BOOST_REQUIRE(s.PersistRewrite(tree2, count, root2));
    BOOST_CHECK(!s.Corrupt());
    BOOST_CHECK(s.Load().status == LoadStatus::Loaded);
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(append_is_prior_bound_and_refuses_competing_branches) {
  const sfs::path dir = FreshDir("specie-histstore-compete");
  HistoryStore s(dir, false, true);
  const Word r4a = Root(4, 1);
  BOOST_REQUIRE(s.PersistRewrite(MkTree(4, 1), 4, r4a));

  BOOST_CHECK(!AppendFull(s, 4, r4a, MkTree(4, 2), 4, Root(4, 2)));
  BOOST_CHECK(!AppendFull(s, 4, Root(4, 2), MkTree(5, 2), 5, Root(5, 2)));
  BOOST_CHECK(!AppendFull(s, 3, r4a, MkTree(5, 1), 5, Root(5, 1)));
  BOOST_CHECK(!AppendFull(s, 4, r4a, MkTree(5, 2), 5, Root(5, 2)));
  // Each of the next cases has exactly one defect, so each check is the one that must refuse it.
  BOOST_CHECK_MESSAGE(!AppendFull(s, 4, r4a, MkTree(4, 1), 4, Root(4, 1)),
                      "a same-height append with matching peaks is refused (no growth)");
  BOOST_CHECK_MESSAGE(!AppendFull(s, 4, Root(4, 2), MkTree(5, 1), 5, Root(5, 1)),
                      "a wrong expected root with matching count and peaks is refused");
  {
    const auto L = s.Load();
    BOOST_REQUIRE(L.status == LoadStatus::Loaded);
    BOOST_CHECK_EQUAL(L.count, 4u);
    BOOST_CHECK(L.root == r4a);
    BOOST_CHECK(L.levels == MkTree(4, 1));
  }
  BOOST_REQUIRE(AppendFull(s, 4, r4a, MkTree(5, 1), 5, Root(5, 1)));
  {
    const auto L = s.Load();
    BOOST_REQUIRE(L.status == LoadStatus::Loaded);
    BOOST_CHECK_EQUAL(L.count, 5u);
    BOOST_CHECK(L.root == Root(5, 1));
    BOOST_CHECK(L.levels == MkTree(5, 1));
  }
  BOOST_CHECK_MESSAGE(!AppendFull(s, 4, r4a, MkTree(6, 1), 6, Root(6, 1)),
                      "an append bound to the superseded state (count 4) is refused after it moved to 5");
  BOOST_CHECK_MESSAGE(AppendFull(s, 5, Root(5, 1), MkTree(6, 1), 6, Root(6, 1)), "an append bound to 5 succeeds");
  BOOST_CHECK(s.Load().levels == MkTree(6, 1));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(concurrent_reader_sees_coherent_snapshots_and_prior_gen_is_retained) {
  const sfs::path dir = FreshDir("specie-histstore-concurrent");
  HistoryStore s(dir, false, true);
  const uint64_t cA = 6, cB = 9;
  const Levels tA = MkTree(cA, 11), tB = MkTree(cB, 22);
  const Word rA = Root(cA, 11), rB = Root(cB, 22);
  BOOST_REQUIRE(s.PersistRewrite(tA, cA, rA));

  std::atomic<bool> done{false};
  std::atomic<bool> mixed{false};
  std::atomic<bool> not_loaded{false};
  std::atomic<long> reads{0};
  std::thread reader([&] {
    while (!done.load()) {
      const auto L = s.Load();
      if (L.status != LoadStatus::Loaded) {
        not_loaded.store(true);
        reads.fetch_add(1);
        continue;
      }
      const bool isA = (L.count == cA && L.root == rA && L.levels == tA);
      const bool isB = (L.count == cB && L.root == rB && L.levels == tB);
      if (!(isA || isB))
        mixed.store(true);
      reads.fetch_add(1);
    }
  });
  bool gc_ok = true;
  for (int i = 0; i < 300; ++i) {
    const bool toB = (i % 2 == 0);
    BOOST_REQUIRE(s.PersistRewrite(toB ? tB : tA, toB ? cB : cA, toB ? rB : rA));
    const uint64_t g = s.Generation();
    if (!s.ReadGenerationMarkerForTest(g - 1).has_value())
      gc_ok = false;
    if (g >= 3 && s.ReadGenerationMarkerForTest(g - 2).has_value())
      gc_ok = false;
  }
  done.store(true);
  reader.join();
  BOOST_CHECK_MESSAGE(!mixed.load(), "concurrent reader observed a mixed/torn snapshot");
  BOOST_CHECK_MESSAGE(!not_loaded.load(), "concurrent reader saw a non-Loaded status on a committed store");
  BOOST_CHECK_MESSAGE(gc_ok, "generation retention/GC window violated");
  BOOST_CHECK_GT(reads.load(), 0);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(crash_before_flip_recovers_the_prior_generation) {
  const sfs::path dir = FreshDir("specie-histstore-crash");
  {
    HistoryStore s(dir, false, true);
    BOOST_REQUIRE(s.PersistRewrite(MkTree(7, 1), 7, Root(7, 1)));
  }
  const pid_t pid = fork();
  BOOST_REQUIRE(pid >= 0);
  if (pid == 0) {
    HistoryStore s(dir, false, false);
    s.SetStopBeforeFlipForTest(true);
    const bool staged = s.PersistRewrite(MkTree(4, 2), 4, Root(4, 2));
    _exit(staged ? 0 : 2);
  }
  int status = 0;
  pid_t w;
  do {
    w = waitpid(pid, &status, 0);
  } while (w < 0 && errno == EINTR);
  BOOST_REQUIRE_EQUAL(w, pid);
  BOOST_REQUIRE(WIFEXITED(status));
  BOOST_REQUIRE_EQUAL(WEXITSTATUS(status), 0);

  HistoryStore s(dir, false, false);
  const auto L = s.Load();
  BOOST_REQUIRE(L.status == LoadStatus::Loaded);
  BOOST_CHECK_EQUAL(L.count, 7u);
  BOOST_CHECK(L.levels == MkTree(7, 1));
  BOOST_REQUIRE(s.PersistRewrite(MkTree(4, 2), 4, Root(4, 2)));
  BOOST_CHECK(s.Load().levels == MkTree(4, 2));
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(corrupt_metadata_is_bounded_distinct_and_blocks_append) {
  {
    const sfs::path dir = FreshDir("specie-histstore-oob");
    {
      HistoryStore s(dir, false, true);
      BOOST_REQUIRE(s.PersistRewrite(MkTree(4, 1), 4, Root(4, 1)));
      s.WriteRawMarkerForTest(s.Generation(), (uint64_t{1} << 40), Root(0, 0));
    }
    HistoryStore s2(dir, false, false);
    const auto L = s2.Load();
    BOOST_CHECK(L.status == LoadStatus::Corrupt);
    BOOST_CHECK(L.levels.empty());
    BOOST_CHECK(s2.Corrupt());
    BOOST_CHECK(!AppendFull(s2, 0, Word{}, MkTree(4, 1), 4, Root(4, 1)));
    BOOST_REQUIRE(s2.PersistRewrite(MkTree(3, 9), 3, Root(3, 9)));
    BOOST_CHECK(!s2.Corrupt());
    BOOST_CHECK(s2.Load().status == LoadStatus::Loaded);
    sfs::remove_all(dir);
  }
  {
    const sfs::path dir = FreshDir("specie-histstore-badptr");
    {
      HistoryStore s(dir, false, true);
      BOOST_REQUIRE(s.PersistRewrite(MkTree(2, 1), 2, Root(2, 1)));
      s.WriteRawGenPointerForTest(std::vector<uint8_t>{0x01, 0x02, 0x03});
    }
    HistoryStore s(dir, false, false);
    BOOST_CHECK(s.Load().status == LoadStatus::Corrupt);
    BOOST_CHECK(s.Corrupt());
  }
  {
    const sfs::path dir = FreshDir("specie-histstore-undec");
    {
      HistoryStore s(dir, false, true);
      BOOST_REQUIRE(s.PersistRewrite(MkTree(2, 1), 2, Root(2, 1)));
      s.WriteUndecodableGenPointerForTest();
    }
    HistoryStore s(dir, false, false);
    BOOST_CHECK(s.Load().status == LoadStatus::Corrupt);
    BOOST_CHECK(s.Corrupt());
  }
  {
    const sfs::path dir = FreshDir("specie-histstore-fresh");
    HistoryStore s(dir, false, true);
    const auto L = s.Load();
    BOOST_CHECK(L.status == LoadStatus::Fresh);
    BOOST_CHECK(!s.Corrupt());
    BOOST_CHECK_EQUAL(s.Generation(), 0u);
    sfs::remove_all(dir);
  }
}

BOOST_AUTO_TEST_CASE(gc_sweep_reclaims_a_contiguous_straggler_generation) {
  const sfs::path dir = FreshDir("specie-histstore-gc-straggler");
  HistoryStore s(dir, false, true);
  BOOST_REQUIRE(s.PersistRewrite(MkTree(4, 1), 4, Root(4, 1)));
  BOOST_REQUIRE(s.PersistRewrite(MkTree(4, 2), 4, Root(4, 2)));
  BOOST_REQUIRE(s.PersistRewrite(MkTree(4, 3), 4, Root(4, 3)));
  BOOST_REQUIRE_EQUAL(s.Generation(), 3u);
  BOOST_REQUIRE(!s.ReadGenerationMarkerForTest(1).has_value());
  BOOST_REQUIRE(s.ReadGenerationMarkerForTest(2).has_value());
  BOOST_REQUIRE(s.ReadGenerationMarkerForTest(3).has_value());

  s.WriteRawMarkerForTest(1, 4, Root(4, 1));
  BOOST_REQUIRE(s.ReadGenerationMarkerForTest(1).has_value());

  BOOST_REQUIRE(s.PersistRewrite(MkTree(4, 4), 4, Root(4, 4)));
  BOOST_CHECK_MESSAGE(!s.ReadGenerationMarkerForTest(1).has_value(),
                      "the downward sweep must re-collect a contiguous straggler generation, not orphan it");
  BOOST_CHECK(!s.ReadGenerationMarkerForTest(2).has_value());
  BOOST_CHECK(s.ReadGenerationMarkerForTest(3).has_value());
  BOOST_CHECK(s.ReadGenerationMarkerForTest(4).has_value());
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
