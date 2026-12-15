// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the test-tier XMSS keygen cache (wallet/core/src/xmss_tree.cpp).
// Folds one seed fresh with the real signer, then verifies that the cache (a) is written by a
// fresh fold, (b) loads to a byte-identical pristine tree (same root, cursor 0, same save()
// bytes), (c) falls back to a real fold and rewrites the entry when it is corrupt, and (d) writes
// nothing when SPECIE_TEST_TREE_CACHE is unset. A stale cache left over after a signer change
// fails (b) here instead of silently corrupting every signing test.
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <string>
#include <unistd.h>
#include <vector>
#include "specie/wallet/xmss_tree.h"
using namespace specie::wallet;
namespace fs = std::filesystem;
static int failures = 0;
static void check(bool ok, const std::string& what) {
  std::printf("  [%s] %s\n", ok ? "PASS" : "FAIL", what.c_str());
  if (!ok)
    failures++;
}
static size_t entries(const fs::path& d) {
  size_t n = 0;
  std::error_code ec;
  for (auto& e : fs::directory_iterator(d, ec)) {
    (void)e;
    ++n;
  }
  return n;
}
int main() {
  const fs::path dir = fs::temp_directory_path() / ("specie_tree_cache_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  Seed seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = uint8_t(0xC0 + i);

  ::unsetenv("SPECIE_TEST_TREE_CACHE");
  const auto t0 = std::chrono::steady_clock::now();
  XmssTree fresh(seed);
  const double fold_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  const std::vector<uint8_t> fresh_state = fresh.save();
  check(!fs::exists(dir), "no cache directory is created while the variable is unset");
  std::printf("      fresh fold: %.2f s, state %zu bytes\n", fold_s, fresh_state.size());

  ::setenv("SPECIE_TEST_TREE_CACHE", dir.c_str(), 1);
  XmssTree cold(seed);
  check(cold.root() == fresh.root(), "cold construction (fold) has the fresh root");
  check(fs::exists(dir) && entries(dir) == 1, "the fold wrote one cache entry");
  check(cold.save() == fresh_state, "the cold tree's state equals the fresh fold's");

  const auto t1 = std::chrono::steady_clock::now();
  XmssTree warm(seed);
  const double warm_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
  check(warm.root() == fresh.root(), "warm construction (cache) has the fresh root");
  check(warm.cursor() == 0, "warm tree is pristine (cursor 0)");
  check(warm.save() == fresh_state, "warm tree's state is byte-identical to the fresh fold (THE stale-cache tripwire)");
  check(warm_s < fold_s / 4.0,
        "warm construction is much faster than the fold (" + std::to_string(warm_s) + " s vs " +
            std::to_string(fold_s) + " s)");
  check(entries(dir) == 1, "a hit does not add entries");

  {
    XmssTree adv(seed);
    Msg m{};
    m[0] = 1;
    (void)adv.sign_at(0, m, [](const std::vector<uint8_t>&) {});
    std::error_code ec;
    for (auto& e : fs::directory_iterator(dir, ec)) {
      std::ofstream f(e.path(), std::ios::binary | std::ios::trunc);
      const auto s = adv.save();
      f.write(reinterpret_cast<const char*>(s.data()), std::streamsize(s.size()));
    }
    XmssTree again(seed);
    check(again.cursor() == 0 && again.root() == fresh.root(),
          "an entry at cursor > 0 is ignored: a fresh fold is used (cursor 0)");
    check(again.save() == fresh_state, "... and the entry is rewritten with the pristine state");
  }

  {
    std::error_code ec;
    for (auto& e : fs::directory_iterator(dir, ec)) {
      std::ofstream f(e.path(), std::ios::binary | std::ios::trunc);
      f << "garbage";
    }
    XmssTree repaired(seed);
    check(repaired.root() == fresh.root() && repaired.cursor() == 0,
          "a corrupt entry falls back to a real fold with the correct root");
    std::vector<uint8_t> back;
    {
      std::ifstream f(dir / fs::directory_iterator(dir)->path().filename(), std::ios::binary);
      back.assign(std::istreambuf_iterator<char>(f), {});
    }
    check(back == fresh_state, "... and the corrupt entry was rewritten with the pristine state");
  }

  {
    Seed other = seed;
    other[0] ^= 0xFF;
    XmssTree o(other);
    check(o.root() != fresh.root() && entries(dir) == 2,
          "a different seed folds to a different root and its own entry");
  }

  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", failures ? "FAILED" : "OK", failures);
  return failures ? 1 : 0;
}
