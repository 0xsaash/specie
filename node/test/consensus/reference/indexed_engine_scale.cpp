// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Scaling benchmark (not a pass/fail gate) for the persistent ledger engine over real leveldb at
// the production tree depth of 30.
// It measures how cost grows with the live UTXO count, separating the tree node store (commit writes
// only the block delta, reopen is O(depth)) from the auxiliary range (H, free-set bitmap and
// commitment-to-index map), which is serialized in full on every commit and parsed in full on reopen.
// Usage: indexed_engine_scale [N live UTXOs, default 200000].
#include "indexed_engine.hpp"

#include <sys/resource.h>

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <vector>

using namespace specie_core;
namespace fs = std::filesystem;
using Clock = std::chrono::steady_clock;

static const int DEPTH = 30;
static W12 cm(uint64_t s) {
  W12 a;
  for (int i = 0; i < 12; i++)
    a[i] = (uint32_t)((s * 2654435761u + i * 40503u) % KB::P);
  return h2(a, a);
}
static double ms_since(Clock::time_point t) {
  return std::chrono::duration<double, std::milli>(Clock::now() - t).count();
}
static uintmax_t dir_bytes(const fs::path& p) {
  uintmax_t s = 0;
  for (auto& e : fs::recursive_directory_iterator(p))
    if (e.is_regular_file())
      s += e.file_size();
  return s;
}
static long peak_rss_kb() {
  struct rusage ru;
  getrusage(RUSAGE_SELF, &ru);
#ifdef __APPLE__
  return ru.ru_maxrss / 1024;
#else
  return ru.ru_maxrss;
#endif
}

int main(int argc, char** argv) {
  long N = (argc > 1) ? std::atol(argv[1]) : 200000;
  size_t CAP = (argc > 2) ? (size_t)std::atol(argv[2]) : 2000000;
  const long BLOCK = 10000;
  fs::path dir = fs::temp_directory_path() / "specie_ledger_scale";
  fs::remove_all(dir);

  printf("=== ledger (DEPTH=%d) persistence scaling: N = %ld live UTXOs, LRU cap %zu ===\n", DEPTH, N, CAP);

  W12 root{};
  size_t aux_bytes = 0, last_commit_bytes = 0;
  {
    PersistIndexedState<LdbBackend> sut(DEPTH);
    sut.tree.store.backend.open(dir.string());
    sut.tree.set_cache_cap(CAP);
    auto t0 = Clock::now();
    for (long i = 0; i < N; i++) {
      sut.create(cm((uint64_t)i + 1));
      if (i % BLOCK == BLOCK - 1)
        sut.commit();
    }
    sut.commit();
    double build_ms = ms_since(t0);
    root = sut.root();
    aux_bytes = sut.serialize_aux().size();
    last_commit_bytes = sut.tree.store.backend.last_batch_bytes;
    printf("  build:     %.1f s  (%.0f creates/s) ; live=%zu, H=%llu\n",
           build_ms / 1000.0,
           N / (build_ms / 1000.0),
           sut.map.size(),
           (unsigned long long)sut.alloc.h);
  }

  printf("  AUX blob:  %.2f MB  (%.1f B/UTXO)  <- O(live), serialized IN FULL on EVERY commit\n",
         aux_bytes / 1e6,
         (double)aux_bytes / N);
  printf("  last commit WriteBatch: %.2f MB total  (aux %.2f MB + tree-delta ~%.0f KB)  <- aux-DOMINATED at scale\n",
         last_commit_bytes / 1e6,
         aux_bytes / 1e6,
         (last_commit_bytes - aux_bytes) / 1e3);

  uintmax_t disk = dir_bytes(dir);
  printf("  disk:      %.1f MB on leveldb  (%.1f B/UTXO)\n", disk / 1e6, (double)disk / N);

  {
    PersistIndexedState<LdbBackend> sut(DEPTH);
    sut.tree.store.backend.open(dir.string());
    auto t0 = Clock::now();
    bool ok = sut.reopen();
    double dt = ms_since(t0);
    printf("  reopen: %.2f ms  (ok=%d, root match=%d, map=%zu)  <- TREE O(depth) but AUX parse O(live)\n",
           dt,
           ok,
           sut.root() == root,
           sut.map.size());

    for (long i = 0; i < 64; i++)
      sut.create(cm((uint64_t)N + i + 1));
    size_t aux_now = sut.serialize_aux().size();
    auto tc = Clock::now();
    sut.commit();
    double cms = ms_since(tc);
    size_t total = sut.tree.store.backend.last_batch_bytes;
    printf(
        "  commit: %.2f ms ; batch %.2f MB total = aux %.2f MB + tree-delta ~%.0f KB  <- per-block write is O(live)\n",
        cms,
        total / 1e6,
        aux_now / 1e6,
        (total - aux_now) / 1e3);
  }

  printf("  RSS peak:  %.1f MB\n", peak_rss_kb() / 1024.0);
  fs::remove_all(dir);
  return 0;
}
