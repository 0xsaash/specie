// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Large-n scaling benchmark for the persistence engine over real leveldb.
// Not a gate (no pass/fail): it measures whether reopen time, write amplification, reads, disk
// footprint and RAM stay flat in n at production-scale UTXO counts.
// Usage: state_engine_scale N [LRU_CAP]   (N defaults to 1,000,000; cap in nodes, default 1,000,000)
// Builds N UTXOs, then measures reopen, commit batch, reads, disk size and peak RSS.
// Sample results (depth 248): N=1M with a 1M-node cap reopens in 0.07 ms, reads 12 us warm and
// 71 us cold, uses 287 B/UTXO on disk and 1.1 GB RSS; build runs 1476 inserts/s.
// Persistence is flat in n and RAM is bounded by the LRU cap; the ceiling is insert throughput
// (depth-248 Poseidon2 hashing), not persistence.
#include "state_engine.hpp"
#include "state_tree.hpp"

#include <sys/resource.h>

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <random>
#include <vector>

using namespace specie_core;
namespace fs = std::filesystem;
using Clock = std::chrono::steady_clock;

static const int DEPTH = 248;
static W12 rnd(std::mt19937_64& g) {
  W12 c;
  for (int i = 0; i < 12; ++i)
    c[i] = (uint32_t)(g() % KB::P);
  return c;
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
  long N = (argc > 1) ? std::atol(argv[1]) : 1000000;
  size_t CAP = (argc > 2) ? (size_t)std::atol(argv[2]) : 1000000;
  const int QS = 10000;
  long stride = N / QS > 0 ? N / QS : 1;
  fs::path dir = fs::temp_directory_path() / "specie_se_scale";
  fs::remove_all(dir);

  printf("=== scaling benchmark: N = %ld UTXOs, depth %d, LRU cap %zu nodes ===\n", N, DEPTH, CAP);

  std::vector<W12> sample;
  sample.reserve(QS + 1);
  W12 root{};
  size_t node_count = 0;
  {
    PersistTree<LdbBackend> t(DEPTH);
    t.store.backend.open(dir.string());
    t.set_cache_cap(CAP);
    std::mt19937_64 gg(12345);
    auto t0 = Clock::now();
    for (long i = 0; i < N; ++i) {
      W12 c = rnd(gg);
      t.insert(c);
      if (i % stride == 0 && (long)sample.size() < QS)
        sample.push_back(c);
      if (i % 10000 == 9999)
        t.commit();
    }
    t.commit();
    double build_ms = ms_since(t0);
    root = t.root();
    node_count = t.store.committed_count();
    printf("  build:    %.1f s  (%.0f inserts/s) ; %zu nodes ; staging peak %zu\n",
           build_ms / 1000.0,
           N / (build_ms / 1000.0),
           node_count,
           t.store.max_staging);
  }

  uintmax_t disk = dir_bytes(dir);
  printf("  disk:     %.1f MB on leveldb ; node bytes ideal ~%.1f MB (294*N) ; %.1f B/UTXO actual\n",
         disk / 1e6,
         294.0 * N / 1e6,
         (double)disk / N);

  {
    PersistTree<LdbBackend> t(DEPTH);
    t.store.backend.open(dir.string());
    auto t0 = Clock::now();
    bool ok = t.reopen();
    W12 r = t.root();
    double dt = ms_since(t0);
    printf("  reopen: %.3f ms  (ok=%d, root match=%d)  <- must be flat in N\n", dt, ok, r == root);

    std::mt19937_64 gg(999);
    for (int i = 0; i < 64; ++i)
      t.insert(rnd(gg));
    auto tc = Clock::now();
    t.commit();
    printf("  commit: %zu B batch, %.1f ms (sync)  <- must be flat in N\n",
           t.store.backend.last_batch_bytes,
           ms_since(tc));
  }

  {
    PersistTree<LdbBackend> t(DEPTH);
    t.store.backend.open(dir.string());
    t.reopen();
    t.set_cache_cap((size_t)1 << 23);
    int hits = 0;
    for (auto& c : sample)
      (void)t.contains(c);
    size_t r0 = t.backend_reads();
    auto t0 = Clock::now();
    for (auto& c : sample)
      hits += t.contains(c) ? 1 : 0;
    double warm = ms_since(t0);
    size_t wf = t.backend_reads() - r0;
    printf("  warm:  %.2f us/contains (%zu faults, %d/%zu hits)\n",
           warm * 1000.0 / sample.size(),
           wf,
           hits,
           sample.size());
  }
  {
    PersistTree<LdbBackend> t(DEPTH);
    t.store.backend.open(dir.string());
    t.reopen();
    t.set_cache_cap(256);
    int hits = 0;
    size_t r0 = t.backend_reads();
    auto t0 = Clock::now();
    for (auto& c : sample)
      hits += t.contains(c) ? 1 : 0;
    double cold = ms_since(t0);
    size_t cf = t.backend_reads() - r0;
    printf("  cold:  %.2f us/contains (%zu faults, %d/%zu hits)\n",
           cold * 1000.0 / sample.size(),
           cf,
           hits,
           sample.size());
  }

  printf("  RSS peak: %.1f MB\n", peak_rss_kb() / 1024.0);
  fs::remove_all(dir);
  return 0;
}
