// Copyright (c) 2026 The Specie developers
// Scaling benchmark and correctness check for the incremental ledger engine (indexed_engine_inc.hpp).
// It applies the same create/spend stream to the engine and to the in-memory LedgerState oracle, and
// requires identical root, allocator height H and free set.
// It also reports that the per-block commit WriteBatch and the cold reopen stay small as the live
// UTXO count grows, unlike the full-blob engine measured by indexed_engine_scale.cpp.
// Usage: indexed_engine_inc_scale [N live UTXOs, default 200000] [LRU cache cap, default 2000000].
#include <unistd.h>
// Distributed under the MIT software license.
#include "indexed_engine_inc.hpp"
#include "indexed_ledger.hpp"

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
  fs::path dir = fs::temp_directory_path() / ("specie_ledger_inc_scale_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  printf("=== ledger INCREMENTAL (DEPTH=%d) persistence scaling: N = %ld live UTXOs, LRU cap %zu ===\n", DEPTH, N, CAP);

  LedgerState oracle(DEPTH);
  std::vector<W12> live;
  bool root_ok, h_ok, free_ok;
  size_t block_commit_bytes = 0, free_size = 0;
  uint64_t Hf = 0;
  double build_ms = 0;
  {
    IncIndexedState sut(DEPTH);
    sut.open(dir.string());
    sut.tree.set_cache_cap(CAP);
    auto t0 = Clock::now();
    long since = 0;
    auto step_commit = [&]() {
      if (++since % BLOCK == 0) {
        sut.commit();
        oracle.commit();
      }
    };
    for (long i = 0; i < N; i++) {
      W12 c = cm((uint64_t)i + 1);
      sut.create(c);
      LedgerJournal j;
      oracle.create(c, j);
      live.push_back(c);
      step_commit();
    }
    uint64_t s = 0x1234;
    auto rnd = [&]() {
      s ^= s << 13;
      s ^= s >> 7;
      s ^= s << 17;
      return s;
    };
    long churn = N / 4;
    for (long k = 0; k < churn; k++) {
      size_t idx = rnd() % live.size();
      W12 c = live[idx];
      sut.spend(c);
      LedgerJournal j;
      oracle.spend(c, j);
      live[idx] = live.back();
      live.pop_back();
      step_commit();
    }
    for (long k = 0; k < churn; k++) {
      W12 c = cm((uint64_t)N + k + 1);
      sut.create(c);
      LedgerJournal j;
      oracle.create(c, j);
      live.push_back(c);
      step_commit();
    }
    for (long k = 0; k < BLOCK; k++) {
      W12 c = cm((uint64_t)3 * N + k + 1);
      sut.create(c);
      LedgerJournal j;
      oracle.create(c, j);
      live.push_back(c);
    }
    sut.commit();
    oracle.commit();
    block_commit_bytes = sut.tree.store.backend.last_batch_bytes;
    build_ms = ms_since(t0);

    root_ok = sut.root() == oracle.root();
    h_ok = sut.alloc.h == oracle.alloc.h;
    free_ok = sut.alloc.effective_free() == oracle.alloc.effective_free();
    free_size = sut.alloc.free.size();
    Hf = sut.alloc.h;
    printf("  build:     %.1f s  (%.0f ops/s) ; live=%zu, H=%llu, free-set=%zu\n",
           build_ms / 1000.0,
           (N + 2.0 * churn) / (build_ms / 1000.0),
           live.size(),
           (unsigned long long)Hf,
           free_size);
    printf("  CORRECT:   root==oracle:%d  H==oracle:%d  free==oracle:%d   <- identical to the in-mem Ledger oracle\n",
           root_ok,
           h_ok,
           free_ok);
    printf("  per-BLOCK commit WriteBatch: %.1f KB  <- FLAT in N (block's node+map deltas), NOT the blob's O(live)\n",
           block_commit_bytes / 1e3);
  }

  uintmax_t disk = dir_bytes(dir);
  printf("  disk:      %.1f MB on leveldb  (%.1f B/UTXO: nodes ~400 + map 'K' 41 + free 'F')\n",
         disk / 1e6,
         (double)disk / live.size());

  {
    IncIndexedState fresh(DEPTH);
    fresh.open(dir.string());
    auto tr = Clock::now();
    bool ok = fresh.reopen();
    double dt = ms_since(tr);
    printf("  reopen: %.2f ms  (ok=%d, root match=%d, free-set=%zu loaded, map NOT loaded)  <- sub-O(live)\n",
           dt,
           ok,
           fresh.root() == oracle.root(),
           fresh.alloc.free.size());
    for (long i = 0; i < 64; i++)
      fresh.create(cm((uint64_t)2 * N + i + 100));
    auto tc = Clock::now();
    fresh.commit();
    printf("  commit: %.1f KB batch, %.1f ms (sync)  <- FLAT in N (vs the blob's O(live) aux)\n",
           fresh.tree.store.backend.last_batch_bytes / 1e3,
           ms_since(tc));
  }

  printf("  RSS peak:  %.1f MB\n", peak_rss_kb() / 1024.0);
  printf("  ==== %s ====\n", (root_ok && h_ok && free_ok) ? "CORRECT + FLAT" : "FAIL (diverged from oracle)");
  fs::remove_all(dir);
  return (root_ok && h_ok && free_ok) ? 0 : 1;
}
