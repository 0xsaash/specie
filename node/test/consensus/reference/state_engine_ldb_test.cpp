// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Disk-dependent gates for the state engine over real leveldb (LdbBackend).
// The in-memory Boost suite (state_engine_test.cpp) cannot cover these. Standalone main(), not Boost,
// so fork plus SIGKILL crash injection stays clean. Test harness, not consensus code.
//   A1/B1-disk  root matches the authoritative StateTree across commits and a clean reopen
//   A1-persist  same-key-update-only interval, SIGKILL, reopen: persisted root equals expected
//   C1          committed data survives a kill; an uncommitted apply is lost to the prior state
//   A3-crash    revert before checkpoint, SIGKILL, reopen lands on the last committed root
//   D1          cold-start recovery is sub-linear in n (reads meta and root node only)
// With SPECIE_PERF=1 it also measures warm vs cold membership reads, commit latency at a
// max-block-sized batch (with sync) against a budget, and flat checkpoint write amplification.
#include "crash_harness.hpp"
#include "state_engine.hpp"
#include "state_tree.hpp"

#include <sys/wait.h>
#include <unistd.h>

#include <chrono>
#include <csignal>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <filesystem>
#include <random>
#include <vector>

using namespace specie_core;
namespace fs = std::filesystem;
using Clock = std::chrono::steady_clock;

static int g_pass = 0, g_fail = 0;
static void check(bool ok, const char* name) {
  if (ok) {
    g_pass++;
    printf("  OK   %s\n", name);
  } else {
    g_fail++;
    printf("  FAIL %s\n", name);
  }
}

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
static W12 oracle_root(const std::vector<W12>& live) {
  StateTree t(DEPTH);
  for (auto& c : live)
    t.insert(c);
  return t.root();
}

int main() {
  const char* pe = getenv("SPECIE_PERF");
  const bool perf = pe && *pe && strcmp(pe, "0") != 0;
  std::mt19937_64 g(2026);
  fs::path dir = fs::temp_directory_path() / ("specie_se_ldb_test_" + std::to_string(::getpid()));

  {
    fs::remove_all(dir);
    W12 expect{};
    {
      PersistTree<LdbBackend> sut(DEPTH);
      sut.store.backend.open(dir.string());
      StateTree oracle(DEPTH);
      std::vector<W12> live;
      bool a1 = true, b1 = true;
      for (int i = 0; i < 4000; ++i) {
        bool ins = (live.empty() || (g() & 3) != 0) && live.size() <= 60;
        if (ins) {
          W12 c = rnd(g);
          sut.insert(c);
          oracle.insert(c);
          live.push_back(c);
        } else {
          size_t k = g() % live.size();
          sut.remove(live[k]);
          oracle.remove(live[k]);
          live[k] = live.back();
          live.pop_back();
        }
        if (sut.root() != oracle.root())
          a1 = false;
        if ((g() & 7) == 0) {
          sut.commit();
          std::vector<NodeId> reach = sut.reachable();
          std::sort(reach.begin(), reach.end());
          std::vector<NodeId> stored = sut.store.committed_keys();
          std::sort(stored.begin(), stored.end());
          if (reach != stored)
            b1 = false;
          if (sut.root() != oracle.root())
            a1 = false;
        }
      }
      sut.commit();
      expect = sut.root();
      check(a1, "root tracks StateTree on every op (4000 ops, depth 248)");
      check(b1, "weld 1-disk reachable == stored after each commit");
    }

    PersistTree<LdbBackend> fresh(DEPTH);
    fresh.store.backend.open(dir.string());
    bool ok = fresh.reopen();
    check(ok && fresh.get_persisted_root() == expect && fresh.root() == expect,
          "clean reopen recovers the committed root");
  }

  {
    fs::remove_all(dir);
    const int d = 64;
    auto craft = [](uint32_t high) {
      W12 w{};
      w[0] = 0x0BADF00Du % KB::P;
      w[1] = 0x1234567u % KB::P;
      w[7] = high % KB::P;
      return w;
    };
    std::vector<W12> seq;
    for (uint32_t v = 1; v <= 12; ++v)
      seq.push_back(craft(v));
    StateTree oracle(d);
    for (auto& c : seq)
      oracle.insert(c);
    W12 expect = oracle.root();

    bool killed = fork_then_kill([&](auto die) {
      PersistTree<LdbBackend> t(d);
      t.store.backend.open(dir.string());
      for (auto& c : seq)
        t.insert(c);
      t.commit();
      die();
    });

    PersistTree<LdbBackend> t(d);
    t.store.backend.open(dir.string());
    bool ok = t.reopen();
    check(killed, "child crashed (SIGKILL) after a Case-B-only commit");
    check(ok && t.get_persisted_root() == expect && t.root() == expect,
          "persisted root_hash correct after set_root-free checkpoint + crash");
  }

  {
    fs::remove_all(dir);
    std::vector<W12> base;
    for (int i = 0; i < 300; ++i)
      base.push_back(rnd(g));
    std::vector<W12> extra;
    for (int i = 0; i < 120; ++i)
      extra.push_back(rnd(g));
    W12 root_base = oracle_root(base);

    fs::path closed_marker = dir.string() + ".closed";
    fs::remove(closed_marker);
    struct CloseMarker {
      fs::path p;
      ~CloseMarker() { std::fclose(std::fopen(p.c_str(), "w")); }
    };
    bool killed_a = fork_then_kill([&](auto die) {
      CloseMarker m{closed_marker};
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      for (auto& c : base)
        t.insert(c);
      t.commit();
      die();
    });
    check(killed_a && !fs::exists(closed_marker), "C1(a)   SIGKILL lands while the engine and DB are still open");
    fs::remove(closed_marker);
    {
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      bool ok = t.reopen();
      check(killed_a && ok && t.root() == root_base && t.get_persisted_root() == root_base,
            "C1(a)   committed state is durable across SIGKILL (recovers root_base)");
    }

    bool killed_b = fork_then_kill([&](auto die) {
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      t.reopen();
      for (auto& c : extra)
        t.insert(c);
      die();
    });
    {
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      bool ok = t.reopen();
      std::vector<NodeId> reach = t.reachable();
      std::sort(reach.begin(), reach.end());
      std::vector<NodeId> stored = t.store.committed_keys();
      std::sort(stored.begin(), stored.end());
      check(killed_b && ok && t.root() == root_base && reach == stored,
            "C1(b)   un-committed apply is lost after SIGKILL (recovers root_base, reachable==stored)");
    }

    std::vector<W12> all = base;
    for (auto& c : extra)
      all.push_back(c);
    W12 root2 = oracle_root(all);
    bool killed_c = fork_then_kill([&](auto die) {
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      t.reopen();
      for (auto& c : extra)
        t.insert(c);
      t.commit();
      for (auto& c : extra)
        t.remove(c);
      die();
    });
    {
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      bool ok = t.reopen();
      check(killed_c && ok && t.root() == root2,
            "positional gate-crash pre-checkpoint revert is volatile; reopen lands on the last committed (root2)");
    }
  }

  {
    auto build_and_time_reopen = [&](int n, W12& root_out, size_t& nodes_out) {
      fs::remove_all(dir);
      {
        PersistTree<LdbBackend> t(DEPTH);
        t.store.backend.open(dir.string());
        std::mt19937_64 gg(n);
        for (int i = 0; i < n; ++i) {
          W12 c = rnd(gg);
          t.insert(c);
          if ((i & 1023) == 1023)
            t.commit();
        }
        t.commit();
        root_out = t.root();
        nodes_out = t.store.committed_count();
      }
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      auto t0 = Clock::now();
      bool ok = t.reopen();
      W12 r = t.root();
      double dt = ms_since(t0);
      if (!ok || r != root_out) {
        printf("  (reopen mismatch at n=%d)\n", n);
        g_fail++;
      }
      return dt;
    };
    W12 r1, r2;
    size_t nodes1 = 0, nodes2 = 0;
    double t_small = build_and_time_reopen(2000, r1, nodes1);
    double t_large = build_and_time_reopen(40000, r2, nodes2);
    printf("  reopen n=2000 (%zu nodes) %.3f ms ; n=40000 (%zu nodes) %.3f ms\n", nodes1, t_small, nodes2, t_large);
    check(t_large < t_small * 5.0 + 5.0, "cold-start reopen is sub-O(n) (not a whole-tree rebuild)");
  }

  if (!perf) {
    std::puts("  SKIP commit-latency budget (perf; set SPECIE_PERF=1 -- runs in the gate's full tier)");
  } else {
    fs::remove_all(dir);
    PersistTree<LdbBackend> t(DEPTH);
    t.store.backend.open(dir.string());
    std::mt19937_64 gg(7);
    for (int i = 0; i < 20000; ++i) {
      W12 c = rnd(gg);
      t.insert(c);
      if ((i & 1023) == 1023)
        t.commit();
    }
    t.commit();
    for (int i = 0; i < 4096; ++i)
      t.insert(rnd(gg));
    size_t staged = t.store.staging_len();
    auto t0 = Clock::now();
    t.commit();
    double dt = ms_since(t0);
    printf("  commit of a %zu-node staged batch (sync) took %.3f ms\n", staged, dt);
    check(dt < 2000.0, "       max-batch commit latency within budget (< 2000 ms)");
  }

  if (!perf) {
    std::puts("  SKIP read-latency benchmark (perf; set SPECIE_PERF=1 -- runs in the gate's full tier)");
  } else {
    fs::remove_all(dir);
    const int N = 100000, M = 5000;
    std::vector<W12> live;
    live.reserve(N);
    W12 root{};
    {
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      std::mt19937_64 gg(123);
      for (int i = 0; i < N; ++i) {
        W12 c = rnd(gg);
        t.insert(c);
        live.push_back(c);
        if ((i & 1023) == 1023)
          t.commit();
      }
      t.commit();
      root = t.root();
    }
    std::mt19937_64 gq(999);
    std::vector<W12> q;
    for (int i = 0; i < M; ++i)
      q.push_back(live[gq() % live.size()]);

    double warm_ms = 0, cold_ms = 0;
    size_t warm_faults = 0, cold_faults = 0;
    int warm_hits = 0, cold_hits = 0;

    {
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      t.reopen();
      t.set_cache_cap((size_t)1 << 22);
      for (auto& c : q)
        (void)t.contains(c);
      size_t r0 = t.backend_reads();
      auto t0 = Clock::now();
      for (auto& c : q)
        warm_hits += t.contains(c) ? 1 : 0;
      warm_ms = ms_since(t0);
      warm_faults = t.backend_reads() - r0;
    }
    {
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      t.reopen();
      t.set_cache_cap(64);
      size_t r0 = t.backend_reads();
      auto t0 = Clock::now();
      for (auto& c : q)
        cold_hits += t.contains(c) ? 1 : 0;
      cold_ms = ms_since(t0);
      cold_faults = t.backend_reads() - r0;
    }
    printf("  n=%d, %d contains — WARM %.3f ms (%.1f us/op, %zu faults) ; COLD %.3f ms (%.1f us/op, %zu faults)\n",
           N,
           M,
           warm_ms,
           warm_ms * 1000.0 / M,
           warm_faults,
           cold_ms,
           cold_ms * 1000.0 / M,
           cold_faults);
    check(warm_hits == M && cold_hits == M, "all present-key contains() return true (warm & cold)");
    check(warm_faults == 0, "warm cache serves contains() with zero backend faults");
    check(cold_ms / M < 2.0, "cold contains() within budget (< 2 ms/op avg on the reference disk)");
    check(warm_ms < cold_ms, "warm read latency < cold (the LRU is doing its job)");
  }

  {
    auto batch_bytes_after_n = [&](int n) -> size_t {
      fs::remove_all(dir);
      PersistTree<LdbBackend> t(DEPTH);
      t.store.backend.open(dir.string());
      std::mt19937_64 gg(n);
      for (int i = 0; i < n; ++i) {
        W12 c = rnd(gg);
        t.insert(c);
        if ((i & 1023) == 1023)
          t.commit();
      }
      t.commit();
      for (int i = 0; i < 64; ++i)
        t.insert(rnd(gg));
      t.commit();
      return t.store.backend.last_batch_bytes;
    };
    size_t b_small = batch_bytes_after_n(5000);
    size_t b_large = batch_bytes_after_n(100000);
    printf("  per-commit batch bytes — n=5000: %zu B ; n=100000: %zu B (ratio %.2fx)\n",
           b_small,
           b_large,
           (double)b_large / (double)b_small);
    check(b_large < b_small * 2, "checkpoint write volume is flat in n (not an O(n) tree rewrite)");
  }

  fs::remove_all(dir);
  printf("\n%d passed, %d failed\n", g_pass, g_fail);
  return g_fail == 0 ? 0 : 1;
}
