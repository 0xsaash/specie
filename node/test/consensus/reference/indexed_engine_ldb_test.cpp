// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Disk and crash gate for the ledger's persistent engine, over real leveldb (LdbBackend).
// The auxiliary range (allocator height H, free-set bitmap, commitment-to-index map) is written in
// the same synced WriteBatch as the tree nodes, so a crash leaves either all old or all new state.
// Checks: (1) differential equality of root, H, free set and map against the in-memory LedgerState
// oracle, with a reopen that reads far fewer entries than the live count; (2) fork+SIGKILL
// durability: a committed checkpoint survives and uncommitted ops are lost; (3) recovered tree and
// aux agree, and a deliberately wrong two-step write is detected as torn, which shows the
// same-batch rule is needed. Standalone main(), not Boost, so crash injection stays clean.
#include "crash_harness.hpp"
#include "indexed_engine.hpp"

#include <sys/wait.h>
#include <unistd.h>

#include <csignal>
#include <cstdio>
#include <filesystem>
#include <vector>

using namespace specie_core;
namespace fs = std::filesystem;

static const int DEPTH = 30;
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

static W12 cm(uint64_t seed) {
  W12 a;
  for (int i = 0; i < 12; i++)
    a[i] = (uint32_t)((seed * 2654435761u + i * 40503u) % KB::P);
  return h2(a, a);
}

template <class B> static bool same(const LedgerState& o, PersistIndexedState<B>& p) {
  return o.root() == p.root() && o.alloc.h == p.alloc.h && o.alloc.effective_free() == p.alloc.effective_free() &&
         o.map == p.map;
}

template <class B> static bool tree_aux_consistent(PersistIndexedState<B>& p) {
  size_t leaves = 0;
  for (const NodeId& id : p.tree.reachable())
    if (p.tree.g(id).leaf)
      leaves++;
  if (leaves != p.map.size())
    return false;
  if (p.alloc.h != p.map.size() + p.alloc.free.size())
    return false;
  return true;
}

int main() {
  fs::path dir = fs::temp_directory_path() / ("specie_ledger_ldb_aux_test_" + std::to_string(::getpid()));
  uint64_t s = 0x9E3779B97F4A7C15ull;
  auto rnd = [&]() {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s;
  };

  {
    fs::remove_all(dir);
    LedgerState oracle(DEPTH);
    bool diff = true;
    size_t max_reopen_reads = 0;
    uint64_t seed = 0;
    {
      PersistIndexedState<LdbBackend> sut(DEPTH);
      sut.tree.store.backend.open(dir.string());
      std::vector<W12> live;
      for (int step = 0; step < 2000; step++) {
        bool ins = live.empty() || (rnd() % 4 != 0 && live.size() < 150);
        LedgerJournal j;
        if (ins) {
          W12 c = cm(++seed);
          oracle.create(c, j);
          sut.create(c);
          live.push_back(c);
        } else {
          size_t k = rnd() % live.size();
          W12 c = live[k];
          oracle.spend(c, j);
          sut.spend(c);
          live[k] = live.back();
          live.pop_back();
        }
        if (!same(oracle, sut))
          diff = false;
        if (step % 200 == 199) {
          sut.commit();
          oracle.commit();
          size_t r0 = sut.tree.store.backend_reads;
          bool ok = sut.reopen();
          max_reopen_reads = std::max(max_reopen_reads, sut.tree.store.backend_reads - r0);
          if (!ok || !same(oracle, sut))
            diff = false;
        }
      }
      sut.commit();
      oracle.commit();
      check(diff, "(root,H,free,map) tracks the oracle across 2000 ops + in-proc reopens on real leveldb");
      check(max_reopen_reads < oracle.map.size(),
            "reopen is FLAT (reads << live: aux recovers H/free/map, not an O(live) tree scan)");
    }

    PersistIndexedState<LdbBackend> fresh(DEPTH);
    fresh.tree.store.backend.open(dir.string());
    bool ok = fresh.reopen();
    check(ok && same(oracle, fresh) && tree_aux_consistent(fresh),
          "clean reopen (fresh handle) recovers (root,H,free,map) flat from disk == oracle");
  }

  {
    fs::remove_all(dir);
    std::vector<W12> base, extra;
    for (uint64_t i = 1; i <= 200; i++)
      base.push_back(cm(i));
    for (uint64_t i = 1000; i < 1080; i++)
      extra.push_back(cm(i));
    LedgerState ob(DEPTH);
    for (auto& c : base) {
      LedgerJournal j;
      ob.create(c, j);
    }

    bool killed_a = fork_then_kill([&](auto die) {
      PersistIndexedState<LdbBackend> sc(DEPTH);
      sc.tree.store.backend.open(dir.string());
      for (auto& c : base)
        sc.create(c);
      sc.commit();
      die();
    });
    {
      PersistIndexedState<LdbBackend> fresh(DEPTH);
      fresh.tree.store.backend.open(dir.string());
      bool ok = fresh.reopen();
      check(killed_a && ok && same(ob, fresh), "C1(a) committed (root,H,free,map) is durable across SIGKILL");
      check(tree_aux_consistent(fresh),
            "POSITIVE: recovered tree and aux are mutually consistent (same-batch atomicity)");
    }

    bool killed_b = fork_then_kill([&](auto die) {
      PersistIndexedState<LdbBackend> sc(DEPTH);
      sc.tree.store.backend.open(dir.string());
      sc.reopen();
      for (auto& c : extra)
        sc.create(c);
      die();
    });
    {
      PersistIndexedState<LdbBackend> fresh(DEPTH);
      fresh.tree.store.backend.open(dir.string());
      bool ok = fresh.reopen();
      check(killed_b && ok && same(ob, fresh),
            "C1(b) un-committed ops lost; recovery snaps back to the checkpoint (old-XOR-new)");
      check(tree_aux_consistent(fresh), "POSITIVE: tree/aux still consistent after the lost-tail crash");
    }
  }

  {
    fs::remove_all(dir);
    {
      PersistIndexedState<LdbBackend> sut(DEPTH);
      sut.tree.store.backend.open(dir.string());
      for (uint64_t i = 1; i <= 50; i++)
        sut.create(cm(i));
      sut.commit();
      sut.create(cm(9999));
      sut.tree.commit();
    }
    PersistIndexedState<LdbBackend> fresh(DEPTH);
    fresh.tree.store.backend.open(dir.string());
    bool ok = fresh.reopen();
    bool torn = ok && !tree_aux_consistent(fresh);
    check(torn,
          "NEGATIVE: nodes committed without a same-batch aux refresh are DETECTED as torn (rule is load-bearing)");
  }

  printf("==== ledger persistence DISK+CRASH (LdbBackend aux: same-batch atomicity / SIGKILL durability / "
         "flat reopen): %d ok, %d fail ====\n",
         g_pass,
         g_fail);
  return g_fail == 0 ? 0 : 1;
}
