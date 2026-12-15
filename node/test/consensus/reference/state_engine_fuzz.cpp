// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Continuous property fuzzer for the state-persistence engine.
// Drives a random op stream (insert/delete, random keys, checkpoint cadence, tiny LRU, in-process
// reopen, revert, fork plus SIGKILL) through three implementations in lockstep: the authoritative
// StateTree oracle, an in-memory MemBackend store and a real-leveldb LdbBackend store. It checks:
//   A1  all three roots agree on every op
//   A3  a random apply-then-inverse interval restores the prior root
//   B1  reachable nodes equal stored nodes after every commit (no orphans or dangling refs)
//   B2  the deep bottom-up hash audit holds (catches a bad node with a valid CRC)
//   C1  after fork plus SIGKILL, recovery is old-XOR-new (committed batch durable, uncommitted lost)
// Standalone main(), not Boost, so the SIGKILL stays clean. Reproduce a run with
// `state_engine_fuzz <rounds> <seed>`; the seed is printed at start.
#include "crash_harness.hpp"
#include "state_engine.hpp"
#include "state_tree.hpp"

#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <utility>
#include <vector>

using namespace specie_core;
namespace fs = std::filesystem;

static int g_fail = 0;
static long g_round = -1;
static void check(bool ok, const char* what) {
  if (!ok) {
    g_fail++;
    printf("  FAIL [round %ld] %s\n", g_round, what);
  }
}

struct Rng {
  uint64_t s;
  explicit Rng(uint64_t seed) : s(seed ? seed : 0x9E3779B97F4A7C15ull) {}
  uint64_t next() {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s;
  }
  uint64_t below(uint64_t n) { return next() % n; }
};

static W12 rnd_commitment(Rng& r) {
  W12 c;
  for (int i = 0; i < 12; i++)
    c[i] = (uint32_t)(r.next() % KB::P);
  c[0] = (c[0] % (KB::P - 1)) + 1;
  return c;
}
static W12 oracle_root(const std::vector<W12>& live, int depth) {
  StateTree t(depth);
  for (const W12& c : live)
    t.insert(c);
  return t.root();
}

int main(int argc, char** argv) {
  long rounds = argc > 1 ? std::atol(argv[1]) : 250;
  uint64_t seed = argc > 2 ? std::strtoull(argv[2], nullptr, 0) : 0xC0FFEE1234ABCDull;
  int depth = argc > 3 ? std::atoi(argv[3]) : 64;
  printf("==== state-engine FUZZ start: rounds=%ld seed=0x%llx depth=%d  (reproduce: %s %ld 0x%llx %d) ====\n",
         rounds,
         (unsigned long long)seed,
         depth,
         argv[0],
         rounds,
         (unsigned long long)seed,
         depth);
  Rng rng(seed);

  fs::path dir = fs::temp_directory_path() / "specie_se_fuzz";
  fs::remove_all(dir);

  StateTree oracle(depth);
  PersistTree<MemBackend> mem(depth);
  PersistTree<LdbBackend>* ldb = new PersistTree<LdbBackend>(depth);
  ldb->store.backend.open(dir.string());
  std::vector<W12> live;
  bool uncommitted = false;

  long ops = 0;
  int commits = 0, reopens = 0, reverts = 0, audits = 0, crashes = 0;

  auto apply_ins = [&](const W12& c) {
    oracle.insert(c);
    mem.insert(c);
    ldb->insert(c);
  };
  auto apply_del = [&](const W12& c) {
    oracle.remove(c);
    mem.remove(c);
    ldb->remove(c);
  };
  auto a1 = [&](const char* w) { check(oracle.root() == mem.root() && mem.root() == ldb->root(), w); };
  auto b1 = [&](PersistTree<LdbBackend>& t, const char* w) {
    auto reach = t.reachable();
    std::sort(reach.begin(), reach.end());
    auto stored = t.store.committed_keys();
    std::sort(stored.begin(), stored.end());
    check(reach == stored, w);
  };

  for (g_round = 0; g_round < rounds && g_fail == 0; g_round++) {
    if (rng.below(4) == 0)
      ldb->set_cache_cap(1 + rng.below(48));

    if (rng.below(8) == 0) {
      W12 snap = oracle.root();
      std::vector<std::pair<bool, W12>> inv;
      int k = 1 + (int)rng.below(6);
      for (int i = 0; i < k; i++) {
        if (live.empty() || rng.below(3) != 0) {
          W12 c = rnd_commitment(rng);
          apply_ins(c);
          live.push_back(c);
          inv.push_back({true, c});
        } else {
          size_t j = rng.below(live.size());
          W12 c = live[j];
          apply_del(c);
          live[j] = live.back();
          live.pop_back();
          inv.push_back({false, c});
        }
      }
      for (auto it = inv.rbegin(); it != inv.rend(); ++it) {
        if (it->first) {
          apply_del(it->second);
          auto p = std::find(live.begin(), live.end(), it->second);
          if (p != live.end()) {
            *p = live.back();
            live.pop_back();
          }
        } else {
          apply_ins(it->second);
          live.push_back(it->second);
        }
      }
      check(oracle.root() == snap && mem.root() == snap && ldb->root() == snap, "revert restores root");
      reverts++;
      uncommitted = true;
    }

    int batch = 1 + (int)rng.below(20);
    for (int i = 0; i < batch; i++) {
      bool ins = live.empty() || rng.below(3) != 0;
      if (ins) {
        W12 c = rnd_commitment(rng);
        apply_ins(c);
        live.push_back(c);
      } else {
        size_t j = rng.below(live.size());
        W12 c = live[j];
        apply_del(c);
        live[j] = live.back();
        live.pop_back();
      }
      ops++;
      uncommitted = true;
      a1("roots agree on op");
      if (g_fail)
        break;
    }

#ifdef FUZZ_TEETH
    if (g_round == 3 && !live.empty()) {
      ldb->insert(rnd_commitment(rng));
      a1("TEETH: the check must catch an ldb-only desync");
    }
#endif

    if (rng.below(2) == 0) {
      mem.commit();
      ldb->commit();
      commits++;
      uncommitted = false;
      b1(*ldb, "ldb reachable==stored after commit");
    }

    if (!uncommitted && rng.below(8) == 0) {
      check(ldb->deep_audit() && mem.deep_audit(), "deep audit");
      audits++;
    }

    if (!uncommitted && rng.below(4) == 0) {
      check(ldb->reopen(), "reopen ok");
      a1("roots agree after in-process reopen");
      reopens++;
    }

    if (!uncommitted && rng.below(6) == 0) {
      W12 committed_root = oracle.root();
      std::vector<std::pair<bool, W12>> B;
      std::vector<W12> liveB = live;
      int kb = 1 + (int)rng.below(10);
      for (int i = 0; i < kb; i++) {
        if (liveB.empty() || rng.below(3) != 0) {
          W12 c = rnd_commitment(rng);
          B.push_back({true, c});
          liveB.push_back(c);
        } else {
          size_t j = rng.below(liveB.size());
          W12 c = liveB[j];
          B.push_back({false, c});
          liveB[j] = liveB.back();
          liveB.pop_back();
        }
      }
      W12 expected_with_B = oracle_root(liveB, depth);
      bool will_commit = (rng.next() & 1);

      delete ldb;
      ldb = nullptr;
      bool killed = fork_then_kill([&](auto die) {
        PersistTree<LdbBackend> ch(depth);
        ch.store.backend.open(dir.string());
        ch.reopen();
        for (auto& op : B) {
          if (op.first)
            ch.insert(op.second);
          else
            ch.remove(op.second);
        }
        if (will_commit)
          ch.commit();
        die();
      });
      ldb = new PersistTree<LdbBackend>(depth);
      ldb->store.backend.open(dir.string());
      bool ok = ldb->reopen();
      W12 recovered = ldb->root();
      if (will_commit) {
        check(killed && ok && recovered == expected_with_B, "crash: committed batch durable (recovers NEW)");
        for (auto& op : B) {
          if (op.first) {
            oracle.insert(op.second);
            mem.insert(op.second);
          } else {
            oracle.remove(op.second);
            mem.remove(op.second);
          }
        }
        live = liveB;
        mem.commit();
      } else {
        check(killed && ok && recovered == committed_root, "crash: uncommitted batch lost (recovers OLD)");
      }
      b1(*ldb, "reachable==stored after crash recovery");
      crashes++;
    }
  }

  printf("==== state-engine FUZZ: %ld rounds, %ld ops, %d commits, %d reopens, %d reverts, %d audits, "
         "%d crashes | seed 0x%llx depth %d | %s ====\n",
         g_round,
         ops,
         commits,
         reopens,
         reverts,
         audits,
         crashes,
         (unsigned long long)seed,
         depth,
         g_fail == 0 ? "PASS" : "FAIL");
  delete ldb;
  return g_fail == 0 ? 0 : 1;
}
