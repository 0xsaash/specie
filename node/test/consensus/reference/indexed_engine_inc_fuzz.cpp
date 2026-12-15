// Copyright (c) 2026 The Specie developers
// Property fuzzer for the production incremental ledger engine (indexed_engine_inc.hpp).
// It drives a random block-structured stream (deletes first, then creates) with random commits,
// reopens, tiny cache sizes, reorgs (revert recent uncommitted blocks, then apply new ones without
// a commit) and crash rounds, in lockstep with the in-memory LedgerState oracle.
// After every step the emitted journal, (root, H, free set) and the map/free audit must match, and
// crash recovery must yield either the old or the new state. The seed is printed and is argv[2].
//
// Build: c++ -std=c++17 -O2 -DSPECIE_HAVE_LEVELDB -I<ldb>/include
//        indexed_engine_inc_fuzz.cpp -lleveldb -o /tmp/ledger_inc_fuzz
// Run:   ledger_inc_fuzz [rounds] [seed]
#include <unistd.h>
// Distributed under the MIT software license.
#include "indexed_engine_inc.hpp"
#include "indexed_ledger.hpp"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <vector>

using namespace specie_core;
namespace fs = std::filesystem;

static const int DEPTH = 30;
static int g_fail = 0;
static long g_round = -1;
static void check(bool ok, const char* w) {
  if (!ok) {
    g_fail++;
    printf("  FAIL [round %ld] %s\n", g_round, w);
  }
}
static W12 cm(uint64_t s) {
  W12 a;
  for (int i = 0; i < 12; i++)
    a[i] = (uint32_t)((s * 2654435761u + i * 40503u) % KB::P);
  return h2(a, a);
}

static bool same(LedgerState& o, IncIndexedState& p) {
  return o.root() == p.root() && o.alloc.h == p.alloc.h && o.alloc.effective_free() == p.alloc.effective_free();
}
static bool consistent(IncIndexedState& p) {
  return p.tree.store.backend.kv_count('K') == p.alloc.h - p.alloc.free.size();
}
static bool jeq(const std::vector<LedgerJournal>& a, const std::vector<LedgerJournal>& b) {
  if (a.size() != b.size())
    return false;
  for (size_t i = 0; i < a.size(); i++)
    if (a[i].ev != b[i].ev || a[i].index != b[i].index || a[i].commitment != b[i].commitment)
      return false;
  return true;
}
static std::vector<LedgerJournal> sut_apply(IncIndexedState& s, const LedgerBlock& b) {
  std::vector<LedgerJournal> j;
  LedgerJournal e;
  for (auto& tx : b.txs)
    for (auto& in : tx.inputs) {
      s.spend(in, e);
      j.push_back(e);
    }
  for (auto& cm0 : b.coinbase_matured) {
    s.create(cm0, e);
    j.push_back(e);
  }
  for (auto& tx : b.txs)
    for (auto& out : tx.outputs) {
      s.create(out, e);
      j.push_back(e);
    }
  return j;
}

int main(int argc, char** argv) {
  long rounds = argc > 1 ? std::atol(argv[1]) : 200;
  uint64_t seed = argc > 2 ? std::strtoull(argv[2], nullptr, 0) : 0xBEEF5117C0DEull;
  printf("==== ledger INCREMENTAL fuzz start: rounds=%ld seed=0x%llx  (reproduce: %s %ld 0x%llx) ====\n",
         rounds,
         (unsigned long long)seed,
         argv[0],
         rounds,
         (unsigned long long)seed);
  uint64_t s = seed ? seed : 0x9E3779B97F4A7C15ull;
  auto rnd = [&]() {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s;
  };

  fs::path dir = fs::temp_directory_path() / ("specie_ledger_inc_fuzz_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  LedgerState oracle(DEPTH);
  IncIndexedState* sut = new IncIndexedState(DEPTH);
  sut->open(dir.string());
  uint64_t seedc = 0;
  std::vector<std::vector<LedgerJournal>> history;
  bool uncommitted = false;
  long ops = 0;
  int blocks = 0, reverts = 0, commits = 0, reopens = 0, crashes = 0;

  auto spendables = [&]() {
    std::vector<W12> v;
    v.reserve(oracle.map.size());
    for (auto& kv : oracle.map)
      v.push_back(kv.first);
    return v;
  };
  auto build_block = [&]() {
    LedgerBlock b;
    LedgerBlock::Tx tx;
    auto live = spendables();
    size_t ndel = live.empty() ? 0 : (size_t)(rnd() % 3);
    std::vector<size_t> picked;
    for (size_t i = 0; i < ndel && !live.empty(); i++) {
      size_t k = rnd() % live.size();
      tx.inputs.push_back(live[k]);
      live[k] = live.back();
      live.pop_back();
    }
    int nins = 1 + (int)(rnd() % 5);
    for (int i = 0; i < nins; i++)
      tx.outputs.push_back(cm(++seedc));
    b.txs.push_back(tx);
    return b;
  };
  auto apply_one = [&]() {
    LedgerBlock b = build_block();
    std::vector<LedgerJournal> oj;
    LedgerJournal j;
    for (auto& tx : b.txs)
      for (auto& in : tx.inputs) {
        LedgerReject r = oracle.spend(in, j);
        assert(r == LedgerReject::Ok);
        (void)r;
        oj.push_back(j);
      }
    for (auto& tx : b.txs)
      for (auto& o : tx.outputs) {
        LedgerReject r = oracle.create(o, j);
        assert(r == LedgerReject::Ok);
        (void)r;
        oj.push_back(j);
      }
    std::vector<LedgerJournal> sj = sut_apply(*sut, b);
    check(jeq(oj, sj), "journal-emit == oracle");
    check(same(oracle, *sut), "(root,H,free) == oracle after apply");
    history.push_back(oj);
    ops += oj.size();
    blocks++;
    uncommitted = true;
  };

#ifdef FUZZ_PROFILE
  auto t_prev = std::chrono::steady_clock::now();
#endif
  for (g_round = 0; g_round < rounds && g_fail == 0; g_round++) {
    if (rnd() % 4 == 0)
      sut->tree.set_cache_cap(1 + rnd() % 64);
#ifdef FUZZ_PROFILE
    if (g_round % 10 == 0) {
      auto now = std::chrono::steady_clock::now();
      double dt = std::chrono::duration<double, std::milli>(now - t_prev).count();
      t_prev = now;
      printf("  [r%4ld] last10=%7.1fms  live=%zu  free-set=%zu  H=%llu  cache_reads=%zu\n",
             g_round,
             dt,
             oracle.map.size(),
             sut->alloc.free.size(),
             (unsigned long long)sut->alloc.h,
             sut->tree.store.backend_reads);
      fflush(stdout);
    }
#endif
#ifdef FUZZ_TEETH
    if (g_round == 5) {
      sut->create(cm(7777777));
      check(same(oracle, *sut), "TEETH: differential must catch a sut-only desync");
    }
#endif

    if (!history.empty() && rnd() % 4 == 0) {
      int d = 1 + (int)(rnd() % std::min<size_t>(history.size(), 5));
      for (int k = 0; k < d; k++) {
        auto j = history.back();
        history.pop_back();
        ledger_revert(oracle, j);
        sut->revert(j);
        reverts++;
      }
      check(same(oracle, *sut), "(root,H,free) == oracle after LIFO revert");
      int nnew = (int)(rnd() % 3);
      for (int k = 0; k < nnew; k++)
        apply_one();
      check(same(oracle, *sut), "(root,H,free) == oracle after revert-then-apply (overlay)");
    } else {
      apply_one();
    }

    if (rnd() % 3 == 0) {
      sut->commit();
      oracle.commit();
      commits++;
      uncommitted = false;
      history.clear();
      check(same(oracle, *sut) && consistent(*sut), "post-commit consistent");
    }

    if (!uncommitted && rnd() % 4 == 0) {
      check(sut->reopen(), "reopen ok");
      check(same(oracle, *sut) && consistent(*sut), "post-reopen == oracle");
      reopens++;
    }

    if (!uncommitted && rnd() % 6 == 0) {
      W12 committed_root = oracle.root();
      std::vector<std::pair<bool, W12>> B;
      std::vector<LedgerJournal> jB;
      std::vector<W12> liveB;
      for (auto& kv : oracle.map)
        liveB.push_back(kv.first);
      int kb = 1 + (int)(rnd() % 8);
      for (int i = 0; i < kb; i++) {
        LedgerJournal j;
        if (liveB.empty() || rnd() % 3 != 0) {
          W12 c = cm(++seedc);
          oracle.create(c, j);
          B.push_back({true, c});
          liveB.push_back(c);
        } else {
          size_t k = rnd() % liveB.size();
          W12 c = liveB[k];
          oracle.spend(c, j);
          B.push_back({false, c});
          liveB[k] = liveB.back();
          liveB.pop_back();
        }
        jB.push_back(j);
      }
      W12 expect_B = oracle.root();
      bool will_commit = (rnd() & 1);
      for (auto& op : B) {
        if (op.first)
          sut->create(op.second);
        else
          sut->spend(op.second);
      }
      if (will_commit)
        sut->commit();
      delete sut;
      sut = new IncIndexedState(DEPTH);
      sut->open(dir.string());
      bool ok = sut->reopen();
      if (will_commit) {
        check(ok && sut->root() == expect_B, "crash: committed batch durable (recovers NEW)");
        oracle.commit();
      } else {
        check(ok && sut->root() == committed_root, "crash: uncommitted batch lost (recovers OLD)");
        ledger_revert(oracle, jB);
      }
      check(consistent(*sut), "post-crash map/free consistent");
      crashes++;
    }
  }

  printf("==== ledger INCREMENTAL fuzz: %ld rounds, %d blocks, %ld ops, %d reverts, %d commits, %d reopens, "
         "%d crashes | seed 0x%llx | %s ====\n",
         g_round,
         blocks,
         ops,
         reverts,
         commits,
         reopens,
         crashes,
         (unsigned long long)seed,
         g_fail == 0 ? "PASS" : "FAIL");
  delete sut;
  return g_fail == 0 ? 0 : 1;
}
