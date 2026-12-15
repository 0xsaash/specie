// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Placement fuzzer for the durable ledger engine: exercises place_at and its holes.
// The ordinary fuzzer only calls create/spend, so holes stay empty and it cannot reach hole
// persistence, hole-drawn allocation, exact rollback of a hole split or the live-vs-hole audit.
// The in-memory reference arbitrates the root and the reject code (hence the live coin set).
// Its allocator representation is not an oracle, since ledger_revert_placed rebuilds free and holes
// from gaps in the live set. So the engine's own pre-block snapshot arbitrates allocator state
// (h, free, holes, pending). After a reference revert its allocator is re-synced from the engine's.
//
// Build: c++ -std=c++20 -O2 -DSPECIE_HAVE_LEVELDB -I<ldb>/include
//        indexed_engine_inc_placed_fuzz.cpp -lleveldb -o /tmp/placed_fuzz
// Run:   placed_fuzz [rounds] [seed]
#include <unistd.h>

#include "indexed_engine_inc.hpp"
#include "indexed_ledger.hpp"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <map>
#include <set>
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

struct Snap {
  uint64_t h;
  std::set<uint64_t> free, pending;
  std::map<uint64_t, uint64_t> holes;
  bool operator==(const Snap& o) const {
    return h == o.h && free == o.free && pending == o.pending && holes == o.holes;
  }
};
static Snap snap(const LedgerAllocator& a) {
  return Snap{a.h, a.free, a.pending, a.holes};
}

static bool consistent(IncIndexedState& p) {
  return p.tree.store.backend.kv_value_bytes('K') / 8 ==
         p.alloc.h - p.alloc.free.size() - p.alloc.hole_slots() - p.alloc.pending.size();
}

int main(int argc, char** argv) {
  long rounds = argc > 1 ? std::atol(argv[1]) : 200;
  uint64_t seed = argc > 2 ? std::strtoull(argv[2], nullptr, 0) : 0x9ACED1CEull;
  printf("==== ledger PLACED fuzz start: rounds=%ld seed=0x%llx  (reproduce: %s %ld 0x%llx) ====\n",
         rounds,
         (unsigned long long)seed,
         argv[0],
         rounds,
         (unsigned long long)seed);
  uint64_t st = seed ? seed : 0x9E3779B97F4A7C15ull;
  auto rnd = [&]() {
    st ^= st << 13;
    st ^= st >> 7;
    st ^= st << 17;
    return st;
  };

  fs::path dir = fs::temp_directory_path() / ("specie_placed_fuzz_" + std::to_string(::getpid()));
  fs::remove_all(dir);
  LedgerState oracle(DEPTH);
  IncIndexedState* sut = new IncIndexedState(DEPTH);
  sut->open(dir.string());
  uint64_t tag = 0;

  long blocks = 0, accepted = 0, rejected = 0, reverts = 0, commits = 0, reopens = 0, cold_opens = 0, lost_staged = 0;
  long hole_applied = 0, beyond_applied = 0, reopen_with_holes = 0;
  long hole_gen = 0, beyond_gen = 0;
  long multi_tx = 0, matured_blocks = 0, boundary_slots = 0, dup_values = 0, spend_own_output = 0;
  long bl_hole = 0, bl_beyond = 0;
  std::map<int, long> reject_hist;

  auto live_pairs = [&]() {
    std::vector<std::pair<W12, uint64_t>> v;
    for (auto& kv : oracle.map)
      for (uint64_t i : kv.second)
        v.push_back({kv.first, i});
    return v;
  };

  auto build = [&](std::set<uint64_t>& want_used) {
    bl_hole = 0;
    bl_beyond = 0;
    const bool honest = (rnd() % 2 == 0);
    PlacedLedgerBlock b;
    auto live = live_pairs();
    std::vector<uint64_t> spent;
    std::vector<std::pair<W12, uint64_t>> created_here;

    size_t fresh_taken = 0;
    auto valid_slot = [&]() -> uint64_t {
      if (rnd() % 2 == 0) {
        for (auto& hv : sut->alloc.holes) {
          for (uint64_t sl = hv.first; sl < hv.second; sl++) {
            if (!want_used.count(sl)) {
              want_used.insert(sl);
              bl_hole++;
              hole_gen++;
              return sl;
            }
          }
        }
      }
      if (rnd() % 3 == 0) {
        for (uint64_t sl : sut->alloc.free)
          if (!want_used.count(sl)) {
            want_used.insert(sl);
            return sl;
          }
      }
      if (rnd() % 20 == 0 && !want_used.count(LEDGER_CAPACITY - 1) && sut->alloc.h <= LEDGER_CAPACITY - 1) {
        want_used.insert(LEDGER_CAPACITY - 1);
        boundary_slots++;
        return LEDGER_CAPACITY - 1;
      }
      uint64_t base = sut->alloc.h + fresh_taken;
      if (rnd() % 4 == 0 && base + 8 < LEDGER_CAPACITY) {
        base += 1 + (rnd() % 3);
        bl_beyond++;
        beyond_gen++;
      }
      while (base < LEDGER_CAPACITY && want_used.count(base))
        base++;
      if (base >= LEDGER_CAPACITY) {
        for (auto& hv : sut->alloc.holes)
          for (uint64_t sl = hv.first; sl < hv.second; sl++)
            if (!want_used.count(sl)) {
              want_used.insert(sl);
              bl_hole++;
              hole_gen++;
              return sl;
            }
        for (uint64_t sl : sut->alloc.free)
          if (!want_used.count(sl)) {
            want_used.insert(sl);
            return sl;
          }
        want_used.insert(LEDGER_CAPACITY);
        return LEDGER_CAPACITY;
      }
      fresh_taken = (base - sut->alloc.h) + 1;
      want_used.insert(base);
      return base;
    };

    if (rnd() % 3 == 0) {
      int nm = 1 + (int)(rnd() % 2);
      for (int i = 0; i < nm; i++) {
        b.coinbase_matured.push_back({cm(++tag), valid_slot()});
        matured_blocks++;
      }
    }

    int ntx = 1 + (int)(rnd() % 3);
    for (int t = 0; t < ntx; t++) {
      PlacedLedgerBlock::Tx tx;
      size_t nin = live.empty() ? 0 : (size_t)(rnd() % 3);
      for (size_t i = 0; i < nin && !live.empty(); i++) {
        size_t k = rnd() % live.size();
        auto pr = live[k];
        live[k] = live.back();
        live.pop_back();
        tx.inputs.push_back(pr);
        spent.push_back(pr.second);
      }
      int nout = 1 + (int)(rnd() % 3);
      for (int i = 0; i < nout; i++) {
        bool dup = (!created_here.empty() && rnd() % 5 == 0);
        if (dup)
          dup_values++;
        W12 c = dup ? created_here[rnd() % created_here.size()].first : cm(++tag);
        uint64_t sl = valid_slot();
        tx.outputs.push_back({c, sl});
        created_here.push_back({c, sl});
      }
      b.txs.push_back(tx);
    }
    if (b.txs.size() > 1)
      multi_tx++;

    if (!honest && !b.txs.empty()) {
      auto& tx = b.txs[rnd() % b.txs.size()];
      switch (rnd() % 7) {
      case 0:
        if (!tx.outputs.empty()) {
          auto lv = live_pairs();
          if (!lv.empty())
            tx.outputs[rnd() % tx.outputs.size()].second = lv[rnd() % lv.size()].second;
        }
        break;
      case 1:
        if (!tx.outputs.empty() && !spent.empty())
          tx.outputs[rnd() % tx.outputs.size()].second = spent[rnd() % spent.size()];
        break;
      case 2:
        if (!tx.outputs.empty())
          tx.outputs[rnd() % tx.outputs.size()].second = LEDGER_CAPACITY + (rnd() % 3);
        break;
      case 3:
        if (!tx.outputs.empty())
          tx.outputs[rnd() % tx.outputs.size()].first = W12ZERO;
        break;
      case 4:
        if (!tx.inputs.empty())
          tx.inputs[rnd() % tx.inputs.size()].second += 1 + (rnd() % 3);
        break;
      case 5:
        if (!tx.inputs.empty() && !created_here.empty()) {
          tx.inputs[rnd() % tx.inputs.size()] = created_here[rnd() % created_here.size()];
          spend_own_output++;
        }
        break;
      default:
        if (!tx.inputs.empty()) {
          tx.inputs.push_back(tx.inputs[0]);
        }
        break;
      }
    }
    return b;
  };

  struct Staged {
    std::vector<PlacedJournal> ev;
    AllocJournal aj;
    Snap pre;
    W12 root;
  };
  std::vector<Staged> history;

  for (g_round = 0; g_round < rounds && g_fail == 0; g_round++) {
    if (rnd() % 4 == 0)
      sut->tree.set_cache_cap(1 + rnd() % 64);

    {
      std::set<uint64_t> used;
      PlacedLedgerBlock b = build(used);
      Snap pre = snap(sut->alloc);
      W12 pre_root = sut->root();

      std::vector<PlacedJournal> oj, sj;
      AllocJournal aj;
      LedgerReject ro = ledger_apply_block_placed(oracle, b, oj);
      LedgerReject rs = sut->apply_block_placed(b, sj, aj);
      blocks++;
      reject_hist[(int)rs]++;

      check(ro == rs, "reject CODE == reference");
      check(oracle.root() == sut->root(), "root == reference");
      if (rs == LedgerReject::Ok) {
        accepted++;
        hole_applied += bl_hole;
        beyond_applied += bl_beyond;
        history.push_back(Staged{sj, aj, pre, pre_root});
      } else {
        rejected++;
        check(snap(sut->alloc) == pre, "REJECT leaves the allocator exactly as before");
        check(sut->root() == pre_root, "REJECT leaves the root unchanged");
        oracle.alloc = sut->alloc;
      }
    }

    if (!history.empty() && rnd() % 4 == 0) {
      int d = 1 + (int)(rnd() % std::min<size_t>(history.size(), 4));
      for (int k = 0; k < d; k++) {
        Staged s = history.back();
        history.pop_back();
        ledger_revert_placed(oracle, s.ev);
        sut->revert_placed(s.ev, s.aj);
        reverts++;
        check(snap(sut->alloc) == s.pre, "LIFO revert restores the allocator EXACTLY (own snapshot)");
        check(sut->root() == s.root, "LIFO revert restores the root");
        check(oracle.root() == sut->root(), "root == reference after revert");
      }
      oracle.alloc = sut->alloc;
    }

    if (rnd() % 3 == 0) {
      sut->commit();
      oracle.commit();
      commits++;
      history.clear();
      check(oracle.root() == sut->root() && consistent(*sut), "post-commit consistent");
      check(sut->alloc.holes_canonical(), "post-commit hole set canonical");
    }

    if (commits > 0 && history.empty() && rnd() % 4 == 0) {
      Snap before = snap(sut->alloc);
      check(sut->reopen(), "reopen ok");
      reopens++;
      check(snap(sut->alloc) == before, "reopen restores the allocator INCLUDING holes");
      check(oracle.root() == sut->root() && consistent(*sut), "post-reopen == reference");
      check(sut->check_consistency_full() == IncIndexedState::Consistency::Ok, "post-reopen deep audit Ok");
    }

    if (commits > 0 && history.empty() && rnd() % 7 == 0) {
      Snap before = snap(sut->alloc);
      W12 root_before = sut->root();
      if (!before.holes.empty())
        reopen_with_holes++;
      delete sut;
      sut = new IncIndexedState(DEPTH);
      sut->open(dir.string());
      bool ok = sut->reopen();
      cold_opens++;
      check(ok && sut->root() == root_before, "cold open: committed state durable");
      check(snap(sut->alloc) == before, "cold open: allocator (incl. holes) recovered exactly");
      check(consistent(*sut), "cold open: map/free/hole relation holds");
      check(sut->check_consistency_full() == IncIndexedState::Consistency::Ok, "cold open: deep audit Ok");
    }

    if (commits > 0 && history.empty() && rnd() % 5 == 0) {
      Snap committed = snap(sut->alloc);
      W12 committed_root = sut->root();
      std::set<uint64_t> used;
      PlacedLedgerBlock b = build(used);
      std::vector<PlacedJournal> sj;
      AllocJournal aj;
      LedgerReject rs = sut->apply_block_placed(b, sj, aj);
      if (rs == LedgerReject::Ok) {
        bool moved_root = (sut->root() != committed_root);
        bool moved_alloc = !(snap(sut->alloc) == committed);
        check(moved_root, "staged loss: the staged block CHANGED the root (else the test is vacuous)");
        check(moved_alloc, "staged loss: the staged block CHANGED the allocator (else the test is vacuous)");
        hole_applied += bl_hole;
        beyond_applied += bl_beyond;
        delete sut;
        sut = new IncIndexedState(DEPTH);
        sut->open(dir.string());
        bool ok = sut->reopen();
        if (moved_root && moved_alloc)
          lost_staged++;
        check(ok && sut->root() == committed_root, "staged loss: uncommitted placed block is gone");
        check(snap(sut->alloc) == committed, "staged loss: allocator back to the checkpoint (incl. holes)");
        check(consistent(*sut) && sut->check_consistency_full() == IncIndexedState::Consistency::Ok,
              "staged loss: deep audit Ok after discarding the staged block");
      } else {
        check(sut->root() == committed_root && snap(sut->alloc) == committed,
              "staged loss: a REJECTED block left the checkpoint untouched");
      }
      oracle.alloc = sut->alloc;
    }
  }

  if (g_fail == 0) {
    check(hole_applied > 0, "COVERAGE: an APPLIED block placed into a hole at least once");
    check(beyond_applied > 0, "COVERAGE: an APPLIED block placed beyond the high-water mark");
    check(reopen_with_holes > 0, "COVERAGE: at least one cold open recovered a NON-EMPTY hole set");
    check(accepted > 0 && rejected > 0, "COVERAGE: the corpus reached both accept and reject");
    check(reject_hist.size() >= 5, "COVERAGE: at least five distinct verdicts reached");
    check(reject_hist.count((int)LedgerReject::OutputSlotOccupied) > 0, "COVERAGE: OutputSlotOccupied reached");
    check(reject_hist.count((int)LedgerReject::InputSlotMismatch) > 0, "COVERAGE: InputSlotMismatch reached");
    check(reject_hist.count((int)LedgerReject::InputSlotConsumed) > 0, "COVERAGE: InputSlotConsumed reached");
    check(reject_hist.count((int)LedgerReject::IndexOutOfRange) > 0, "COVERAGE: IndexOutOfRange reached");
    check(reject_hist.count((int)LedgerReject::CommitmentIsEmpty) > 0, "COVERAGE: CommitmentIsEmpty reached");
    check(reverts > 0 && reopens > 0, "COVERAGE: the corpus reverted and reopened at least once");
    check(lost_staged > 0, "COVERAGE: at least one staged placed block was discarded by a cold open");
    check(multi_tx > 0, "COVERAGE: blocks with SEVERAL transactions were generated");
    check(matured_blocks > 0, "COVERAGE: matured-coinbase placements were generated");
    check(boundary_slots > 0, "COVERAGE: a placement at the CAPACITY BOUNDARY was generated");
    check(dup_values > 0, "COVERAGE: equal commitments at DISTINCT slots were generated ");
    check(spend_own_output > 0, "COVERAGE: an input spending an output created in the same block was generated");
  }
  printf("     reject codes reached:");
  for (auto& kv : reject_hist)
    printf(" %d:%ld", kv.first, kv.second);
  printf("\n");
  printf("==== ledger PLACED fuzz: %ld rounds, %ld blocks (%ld accepted, %ld rejected), %ld reverts, "
         "%ld commits, %ld reopens, %ld cold-opens, %ld staged-losses | APPLIED hole=%ld beyond-h=%ld, "
         "cold-opens-with-holes=%ld | GENERATED hole=%ld beyond-h=%ld (NOT asserted on) | "
         "shapes: multi-tx=%ld matured=%ld boundary=%ld dup-values=%ld spend-own=%ld | "
         "seed 0x%llx | %s ====\n",
         g_round,
         blocks,
         accepted,
         rejected,
         reverts,
         commits,
         reopens,
         cold_opens,
         lost_staged,
         hole_applied,
         beyond_applied,
         reopen_with_holes,
         hole_gen,
         beyond_gen,
         multi_tx,
         matured_blocks,
         boundary_slots,
         dup_values,
         spend_own_output,
         (unsigned long long)seed,
         g_fail == 0 ? "PASS" : "FAIL");
  delete sut;
  return g_fail == 0 ? 0 : 1;
}
