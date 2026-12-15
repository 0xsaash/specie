// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Disk and crash test for the incremental ledger engine (indexed_engine_inc.hpp), which stores
// the coin map as keyed 'K' entries, a free-set 'F' mirror and H in the node batch.
// Standalone main() using fork and SIGKILL, with one LevelDB handle per directory. Checks:
// 1. (root, H, free) match the in-memory LedgerState oracle across commits and a clean reopen;
//    reopen reads stay far below the live count and later lookups resolve.
// 2. A committed checkpoint survives SIGKILL; uncommitted ops are lost and recovery returns to it.
// 3. The map-count == H - free audit holds after a crash, and a deliberately torn commit
//    (a node written without its map entry) is detected.
#include "crash_harness.hpp"
#include "indexed_engine_inc.hpp"
#include "indexed_ledger.hpp"

#include <sys/wait.h>
#include <unistd.h>

#include <chrono>
#include <csignal>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <vector>

using namespace specie_core;
namespace fs = std::filesystem;

static const int DEPTH = 30;
static int g_pass = 0, g_fail = 0;
static void check(bool ok, const char* n) {
  if (ok) {
    g_pass++;
    printf("  OK   %s\n", n);
  } else {
    g_fail++;
    printf("  FAIL %s\n", n);
  }
}
static W12 cm(uint64_t s) {
  W12 a;
  for (int i = 0; i < 12; i++)
    a[i] = (uint32_t)((s * 2654435761u + i * 40503u) % KB::P);
  return h2(a, a);
}

static bool same(const LedgerState& o, IncIndexedState& p) {
  return o.root() == p.root() && o.alloc.h == p.alloc.h && o.alloc.effective_free() == p.alloc.effective_free() &&
         o.alloc.holes == p.alloc.holes;
}
struct AllocSnap {
  uint64_t h;
  std::set<uint64_t> free, pending;
  std::map<uint64_t, uint64_t> holes;
  bool operator==(const AllocSnap& o) const {
    return h == o.h && free == o.free && pending == o.pending && holes == o.holes;
  }
};
static AllocSnap snap(const LedgerAllocator& a) {
  return AllocSnap{a.h, a.free, a.pending, a.holes};
}
static bool consistent(IncIndexedState& p) {
  return p.tree.store.backend.kv_value_bytes('K') / 8 ==
         p.alloc.h - p.alloc.free.size() - p.alloc.hole_slots() - p.alloc.pending.size();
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
  for (auto& cm : b.coinbase_matured) {
    s.create(cm, e);
    j.push_back(e);
  }
  for (auto& tx : b.txs)
    for (auto& out : tx.outputs) {
      s.create(out, e);
      j.push_back(e);
    }
  return j;
}

int main() {
  fs::path dir = fs::temp_directory_path() / ("specie_ledger_inc_ldb_test_" + std::to_string(::getpid()));
  uint64_t st = 0x9E3779B97F4A7C15ull;
  auto rnd = [&]() {
    st ^= st << 13;
    st ^= st >> 7;
    st ^= st << 17;
    return st;
  };

  {
    fs::remove_all(dir);
    LedgerState oracle(DEPTH);
    bool diff = true;
    size_t max_reopen_reads = 0;
    uint64_t seed = 0;
    {
      IncIndexedState sut(DEPTH);
      sut.open(dir.string());
      std::vector<W12> committed;
      for (int blk = 0; blk < 150; blk++) {
        size_t ndel = committed.empty() ? 0 : (size_t)(rnd() % 4);
        std::vector<W12> dels;
        for (size_t i = 0; i < ndel && !committed.empty(); i++) {
          size_t k = rnd() % committed.size();
          dels.push_back(committed[k]);
          committed[k] = committed.back();
          committed.pop_back();
        }
        int nins = 1 + (int)(rnd() % 6);
        std::vector<W12> ins;
        for (int i = 0; i < nins; i++)
          ins.push_back(cm(++seed));
        for (auto& c : dels) {
          LedgerJournal j;
          oracle.spend(c, j);
          sut.spend(c);
        }
        for (auto& c : ins) {
          LedgerJournal j;
          oracle.create(c, j);
          sut.create(c);
          committed.push_back(c);
        }
        if (!same(oracle, sut))
          diff = false;
        sut.commit();
        oracle.commit();
        if (blk % 8 == 7) {
          size_t r0 = sut.tree.store.backend_reads;
          bool ok = sut.reopen();
          max_reopen_reads = std::max(max_reopen_reads, sut.tree.store.backend_reads - r0);
          if (!ok || !same(oracle, sut))
            diff = false;
        }
      }
      check(diff, "(root,H,free) tracks the oracle across 150 blocks (deletes-first) + in-proc reopens");
      check(max_reopen_reads < oracle.map.size(), "reopen is FLAT (reads << live; map NOT bulk-loaded)");
    }
    IncIndexedState fresh(DEPTH);
    fresh.open(dir.string());
    bool ok = fresh.reopen();
    bool looks = true;
    for (auto& kv : oracle.map)
      if (fresh.lookup(kv.first) != std::optional<uint64_t>(*kv.second.begin()))
        looks = false;
    check(ok && same(oracle, fresh) && consistent(fresh) && looks,
          "clean reopen recovers (root,H,free) + every map lookup resolves to the oracle's index");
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
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      for (auto& c : base)
        s.create(c);
      s.commit();
      die();
    });
    {
      IncIndexedState fresh(DEPTH);
      fresh.open(dir.string());
      bool ok = fresh.reopen();
      bool looks = true;
      for (auto& kv : ob.map)
        if (fresh.lookup(kv.first) != std::optional<uint64_t>(*kv.second.begin()))
          looks = false;
      check(killed_a && ok && same(ob, fresh) && looks, "C1(a) committed (root,H,free,map) durable across SIGKILL");
      check(consistent(fresh), "recovered map/free consistent (map-count == H - free)");
    }
    bool killed_b = fork_then_kill([&](auto die) {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      s.reopen();
      for (auto& c : extra)
        s.create(c);
      die();
    });
    {
      IncIndexedState fresh(DEPTH);
      fresh.open(dir.string());
      bool ok = fresh.reopen();
      check(killed_b && ok && same(ob, fresh) && consistent(fresh),
            "C1(b) un-committed ops lost; snaps back to checkpoint (old-XOR-new)");
    }
  }

  {
    fs::remove_all(dir);
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      for (uint64_t i = 1; i <= 50; i++)
        s.create(cm(i));
      s.commit();
      uint64_t idx;
      bool fr;
      s.alloc.allocate(idx, fr);
      OpDelta d;
      s.tree.tree_insert(idx_w8(idx), cm(9999), d);
      s.commit();
    }
    IncIndexedState fresh(DEPTH);
    fresh.open(dir.string());
    fresh.reopen();
    check(!consistent(fresh) && fresh.lookup(cm(9999)) == std::nullopt,
          "NEGATIVE: a node committed without its same-batch map kv is DETECTED (map/tree torn)");
  }

  {
    fs::remove_all(dir);
    {
      LedgerState oracle(DEPTH);
      IncIndexedState sut(DEPTH);
      sut.open(dir.string());
      std::vector<W12> committed;
      uint64_t seed = 0;
      for (int i = 0; i < 40; i++) {
        W12 c = cm(++seed);
        LedgerJournal j;
        oracle.create(c, j);
        sut.create(c);
        committed.push_back(c);
      }
      sut.commit();
      bool emit_eq = true, ar_eq = true;
      for (int blk = 0; blk < 80; blk++) {
        LedgerBlock b;
        LedgerBlock::Tx tx;
        size_t ndel = committed.empty() ? 0 : (size_t)(rnd() % 4);
        for (size_t i = 0; i < ndel && !committed.empty(); i++) {
          size_t k = rnd() % committed.size();
          tx.inputs.push_back(committed[k]);
          committed[k] = committed.back();
          committed.pop_back();
        }
        int nins = 1 + (int)(rnd() % 5);
        for (int i = 0; i < nins; i++)
          tx.outputs.push_back(cm(++seed));
        b.txs.push_back(tx);

        std::vector<LedgerJournal> oj;
        ledger_apply_block(oracle, b, oj);
        std::vector<LedgerJournal> sj = sut_apply(sut, b);
        if (!jeq(oj, sj))
          emit_eq = false;
        if (!same(oracle, sut))
          ar_eq = false;

        if (rnd() % 2 == 0) {
          ledger_revert(oracle, oj);
          sut.revert(sj);
          for (auto& o : tx.outputs) {
            (void)o;
          }
          for (auto& in : tx.inputs)
            committed.push_back(in);
          if (!same(oracle, sut))
            ar_eq = false;
          sut.commit();
        } else {
          for (auto& o : tx.outputs)
            committed.push_back(o);
          sut.commit();
        }
      }
      check(emit_eq, "journal-emit: IncIndexedState create/spend emit the LedgerJournal identically to LedgerState");
      check(ar_eq, "apply/revert differential: durable (root,H,free) == oracle, incl. revert-then-apply w/o commit");
    }

    fs::remove_all(dir);
    W12 r0{};
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      W12 A = cm(1001), B = cm(1002), C = cm(1003), D = cm(1004), E = cm(1005);
      for (auto& x : {A, B, C})
        s.create(x);
      s.commit();
      r0 = s.root();
      LedgerBlock blk;
      {
        LedgerBlock::Tx t;
        t.inputs = {A, C};
        t.outputs = {D, E};
        blk.txs.push_back(t);
      }
      std::vector<LedgerJournal> j = sut_apply(s, blk);
      s.commit();
      bool moved = (s.root() != r0);
      s.revert(j);
      s.commit();
      check(moved && s.root() == r0,
            "2a counterexample on the durable engine: revert via LedgerJournal restores r0 exactly");
    }
    IncIndexedState fr(DEPTH);
    fr.open(dir.string());
    fr.reopen();
    check(fr.root() == r0 && consistent(fr), "reverted state is durable across a cold reopen");
  }

  {
    using Cons = IncIndexedState::Consistency;
    fs::remove_all(dir);
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      for (uint64_t i = 1; i <= 50; i++)
        s.create(cm(i));
      s.commit();
    }
    {
      IncIndexedState fresh(DEPTH);
      fresh.open(dir.string());
      fresh.reopen();
      check(fresh.check_consistency() == Cons::Ok && fresh.check_consistency_full() == Cons::Ok,
            "POSITIVE: a clean recovery passes the cheap and the deep (map/tree/hash) consistency check");
    }
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      s.reopen();
      uint64_t idx;
      bool fr;
      s.alloc.allocate(idx, fr);
      OpDelta d;
      s.tree.tree_insert(idx_w8(idx), cm(9999), d);
      s.commit();
    }
    IncIndexedState torn(DEPTH);
    torn.open(dir.string());
    torn.reopen();
    check(torn.check_consistency_full() == Cons::MapCountMismatch,
          "NEGATIVE: a torn checkpoint (nodes without their map kv) is DETECTED as MapCountMismatch");
  }

  {
    using Cons = IncIndexedState::Consistency;
    fs::remove_all(dir);
    W12 dup = cm(4242);
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      {
        LedgerJournal j;
        s.create(dup, j);
        s.create(dup, j);
      }
      {
        LedgerJournal j;
        s.create(cm(4243), j);
      }
      s.commit();
    }
    IncIndexedState fr(DEPTH);
    fr.open(dir.string());
    fr.reopen();
    check(fr.check_consistency() == Cons::Ok && fr.check_consistency_full() == Cons::Ok && fr.alloc.h == 3 &&
              fr.set_load(dup).size() == 2,
          "healthy store with legal duplicate-value coins passes the deep fsck (no false MapCountMismatch)");
  }

  {
    using Cons = IncIndexedState::Consistency;
    fs::remove_all(dir);
    W12 A = cm(0x5A), B = cm(0x5B);
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      {
        LedgerJournal j;
        s.create(A, j);
        s.create(B, j);
      }
      s.commit();
    }
    bool healthy, caught;
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      s.reopen();
      healthy = (s.check_consistency_full() == Cons::Ok);
      s.tree.store.backend.kv_put(IncIndexedState::mapkey(A), IncIndexedState::u64le(1));
      s.tree.store.backend.kv_put(IncIndexedState::mapkey(B), IncIndexedState::u64le(0));
      s.commit();
    }
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      s.reopen();
      caught = (s.check_consistency_full() == Cons::MapTreeMismatch);
    }
    check(healthy && caught, "count-preserving 'K' map<->tree swap is DETECTED (MapTreeMismatch)");
  }

  {
    fs::remove_all(dir);
    W12 committed_root{}, phantom = cm(2002);
    bool reok = false, staged_visible = false, gone = false, unspendable = false, root_back = false;
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      {
        LedgerJournal j;
        s.create(cm(2001), j);
      }
      s.commit();
      committed_root = s.root();

      {
        LedgerJournal j;
        s.create(phantom, j);
      }
      staged_visible = !s.set_load(phantom).empty();

      reok = s.reopen();
      gone = s.set_load(phantom).empty();
      LedgerJournal je;
      unspendable = (s.spend(phantom, je) == LedgerReject::InputNotInState);
      root_back = (s.root() == committed_root && s.alloc.h == 1);

      s.commit();
    }
    IncIndexedState fr(DEPTH);
    fr.open(dir.string());
    bool frok = fr.reopen();
    bool not_persisted = frok && fr.set_load(phantom).empty() && fr.root() == committed_root && consistent(fr);

    check(reok && staged_visible && gone && unspendable && root_back && not_persisted,
          "reopen() discards a staged-but-uncommitted block (no phantom coin leaks via kv_ops/overlay)");
  }

  {
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
      LedgerAllocator a;
      a.h = 6;
      a.place_at(2);
      _exit(0);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    check(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT,
          "place_at on a LOST hole set aborts the process (the hazard is a crash, not a divergence)");
  }

  {
    fs::remove_all(dir);
    bool holes_back = false, h_back = false, split_ok = false, audit_ok = false, cons = false;
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      AllocJournal aj;
      s.alloc.place_at(5, &aj);
      s.stage_alloc(aj);
      s.set_at(5, cm(9001));
      s.commit();
    }
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      bool ok = s.reopen();
      holes_back = ok && s.alloc.holes == std::map<uint64_t, uint64_t>{{0, 5}};
      h_back = (s.alloc.h == 6);
      audit_ok = (s.check_consistency_full() == IncIndexedState::Consistency::Ok);
      cons = consistent(s);
      AllocJournal aj;
      s.alloc.place_at(2, &aj);
      s.stage_alloc(aj);
      s.set_at(2, cm(9002));
      s.commit();
      split_ok = s.alloc.holes == std::map<uint64_t, uint64_t>{{0, 2}, {3, 5}};
    }
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      bool ok = s.reopen();
      split_ok = split_ok && ok && s.alloc.holes == std::map<uint64_t, uint64_t>{{0, 2}, {3, 5}} &&
                 s.check_consistency_full() == IncIndexedState::Consistency::Ok && consistent(s);
    }
    check(holes_back && h_back && split_ok && audit_ok && cons,
          "holes survive commit->reopen; a placed create INTO a hole then succeeds and re-persists");
  }

  {
    fs::remove_all(dir);
    bool drew_hole = false, holes_after = false, pairs_ok = false;
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      AllocJournal aj;
      s.alloc.place_at(5, &aj);
      s.stage_alloc(aj);
      s.set_at(5, cm(9101));
      s.commit();
      LedgerJournal j;
      s.create(cm(9102), j);
      drew_hole = (j.index == 0 && j.ev == LedgerJournal::Recycled);
      s.commit();
    }
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      bool ok = s.reopen();
      holes_after = ok && s.alloc.holes == std::map<uint64_t, uint64_t>{{1, 5}};
      pairs_ok = consistent(s) && s.check_consistency_full() == IncIndexedState::Consistency::Ok;
    }
    check(drew_hole && holes_after && pairs_ok,
          "allocate() consuming a hole is persisted (the path with no durable mirror)");
  }

  {
    LedgerAllocator a;
    a.h = 10;
    a.free = {7};
    a.holes = {{0, 3}, {4, 6}};
    bool all_ok = true;
    {
      AllocSnap b = snap(a);
      AllocJournal j;
      a.place_at(12, &j);
      a.undo(j);
      all_ok = all_ok && snap(a) == b;
    }
    {
      AllocSnap b = snap(a);
      AllocJournal j;
      a.place_at(1, &j);
      a.undo(j);
      all_ok = all_ok && snap(a) == b;
    }
    {
      AllocSnap b = snap(a);
      AllocJournal j;
      a.place_at(7, &j);
      a.undo(j);
      all_ok = all_ok && snap(a) == b;
    }
    {
      AllocSnap b = snap(a);
      AllocJournal j;
      uint64_t i;
      bool fr;
      a.allocate(i, fr, &j);
      a.undo(j);
      all_ok = all_ok && snap(a) == b;
    }
    {
      AllocSnap b = snap(a);
      AllocJournal j;
      a.defer_free(8, &j);
      a.commit_frees(&j);
      a.undo(j);
      all_ok = all_ok && snap(a) == b;
    }
    check(all_ok, "undo() restores (h, free, holes, pending) EXACTLY for all five primitive sequences");
  }

  {
    fs::remove_all(dir);
    using Cons = IncIndexedState::Consistency;
    bool adjacent = false, past_h = false, overlaps_free = false, healthy = false;
    IncIndexedState s(DEPTH);
    s.open(dir.string());
    {
      LedgerJournal j;
      s.create(cm(9201), j);
    }
    s.commit();
    healthy = (s.check_consistency() == Cons::Ok);
    s.alloc.h = 10;
    s.alloc.holes = {{1, 3}, {3, 5}};
    adjacent = (s.check_consistency() == Cons::HoleSetNotCanonical);
    s.alloc.holes = {{1, 11}};
    past_h = (s.check_consistency() == Cons::HoleSetNotCanonical);
    s.alloc.holes = {{1, 5}};
    s.alloc.free = {2};
    overlaps_free = (s.check_consistency() == Cons::HoleSetNotCanonical);
    check(healthy && adjacent && past_h && overlaps_free,
          "non-canonical hole sets are REFUSED (adjacent / past H / overlapping the free-set)");
  }

  {
    fs::remove_all(dir);
    bool freed_in_ram = false, on_disk = false, recycled = false;
    W12 a = cm(9301), b = cm(9302);
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      {
        LedgerJournal j;
        s.create(a, j);
      }
      {
        LedgerJournal j;
        s.create(b, j);
      }
      s.commit();
      AllocJournal aj;
      {
        LedgerJournal j;
        s.spend(a, j, &aj);
      }
      s.finish_block(aj);
      freed_in_ram = (s.alloc.free.count(0) == 1 && s.alloc.pending.empty());
      s.commit();
    }
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      bool ok = s.reopen();
      on_disk = ok && s.alloc.free.count(0) == 1;
      LedgerJournal j;
      s.create(cm(9303), j);
      recycled = (j.index == 0 && j.ev == LedgerJournal::Recycled);
    }
    check(freed_in_ram && on_disk && recycled,
          "a block completed via finish_block() keeps its frees on disk (finding-1 regression)");
  }

  {
    fs::remove_all(dir);
    bool exact = false, kv_exact = false;
    AllocSnap before{};
    W12 root_before{};
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      AllocJournal aj;
      s.alloc.place_at(5, &aj);
      s.stage_alloc(aj);
      s.set_at(5, cm(9401));
      s.commit();
      before = snap(s.alloc);
      root_before = s.root();

      std::vector<LedgerJournal> blk;
      AllocJournal blk_aj;
      LedgerJournal j;
      s.create(cm(9402), j, &blk_aj);
      blk.push_back(j);
      s.spend(cm(9401), j, &blk_aj);
      blk.push_back(j);
      s.revert(blk, &blk_aj);
      exact = (snap(s.alloc) == before && s.root() == root_before);
      s.commit();
    }
    {
      IncIndexedState f(DEPTH);
      f.open(dir.string());
      kv_exact = f.reopen() && snap(f.alloc) == before && f.root() == root_before &&
                 f.check_consistency_full() == IncIndexedState::Consistency::Ok;
    }
    check(exact && kv_exact, "rollback of a staged block restores the allocator EXACTLY, incl. a hole-drawn create");
  }

  {
    fs::remove_all(dir);
    bool after_b2 = false, after_b1 = false, cold = false;
    AllocSnap s0{}, s1{};
    W12 r0{}, r1{};
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      AllocJournal aj0;
      s.alloc.place_at(5, &aj0);
      s.stage_alloc(aj0);
      s.set_at(5, cm(9501));
      s.commit();
      s0 = snap(s.alloc);
      r0 = s.root();

      std::vector<LedgerJournal> b1;
      AllocJournal a1;
      LedgerJournal j;
      s.create(cm(9502), j, &a1);
      b1.push_back(j);
      s1 = snap(s.alloc);
      r1 = s.root();

      std::vector<LedgerJournal> b2;
      AllocJournal a2;
      s.create(cm(9503), j, &a2);
      b2.push_back(j);

      s.revert(b2, &a2);
      after_b2 = (snap(s.alloc) == s1 && s.root() == r1);
      s.revert(b1, &a1);
      after_b1 = (snap(s.alloc) == s0 && s.root() == r0);
      s.commit();
    }
    {
      IncIndexedState f(DEPTH);
      f.open(dir.string());
      cold = f.reopen() && snap(f.alloc) == s0 && f.root() == r0 &&
             f.check_consistency_full() == IncIndexedState::Consistency::Ok;
    }
    check(after_b2 && after_b1 && cold,
          "two staged blocks revert LIFO to their own snapshots (per-caller journals, not one shared)");
  }

  {
    fs::remove_all(dir);
    bool diff_ok = true, rejects_seen = false, accepts_seen = false;
    size_t nrej = 0, nacc = 0;
    {
      LedgerState oracle(DEPTH);
      IncIndexedState sut(DEPTH);
      sut.open(dir.string());
      std::vector<std::pair<W12, uint64_t>> seed = {{cm(9601), 2}, {cm(9602), 7}, {cm(9603), 8}};
      {
        PlacedLedgerBlock b;
        b.coinbase_matured = seed;
        std::vector<PlacedJournal> oj, sj;
        AllocJournal aj;
        LedgerReject ro = ledger_apply_block_placed(oracle, b, oj);
        LedgerReject rs = sut.apply_block_placed(b, sj, aj);
        if (ro != rs || oracle.root() != sut.root())
          diff_ok = false;
        sut.commit();
      }
      std::vector<std::pair<W12, uint64_t>> live = seed;
      uint64_t sd = 700;
      for (int blk = 0; blk < 120 && diff_ok; blk++) {
        PlacedLedgerBlock b;
        PlacedLedgerBlock::Tx tx;
        size_t nin = live.empty() ? 0 : (size_t)(rnd() % 3);
        std::vector<size_t> picked;
        for (size_t k = 0; k < nin && picked.size() < live.size(); k++) {
          size_t idx = rnd() % live.size();
          if (std::find(picked.begin(), picked.end(), idx) == picked.end())
            picked.push_back(idx);
        }
        for (size_t idx : picked)
          tx.inputs.push_back(live[idx]);
        int nout = 1 + (int)(rnd() % 3);
        for (int k = 0; k < nout; k++) {
          W12 c = cm(++sd);
          uint64_t slot;
          switch (rnd() % 5) {
          case 0:
            slot = sut.alloc.holes.empty() ? sut.alloc.h : sut.alloc.holes.begin()->first;
            break;
          case 1:
            slot = sut.alloc.h + (rnd() % 4);
            break;
          case 2:
            slot = live.empty() ? sut.alloc.h : live[rnd() % live.size()].second;
            break;
          case 3:
            slot = picked.empty() ? sut.alloc.h : tx.inputs[rnd() % tx.inputs.size()].second;
            break;
          default:
            slot = sut.alloc.h;
            break;
          }
          tx.outputs.push_back({c, slot});
        }
        b.txs.push_back(tx);

        std::vector<PlacedJournal> oj, sj;
        AllocJournal aj;
        LedgerReject ro = ledger_apply_block_placed(oracle, b, oj);
        LedgerReject rs = sut.apply_block_placed(b, sj, aj);
        if (ro != rs) {
          diff_ok = false;
          break;
        }
        if (oracle.root() != sut.root()) {
          diff_ok = false;
          break;
        }
        if (ro != LedgerReject::Ok) {
          nrej++;
          rejects_seen = true;
          sut.revert_placed(sj, aj);
        } else {
          nacc++;
          accepts_seen = true;
          for (size_t idx : picked) {
            live[idx] = live.back();
            live.pop_back();
          }
          for (auto& o : tx.outputs)
            live.push_back(o);
          oracle.commit();
          sut.commit();
        }
      }
    }
    check(diff_ok && rejects_seen && accepts_seen,
          "placed applicator matches the reference on (root, reject CODE) across a placement corpus");
    printf("       [corpus: %zu accepted, %zu rejected]\n", nacc, nrej);
  }

  {
    fs::remove_all(dir);
    bool refused = false, coin_intact = false, root_unchanged = false;
    IncIndexedState s(DEPTH);
    s.open(dir.string());
    W12 victim = cm(9701);
    {
      PlacedLedgerBlock b;
      b.coinbase_matured = {{victim, 3}};
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      s.apply_block_placed(b, j, aj);
      s.commit();
    }
    W12 root_before = s.root();
    s.alloc.holes[3] = 4;
    {
      PlacedLedgerBlock b;
      PlacedLedgerBlock::Tx tx;
      tx.outputs.push_back({cm(9702), 3});
      b.txs.push_back(tx);
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      refused = (s.apply_block_placed(b, j, aj) == LedgerReject::OutputSlotOccupied);
    }
    coin_intact = (s.set_load(victim) == std::vector<uint64_t>{3});
    root_unchanged = (s.root() == root_before);
    check(refused && coin_intact && root_unchanged,
          "a placed create onto a live slot is refused even with `holes` lying (tree is authority)");
  }

  {
    using LR = LedgerReject;
    const uint64_t OOR = LEDGER_CAPACITY;
    struct Case {
      const char* name;
      W12 c;
      uint64_t slot;
    };
    std::vector<Case> cases = {
        {"zero commitment, legal slot", W12ZERO, 9},
        {"zero commitment AND out of range", W12ZERO, OOR},
        {"zero commitment AND live slot", W12ZERO, 4},
        {"out of range, valid commitment", cm(9801), OOR},
        {"live slot, valid commitment", cm(9802), 4},
        {"legal", cm(9803), 9},
    };
    bool all_eq = true;
    std::string mism;
    for (auto& cs : cases) {
      fs::remove_all(dir);
      LedgerState oracle(DEPTH);
      IncIndexedState sut(DEPTH);
      sut.open(dir.string());
      {
        PlacedLedgerBlock b;
        b.coinbase_matured = {{cm(9800), 4}};
        std::vector<PlacedJournal> oj, sj;
        AllocJournal aj;
        ledger_apply_block_placed(oracle, b, oj);
        sut.apply_block_placed(b, sj, aj);
        sut.commit();
        oracle.commit();
      }
      PlacedLedgerBlock b;
      PlacedLedgerBlock::Tx tx;
      tx.outputs.push_back({cs.c, cs.slot});
      b.txs.push_back(tx);
      std::vector<PlacedJournal> oj, sj;
      AllocJournal aj;
      LR ro = ledger_apply_block_placed(oracle, b, oj);
      LR rs = sut.apply_block_placed(b, sj, aj);
      if (ro != rs || oracle.root() != sut.root()) {
        all_eq = false;
        mism += std::string(" [") + cs.name + ": oracle=" + std::to_string((int)ro) +
                " sut=" + std::to_string((int)rs) + "]";
      }
    }
    if (!all_eq)
      printf("       mismatches:%s\n", mism.c_str());
    check(all_eq, "reject CODE agrees on doubly-illegal blocks (pins which check fires first)");
  }

  {
    fs::remove_all(dir);
    using Cons = IncIndexedState::Consistency;
    bool healthy = false, caught = false;
    W12 victim = cm(9901);
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      AllocJournal aj;
      s.alloc.place_at(1, &aj);
      s.stage_alloc(aj);
      s.set_at(1, victim);
      s.commit();
      healthy = (s.check_consistency_full() == Cons::Ok);
    }
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      s.reopen();
      s.tree.store.backend.kv_del(IncIndexedState::holekey(0));
      s.tree.store.backend.kv_put(IncIndexedState::holekey(1), IncIndexedState::u64le(2));
      s.commit();
    }
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      bool ok = s.reopen();
      caught = ok && s.alloc.holes == std::map<uint64_t, uint64_t>{{1, 2}} &&
               s.check_consistency_full() == Cons::LiveSlotMarkedEmpty;
    }
    check(healthy && caught, "deep audit REFUSES an allocator that marks a LIVE slot empty (count-preserving)");
  }

  {
    fs::remove_all(dir);
    bool exact = false, cold_ok = false;
    AllocSnap before{};
    W12 r0{};
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      {
        LedgerJournal j;
        s.create(cm(9951), j);
        s.create(cm(9952), j);
      }
      s.commit();
      before = snap(s.alloc);
      r0 = s.root();

      std::vector<LedgerJournal> ev;
      AllocJournal aj;
      LedgerJournal j;
      s.spend(cm(9951), j, &aj);
      ev.push_back(j);
      s.finish_block(aj);
      s.revert(ev, &aj);
      exact = (snap(s.alloc) == before && s.root() == r0);
      s.commit();
    }
    {
      IncIndexedState f(DEPTH);
      f.open(dir.string());
      cold_ok = f.reopen() && snap(f.alloc) == before && f.root() == r0;
    }
    check(exact && cold_ok, "finish_block's promotion is journalled, so a completed block reverts exactly");
  }

  {
    bool unopened_throws = false, poisoned_throws = false;
    {
      IncIndexedState s(DEPTH);
      try {
        (void)s.tree.key_present(idx_w8(0));
      } catch (const EnginePoisoned&) {
        unopened_throws = true;
      }
    }
    {
      fs::remove_all(dir);
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      s.tree.store.backend.poison(EnginePoisoned::Cause::Corrupt, "test");
      try {
        (void)s.tree.key_present(idx_w8(0));
      } catch (const EnginePoisoned&) {
        poisoned_throws = true;
      }
    }
    check(unopened_throws && poisoned_throws,
          "key_present throws on an unopened/poisoned engine even with an EMPTY tree");
  }

  {
    fs::remove_all(dir);
    bool rt = false, rejects_junk = false, exact_after_restart = false;
    AllocSnap parent{};
    W12 parent_root{};
    std::vector<uint8_t> blob;
    std::vector<PlacedJournal> ev;
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      {
        PlacedLedgerBlock b;
        b.coinbase_matured = {{cm(9990), 6}};
        std::vector<PlacedJournal> j;
        AllocJournal aj;
        s.apply_block_placed(b, j, aj);
        s.commit();
      }
      parent = snap(s.alloc);
      parent_root = s.root();

      PlacedLedgerBlock b;
      PlacedLedgerBlock::Tx tx;
      tx.inputs.push_back({cm(9990), 6});
      tx.outputs.push_back({cm(9991), 2});
      b.txs.push_back(tx);
      AllocJournal aj;
      LedgerReject r = s.apply_block_placed(b, ev, aj);
      s.commit();
      blob = alloc_journal_encode(aj);
      AllocJournal back;
      rt = (r == LedgerReject::Ok) && alloc_journal_decode(blob, back) && back.size() == aj.size();
      for (size_t k = 0; rt && k < back.size(); k++)
        rt = back[k].kind == aj[k].kind && back[k].a == aj[k].a && back[k].b == aj[k].b;
      AllocJournal junk;
      std::vector<uint8_t> t1 = blob;
      t1.pop_back();
      std::vector<uint8_t> t2 = blob;
      t2.push_back(0);
      std::vector<uint8_t> t3 = blob;
      if (t3.size() > 4)
        t3[4] = 99;
      rejects_junk = !alloc_journal_decode(t1, junk) && !alloc_journal_decode(t2, junk) &&
                     !alloc_journal_decode(t3, junk) && alloc_journal_decode(blob, junk);
    }
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      bool ok = s.reopen();
      AllocJournal decoded;
      ok = ok && alloc_journal_decode(blob, decoded);
      if (ok)
        s.revert_placed(ev, decoded);
      s.commit();
      exact_after_restart = ok && snap(s.alloc) == parent && s.root() == parent_root &&
                            s.check_consistency_full() == IncIndexedState::Consistency::Ok;
    }
    {
      IncIndexedState f(DEPTH);
      f.open(dir.string());
      exact_after_restart = exact_after_restart && f.reopen() && snap(f.alloc) == parent && f.root() == parent_root;
    }
    check(
        rt && rejects_junk && exact_after_restart,
        "AllocJournal codec round-trips, fails closed, and restores exactly across apply->commit->RESTART->disconnect");
  }

  {
    fs::remove_all(dir);
    bool exact = false, root_same = false, durable = false, rejected = false;
    AllocSnap before{};
    W12 root_before{};
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      {
        PlacedLedgerBlock b;
        b.coinbase_matured = {{cm(9120), 4}};
        std::vector<PlacedJournal> j;
        AllocJournal aj;
        s.apply_block_placed(b, j, aj);
        s.commit();
      }
      before = snap(s.alloc);
      root_before = s.root();

      PlacedLedgerBlock b;
      PlacedLedgerBlock::Tx tx;
      tx.inputs.push_back({cm(9120), 4});
      tx.outputs.push_back({cm(9121), 1});
      tx.outputs.push_back({cm(9122), 2});
      tx.outputs.push_back({cm(9121), 1});
      b.txs.push_back(tx);
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      rejected = (s.apply_block_placed(b, j, aj) == LedgerReject::OutputSlotOccupied);
      exact = (snap(s.alloc) == before);
      root_same = (s.root() == root_before);
      s.commit();
    }
    {
      IncIndexedState f(DEPTH);
      f.open(dir.string());
      durable = f.reopen() && snap(f.alloc) == before && f.root() == root_before &&
                f.check_consistency_full() == IncIndexedState::Consistency::Ok;
    }
    check(rejected && exact && root_same && durable,
          "a REJECTED placed block restores the allocator exactly, and the parent state is durable");
  }

  {
    fs::remove_all(dir);
    bool drew_hole = false, holes_ok = false, audit_ok = false;
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      PlacedLedgerBlock b;
      b.coinbase_matured = {{cm(9130), 6}};
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      s.apply_block_placed(b, j, aj);
      s.commit();
    }
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      s.reopen();
      LedgerJournal j;
      s.create(cm(9131), j);
      drew_hole = (j.index == 0 && j.ev == LedgerJournal::Recycled);
      s.commit();
    }
    {
      IncIndexedState f(DEPTH);
      f.open(dir.string());
      holes_ok = f.reopen() && f.alloc.holes == std::map<uint64_t, uint64_t>{{1, 6}};
      audit_ok = consistent(f) && f.check_consistency_full() == IncIndexedState::Consistency::Ok;
    }
    check(drew_hole && holes_ok && audit_ok,
          "placed apply then an ordinary mint interoperate across a restart (hole consumed, audit Ok)");
  }

  {
    fs::remove_all(dir);
    const int NB = 3;
    std::vector<AllocSnap> snaps;
    std::vector<W12> roots;
    std::vector<std::vector<PlacedJournal>> events(NB);
    fs::path jdir = dir.string() + "_journals";
    fs::remove_all(jdir);
    fs::create_directories(jdir);
    auto jpath = [&](int i) { return jdir / ("J" + std::to_string(i) + ".bin"); };
    bool applied = true;
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      {
        PlacedLedgerBlock b;
        b.coinbase_matured = {{cm(9200), 9}};
        std::vector<PlacedJournal> j;
        AllocJournal aj;
        applied &= (s.apply_block_placed(b, j, aj) == LedgerReject::Ok);
        s.commit();
      }
      snaps.push_back(snap(s.alloc));
      roots.push_back(s.root());

      for (int i = 0; i < NB; i++) {
        PlacedLedgerBlock b;
        PlacedLedgerBlock::Tx tx;
        tx.inputs.push_back(i == 0 ? std::make_pair(cm(9200), (uint64_t)9)
                                   : std::make_pair(cm(9300 + (i - 1) * 2), (uint64_t)(2 * i - 2)));
        tx.outputs.push_back({cm(9300 + i * 2), (uint64_t)(2 * i)});
        tx.outputs.push_back({cm(9301 + i * 2), s.alloc.h + 2});
        if (i > 0 && !s.alloc.free.empty())
          tx.outputs.push_back({cm(9400 + i), *s.alloc.free.begin()});
        b.txs.push_back(tx);
        AllocJournal aj;
        applied &= (s.apply_block_placed(b, events[i], aj) == LedgerReject::Ok);
        s.commit();
        {
          std::vector<uint8_t> blob = alloc_journal_encode(aj);
          std::ofstream f(jpath(i), std::ios::binary);
          f.write(reinterpret_cast<const char*>(blob.data()), (std::streamsize)blob.size());
          applied &= f.good();
        }
        snaps.push_back(snap(s.alloc));
        roots.push_back(s.root());
      }
    }
    bool walked_back = applied;
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      walked_back &= s.reopen();
      walked_back &= (snap(s.alloc) == snaps[NB] && s.root() == roots[NB]);
      for (int i = NB - 1; i >= 0; i--) {
        std::vector<uint8_t> blob;
        {
          std::ifstream f(jpath(i), std::ios::binary);
          blob.assign(std::istreambuf_iterator<char>(f), std::istreambuf_iterator<char>());
          if (!f.eof() && f.fail()) {
            walked_back = false;
            break;
          }
        }
        AllocJournal aj;
        if (!alloc_journal_decode(blob, aj)) {
          walked_back = false;
          break;
        }
        s.revert_placed(events[i], aj);
        s.commit();
        if (!(snap(s.alloc) == snaps[i] && s.root() == roots[i])) {
          walked_back = false;
          printf("       [mismatch after disconnecting block %d]\n", i);
          break;
        }
      }
      walked_back &= (s.check_consistency_full() == IncIndexedState::Consistency::Ok);
    }
    {
      IncIndexedState f(DEPTH);
      f.open(dir.string());
      walked_back &= f.reopen() && snap(f.alloc) == snaps[0] && f.root() == roots[0];
    }
    fs::remove_all(jdir);
    check(walked_back,
          "connect x3 -> checkpoint -> engine cold-reopen -> LIFO disconnect, AllocJournals read back from FILES");
  }

  {
    fs::remove_all(dir);
    {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      PlacedLedgerBlock b;
      b.coinbase_matured = {{cm(9601), 40}};
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      s.apply_block_placed(b, j, aj);
      s.commit();
    }
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      if (!s.reopen())
        _exit(2);
      PlacedLedgerBlock b;
      PlacedLedgerBlock::Tx tx;
      tx.outputs.push_back({cm(9602), 17});
      b.txs.push_back(tx);
      std::vector<PlacedJournal> ev;
      AllocJournal aj;
      if (s.apply_block_placed(b, ev, aj) != LedgerReject::Ok)
        _exit(3);
      AllocJournal empty;
      s.revert_placed(ev, empty);
      _exit(0);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    check(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT,
          "revert_placed REFUSES an OMITTED allocator journal (sanity check, not pairing proof)");
  }

  {
    auto one = [](AllocPrim::Kind k, uint64_t a, uint64_t b) {
      AllocJournal j;
      j.push_back(AllocPrim{k, a, b});
      return alloc_journal_encode(j);
    };
    struct C {
      const char* n;
      std::vector<uint8_t> v;
      bool want;
    };
    std::vector<C> cases = {
        {"HoleIns [8,3) inverted", one(AllocPrim::HoleIns, 8, 3), false},
        {"HoleIns [5,5) empty", one(AllocPrim::HoleIns, 5, 5), false},
        {"HoleErase [8,3) inverted", one(AllocPrim::HoleErase, 8, 3), false},
        {"HoleIns [0,CAP] boundary", one(AllocPrim::HoleIns, 0, LEDGER_CAPACITY), true},
        {"HoleIns [0,CAP+1) past end", one(AllocPrim::HoleIns, 0, LEDGER_CAPACITY + 1), false},
        {"FreeIns slot=CAP", one(AllocPrim::FreeIns, LEDGER_CAPACITY, 0), false},
        {"FreeIns slot=CAP-1", one(AllocPrim::FreeIns, LEDGER_CAPACITY - 1, 0), true},
        {"PendIns with b!=0", one(AllocPrim::PendIns, 5, 7), false},
        {"SetH h=CAP", one(AllocPrim::SetH, LEDGER_CAPACITY, 0), true},
        {"SetH h=CAP+1", one(AllocPrim::SetH, LEDGER_CAPACITY + 1, 0), false},
        {"HoleIns [1,9) healthy", one(AllocPrim::HoleIns, 1, 9), true},
    };
    bool all_ok = true;
    for (auto& c : cases) {
      AllocJournal o;
      bool got = alloc_journal_decode(c.v, o);
      if (got != c.want) {
        all_ok = false;
        printf("       [%s: decode=%d want=%d]\n", c.n, (int)got, (int)c.want);
      }
    }
    check(all_ok, "the codec refuses bad VALUES (inverted/empty ranges, out-of-range slots), not just bad syntax");
  }

  {
    fs::remove_all(dir);
    IncIndexedState s(DEPTH);
    s.open(dir.string());
    PlacedLedgerBlock seed;
    seed.coinbase_matured = {{cm(98001), 5}, {cm(98002), 6}, {cm(98003), 10}};
    std::vector<PlacedJournal> ev;
    AllocJournal aj;
    check(s.apply_block_placed(seed, ev, aj) == LedgerReject::Ok, "seed applies");
    s.commit();
    PlacedLedgerBlock spend;
    PlacedLedgerBlock::Tx tx0;
    tx0.inputs = {{cm(98002), 6}};
    spend.txs.push_back(tx0);
    check(s.apply_block_placed(spend, ev, aj) == LedgerReject::Ok, "seed free slot applies");
    s.commit();
    AllocSnap parent = snap(s.alloc);
    W12 parent_root = s.root();
    uint64_t parent_hole_slots = s.alloc.hole_slots();
    PlacedLedgerBlock block;
    PlacedLedgerBlock::Tx tx;
    tx.outputs = {{cm(98101), 2}, {cm(98102), 6}, {cm(98103), 14}};
    block.txs.push_back(tx);
    check(s.apply_block_placed(block, ev, aj) == LedgerReject::Ok, "hole/free/high-water block applies");
    s.commit();
    AllocSnap post = snap(s.alloc);
    W12 post_root = s.root();
    check(s.validate_placed_undo(ev, aj), "honest completed undo passes preflight");
    auto refused = [&](const AllocJournal& bad, const char* label) {
      AllocJournal decoded;
      bool decodes = alloc_journal_decode(alloc_journal_encode(bad), decoded);
      bool reject = decodes && !s.validate_placed_undo(ev, decoded);
      check(reject && snap(s.alloc) == post && s.root() == post_root, label);
    };
    AllocJournal bad = aj;
    for (auto& p : bad)
      if (p.kind == AllocPrim::SetH)
        p.a = 9;
    refused(bad, "wrong SetH is refused before mutation");
    bad = aj;
    for (auto& p : bad)
      if (p.kind == AllocPrim::FreeErase)
        p.a = 5;
    refused(bad, "wrong FreeErase slot is refused before mutation");
    bad = aj;
    for (auto& p : bad)
      if (p.kind == AllocPrim::HoleErase) {
        p.a = 1;
        p.b = 6;
      }
    LedgerAllocator candidate = s.alloc;
    candidate.undo(bad);
    check(candidate.holes_canonical() && candidate.hole_slots() == parent_hole_slots && candidate.in_hole(5) &&
              !candidate.in_hole(0),
          "range substitution is canonical and count-preserving but changes untouched slots");
    refused(bad, "count-preserving hole substitution is refused before mutation");
    bad = aj;
    bad.erase(std::remove_if(bad.begin(),
                             bad.end(),
                             [](const AllocPrim& p) { return p.kind == AllocPrim::HoleIns && p.a == 11; }),
              bad.end());
    refused(bad, "omitted HoleIns is refused before mutation");
    bad = aj;
    for (auto& p : bad)
      if (p.kind == AllocPrim::HoleIns && p.a == 0)
        p.b = 1;
    refused(bad, "wrong HoleIns end is refused even when inverse erase finds its start");
    bad = aj;
    std::swap(bad[1], bad[2]);
    refused(bad, "reordered primitives are refused before mutation");
    auto wrong_events = ev;
    wrong_events[0].commitment = cm(99999);
    check(!s.validate_placed_undo(wrong_events, aj) && snap(s.alloc) == post && s.root() == post_root,
          "wrong created commitment is refused before mutation");
    s.revert_placed(ev, aj);
    s.commit();
    check(snap(s.alloc) == parent && s.root() == parent_root &&
              s.check_consistency_full() == IncIndexedState::Consistency::Ok,
          "rejected preflights leave a usable engine and honest undo restores the parent");
  }

  {
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      if (!s.reopen())
        _exit(2);
      PlacedLedgerBlock b;
      b.coinbase_matured = {{cm(98201), 2}};
      std::vector<PlacedJournal> ev;
      AllocJournal aj;
      if (s.apply_block_placed(b, ev, aj) != LedgerReject::Ok)
        _exit(3);
      for (auto& p : aj)
        if (p.kind == AllocPrim::HoleErase) {
          p.a = 1;
          p.b = 6;
        }
      s.revert_placed(ev, aj);
      _exit(0);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    check(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT,
          "revert_placed itself halts on a count-preserving corrupt range");
  }

  {
    fs::remove_all(dir);
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      W12 bad{};
      for (int i = 0; i < 12; i++)
        bad[i] = 1;
      bad[0] = KB::P + 7;
      if (is_canonical(bad))
        _exit(5);
      PlacedLedgerBlock b;
      b.coinbase_matured = {{bad, 3}};
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      (void)s.apply_block_placed(b, j, aj);
      _exit(0);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    check(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT,
          "a non-canonical commitment is refused AT APPLY (poison, not a verdict, not deferred to undo)");
  }

  {
    auto reject_ms = [&](long holes_target) {
      fs::remove_all(dir);
      IncIndexedState s(DEPTH);
      s.open(dir.string());
      for (long k = 0; k < holes_target; k++) {
        AllocJournal aj;
        s.alloc.place_at((uint64_t)(2 * k), &aj);
        s.stage_alloc(aj);
        s.set_at((uint64_t)(2 * k), cm(1500000 + k));
      }
      s.commit();
      auto block = [&]() {
        PlacedLedgerBlock b;
        PlacedLedgerBlock::Tx tx;
        uint64_t hole = s.alloc.holes.begin()->first;
        tx.outputs.push_back({cm(1600001), hole});
        tx.outputs.push_back({cm(1600002), hole});
        b.txs.push_back(tx);
        return b;
      };
      {
        std::vector<PlacedJournal> j;
        AllocJournal aj;
        s.apply_block_placed(block(), j, aj);
      }
      const int N = 20;
      auto t0 = std::chrono::steady_clock::now();
      for (int i = 0; i < N; i++) {
        std::vector<PlacedJournal> j;
        AllocJournal aj;
        if (s.apply_block_placed(block(), j, aj) != LedgerReject::OutputSlotOccupied)
          return -1.0;
      }
      auto t1 = std::chrono::steady_clock::now();
      return std::chrono::duration<double, std::milli>(t1 - t0).count() / N;
    };
    const double small = reject_ms(1000);
    const double large = reject_ms(20000);
    const double ratio = (small > 0 && large > 0) ? large / small : -1.0;
    printf("       [reject latency: %.4f ms at ~1k holes, %.4f ms at ~20k holes, ratio %.2fx]\n", small, large, ratio);
    check(small > 0 && large > 0 && ratio < 4.0,
          "rejection rollback is FLAT in allocator size (ratio < 4x for 20x the holes; linear would be ~20x)");
  }

  {
    using Cons = IncIndexedState::Consistency;
    for (int variant = 0; variant < 3; variant++) {
      fs::remove_all(dir);
      fs::path jdir = dir.string() + "_j";
      fs::remove_all(jdir);
      fs::create_directories(jdir);
      fs::path jfile = jdir / "block.aj";
      W12 post_root{};
      std::vector<PlacedJournal> ev;
      bool setup = true;
      {
        IncIndexedState s(DEPTH);
        s.open(dir.string());
        {
          PlacedLedgerBlock b;
          b.coinbase_matured = {{cm(9801), 5}};
          std::vector<PlacedJournal> j;
          AllocJournal aj;
          setup &= s.apply_block_placed(b, j, aj) == LedgerReject::Ok;
          s.commit();
        }
        {
          PlacedLedgerBlock b;
          PlacedLedgerBlock::Tx tx;
          tx.inputs.push_back({cm(9801), 5});
          tx.outputs.push_back({cm(9802), s.alloc.h + 1});
          b.txs.push_back(tx);
          std::vector<PlacedJournal> j;
          AllocJournal aj;
          setup &= s.apply_block_placed(b, j, aj) == LedgerReject::Ok;
          s.commit();
        }
        PlacedLedgerBlock b;
        PlacedLedgerBlock::Tx tx;
        tx.outputs.push_back({cm(9803), s.alloc.h + 3});
        if (!s.alloc.free.empty())
          tx.outputs.push_back({cm(9804), *s.alloc.free.begin()});
        b.txs.push_back(tx);
        AllocJournal aj;
        setup &= s.apply_block_placed(b, ev, aj) == LedgerReject::Ok;
        s.commit();
        post_root = s.root();
        std::vector<uint8_t> blob = alloc_journal_encode(aj);
        std::ofstream f(jfile, std::ios::binary);
        f.write(reinterpret_cast<const char*>(blob.data()), (std::streamsize)blob.size());
        setup &= f.good();
      }

      std::vector<uint8_t> blob;
      {
        std::ifstream f(jfile, std::ios::binary);
        blob.assign(std::istreambuf_iterator<char>(f), std::istreambuf_iterator<char>());
      }
      AllocJournal from_disk;
      setup &= alloc_journal_decode(blob, from_disk) && !blob.empty();
      AllocJournal tampered;
      bool touched = false;
      if (variant == 0) {
        tampered = from_disk;
        for (auto& p : tampered)
          if (p.kind == AllocPrim::SetH) {
            p.a = 2;
            touched = true;
          }
      } else if (variant == 1) {
        for (auto& p : from_disk) {
          if (p.kind == AllocPrim::HoleIns) {
            touched = true;
            continue;
          }
          tampered.push_back(p);
        }
      } else {
        tampered = from_disk;
        for (auto& p : tampered)
          if (p.kind == AllocPrim::FreeErase) {
            p.a = p.a + 1;
            touched = true;
          }
      }
      AllocJournal dec;
      const bool still_decodes = alloc_journal_decode(alloc_journal_encode(tampered), dec);

      bool refused = false, untouched = false;
      {
        IncIndexedState s(DEPTH);
        s.open(dir.string());
        if (s.reopen()) {
          AllocSnap before = snap(s.alloc);
          W12 root_before = s.root();
          refused = !s.validate_placed_undo(ev, dec);
          untouched = (snap(s.alloc) == before) && (s.root() == root_before);
        }
      }
      fflush(stdout);
      pid_t pid = fork();
      if (pid == 0) {
        IncIndexedState s(DEPTH);
        s.open(dir.string());
        if (!s.reopen())
          _exit(2);
        s.revert_placed(ev, dec);
        _exit(0);
      }
      int status = 0;
      waitpid(pid, &status, 0);
      const bool died = WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT;
      bool recovered = false;
      {
        IncIndexedState q(DEPTH);
        q.open(dir.string());
        recovered = q.reopen() && q.root() == post_root && q.check_consistency_full() == Cons::Ok;
      }
      fs::remove_all(jdir);

      const char* names[3] = {
          "disk journal with SetH's previous-h rewritten: refused, no live mutation, committed block intact",
          "disk journal with a DROPPED HoleIns (SetH kept): refused, no live mutation, committed block intact",
          "disk journal with a wrong FreeErase slot: refused, no live mutation, committed block intact"};
      if (!touched)
        printf("       [case %d: fixture produced no record of the tampered kind]\n", 4 + variant);
      if (!still_decodes)
        printf("       [case %d: the codec refused it — the check belongs at the preflight]\n", 4 + variant);
      check(setup && touched && still_decodes && refused && untouched && died && recovered, names[variant]);
    }
  }

  {
    using Cons = IncIndexedState::Consistency;
    fs::path cdir = fs::temp_directory_path() / ("specie_ledger_inc_cons_" + std::to_string((unsigned)getpid()));
    auto build = [&]() {
      fs::remove_all(cdir);
      IncIndexedState s(DEPTH);
      s.open(cdir.string());
      for (uint64_t i = 1; i <= 40; i++)
        s.create(cm(i));
      s.commit();
      return s.alloc.h;
    };
    auto raw = [&](auto&& fn) {
      leveldb::DB* db = nullptr;
      leveldb::Options o;
      bool ok = leveldb::DB::Open(o, cdir.string(), &db).ok();
      if (ok)
        ok = fn(db);
      delete db;
      return ok;
    };
    leveldb::WriteOptions ws;
    ws.sync = true;

    {
      build();
      bool edited = raw([&](leveldb::DB* db) { return db->Delete(ws, "H").ok(); });
      IncIndexedState q(DEPTH);
      q.open(cdir.string());
      bool reopened = q.reopen();
      Cons c = q.check_consistency();
      check(edited && !reopened && c == Cons::MissingHighWater,
            "store with meta but no 'H' key: reopen() false, check_consistency MissingHighWater");
    }
    {
      uint64_t h = build();
      bool edited = raw([&](leveldb::DB* db) { return db->Put(ws, IncIndexedState::freekey(h + 3), "1").ok(); });
      IncIndexedState q(DEPTH);
      q.open(cdir.string());
      bool reopened = q.reopen();
      Cons c = q.check_consistency();
      check(edited && !reopened && c == Cons::FreeIndexOutOfRange,
            "'F' entry at index >= H: reopen() false, check_consistency FreeIndexOutOfRange");
    }
    {
      build();
      bool edited = raw([&](leveldb::DB* db) {
        std::string best_key, best_val;
        int best_h = 1 << 30, max_h = -1;
        std::unique_ptr<leveldb::Iterator> it(db->NewIterator(leveldb::ReadOptions()));
        for (it->Seek("n"); it->Valid() && it->key().ToString()[0] == 'n'; it->Next()) {
          std::string v = it->value().ToString();
          NodeRec n = deserialize(std::vector<uint8_t>(v.begin(), v.end()));
          max_h = std::max(max_h, (int)n.height);
          if (!n.leaf && n.height < best_h) {
            best_h = n.height;
            best_key = it->key().ToString();
            best_val = v;
          }
        }
        it.reset();
        if (best_key.empty() || best_h >= max_h)
          return false;
        NodeRec n = deserialize(std::vector<uint8_t>(best_val.begin(), best_val.end()));
        n.hash[0] = (n.hash[0] + 1) % KB::P;
        std::vector<uint8_t> b = serialize(n);
        return db->Put(ws, best_key, std::string(b.begin(), b.end())).ok();
      });
      IncIndexedState q(DEPTH);
      q.open(cdir.string());
      bool reopened = q.reopen();
      Cons c = reopened ? q.check_consistency_full() : Cons::Ok;
      check(edited && reopened && c == Cons::BadNodeHash,
            "non-root internal node rewritten with a wrong hash: check_consistency_full BadNodeHash");
    }
    {
      build();
      bool removed = false;
      {
        IncIndexedState s(DEPTH);
        s.open(cdir.string());
        if (s.reopen()) {
          OpDelta d;
          s.tree.tree_remove(idx_w8(7), d);
          s.tree.commit();
          removed = true;
        }
      }
      IncIndexedState q(DEPTH);
      q.open(cdir.string());
      bool reopened = q.reopen();
      Cons c = reopened ? q.check_consistency_full() : Cons::Ok;
      check(removed && reopened && c == Cons::TreeLeafMismatch,
            "tree leaf removed with map and allocator unchanged: check_consistency_full TreeLeafMismatch");
    }
    fs::remove_all(cdir);
  }

  printf("==== ledger INCREMENTAL engine DISK+CRASH (keyed map/free in the node batch; differential / SIGKILL "
         "old-XOR-new / consistency teeth / journaling contract): %d ok, %d fail ====\n",
         g_pass,
         g_fail);
  return g_fail == 0 ? 0 : 1;
}
