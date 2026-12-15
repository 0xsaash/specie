// In-memory persistence test for the ledger engine (PersistIndexedState over MemBackend).
// One create/spend stream drives both the LedgerState oracle and the persistent engine, and root,
// allocator height H, free set and commitment-to-index map must match after every op.
// It also commits and reopens, checking the full state is recovered without an O(live) tree scan
// (backend reads far below the live count), and that an uncommitted tail is lost atomically.
// Standalone main(); the on-disk and crash variant is indexed_engine_ldb_test.cpp.
#include <csignal>
#include <cstdio>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>

#include "indexed_engine.hpp"
using namespace specie_core;

static const int DEPTH = 30;

static W12 cm(uint64_t seed) {
  W12 a;
  for (int i = 0; i < 12; i++)
    a[i] = (uint32_t)((seed * 2654435761u + i * 40503u) % KB::P);
  return h2(a, a);
}

static bool same(const LedgerState& o, PersistIndexedState<MemBackend>& p) {
  return o.root() == p.root() && o.alloc.h == p.alloc.h && o.alloc.effective_free() == p.alloc.effective_free() &&
         o.map == p.map;
}

int main() {
  setvbuf(stdout, nullptr, _IONBF, 0);
  LedgerState oracle(DEPTH);
  PersistIndexedState<MemBackend> sut(DEPTH);
  std::vector<W12> live;
  uint64_t seed = 0, s = 0x9E3779B97F4A7C15ull;
  auto rnd = [&]() {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s;
  };

  int ops = 0, commits = 0, reopens = 0, fail = 0;
  size_t max_reopen_reads = 0;
  for (int step = 0; step < 4000; step++) {
    bool ins = live.empty() || (rnd() % 4 != 0 && live.size() < 200);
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
    ops++;
    if (!same(oracle, sut)) {
      fail++;
      printf("  FAIL state mismatch @op %d\n", ops);
      break;
    }
    if (step % 250 == 249) {
      sut.commit();
      oracle.commit();
      commits++;
      size_t r0 = sut.tree.store.backend_reads;
      bool ok = sut.reopen();
      size_t reads = sut.tree.store.backend_reads - r0;
      max_reopen_reads = std::max(max_reopen_reads, reads);
      reopens++;
      if (!ok || !same(oracle, sut)) {
        fail++;
        printf("  FAIL reopen @op %d (ok=%d)\n", ops, ok);
        break;
      }
    }
  }

  sut.commit();
  oracle.commit();
  size_t r0 = sut.tree.store.backend_reads;
  bool ok = sut.reopen();
  size_t final_reads = sut.tree.store.backend_reads - r0;
  if (!ok || !same(oracle, sut)) {
    fail++;
    printf("  FAIL final reopen\n");
  }
  size_t live_n = live.size();
  if (max_reopen_reads >= live_n) {
    fail++;
    printf("  FAIL reopen read %zu nodes >= live %zu — that's an O(live) scan, not flat\n", max_reopen_reads, live_n);
  }

  W12 root_ckpt = sut.root();
  uint64_t h_ckpt = sut.alloc.h;
  sut.create(cm(7777777));
  bool changed = (sut.root() != root_ckpt);
  bool snap_ok = sut.reopen();
  bool restored = (sut.root() == root_ckpt && sut.alloc.h == h_ckpt);
  if (!(changed && restored && snap_ok && same(oracle, sut))) {
    fail++;
    printf("  FAIL uncommitted tail survived reopen (changed=%d restored=%d reopen=%d)\n", changed, restored, snap_ok);
  }

  {
    bool m2 = true;
    if (sut.deserialize_aux(std::vector<uint8_t>{1, 2, 3, 4}))
      m2 = false;
    std::vector<uint8_t> good = sut.serialize_aux();
    for (size_t n = 0; n < good.size(); n++)
      if (sut.deserialize_aux(std::vector<uint8_t>(good.begin(), good.begin() + n)))
        m2 = false;
    std::vector<uint8_t> overlong = good;
    overlong.push_back(0);
    if (sut.deserialize_aux(overlong))
      m2 = false;
    if (!sut.deserialize_aux(good))
      m2 = false;
    if (!m2) {
      fail++;
      printf("  FAIL: deserialize_aux accepted a truncated/overlong aux blob\n");
    }
  }

  {
    auto blob = [](uint64_t h, const std::vector<uint8_t>& bitmap, const std::vector<uint32_t>& idxs) {
      std::vector<uint8_t> o;
      auto put = [&](uint64_t x, int n) {
        for (int k = 0; k < n; k++)
          o.push_back((uint8_t)((x >> (8 * k)) & 0xff));
      };
      put(h, 8);
      put(bitmap.size(), 8);
      o.insert(o.end(), bitmap.begin(), bitmap.end());
      put(idxs.size(), 4);
      W12 c = cm(31337);
      for (uint32_t i : idxs) {
        for (size_t j = 0; j < W12_LIMBS; j++)
          put(c[j], 4);
        put(i, 4);
      }
      return o;
    };
    PersistIndexedState<MemBackend> s3(DEPTH);
    bool cap_ok = s3.deserialize_aux(blob(LEDGER_CAPACITY, {}, {}));
    bool cap_rej = !s3.deserialize_aux(blob(LEDGER_CAPACITY + 1, {}, {}));
    bool idx_ok = s3.deserialize_aux(blob(4, {0x01}, {3}));
    bool idx_rej = !s3.deserialize_aux(blob(4, {0x01}, {4}));
    if (!(cap_ok && cap_rej && idx_ok && idx_rej)) {
      fail++;
      printf("  FAIL deserialize_aux bounds (h<=cap %d, h>cap rejected %d, idx<h %d, idx>=h rejected %d)\n",
             cap_ok,
             cap_rej,
             idx_ok,
             idx_rej);
    } else
      printf("  OK   deserialize_aux rejects h > LEDGER_CAPACITY and a map index >= h\n");
  }

  {
    using Cons = PersistIndexedState<MemBackend>::Consistency;
    PersistIndexedState<MemBackend> s2(DEPTH);
    W12 A = cm(0xA11CE), B = cm(0xB0B0);
    s2.create(A);
    s2.create(B);
    s2.commit();
    bool healthy = (s2.check_consistency_full() == Cons::Ok);
    uint64_t ia = *s2.map[A].begin(), ib = *s2.map[B].begin();
    s2.map[A] = {ib};
    s2.map[B] = {ia};
    bool caught = (s2.check_consistency_full() == Cons::MapTreeMismatch);
    if (!(healthy && caught)) {
      fail++;
      printf("  FAIL count-preserving map<->tree swap not caught (healthy=%d caught=%d)\n", healthy, caught);
    }
  }

  {
    auto child_termsig = [](int depth, uint64_t idx) -> int {
      pid_t pid = fork();
      if (pid == 0) {
        signal(SIGABRT, SIG_DFL);
        IndexedTree t(depth);
        t.insert_at(idx, cm(1));
        _exit(0);
      }
      int st = 0;
      if (waitpid(pid, &st, 0) != pid)
        _exit(9);
      return WIFSIGNALED(st) ? WTERMSIG(st) : 0;
    };
    bool deep_ok = child_termsig(40, (uint64_t)1 << 31) == 0;
    bool shallow_rejected = child_termsig(1, 3) == SIGABRT;
    if (!(deep_ok && shallow_rejected)) {
      fail++;
      printf("  FAIL capacity: depth-aware bound (deep_ok=%d shallow_rejected=%d)\n", deep_ok, shallow_rejected);
    } else
      printf("  OK   capacity assert tracks instance depth (2^31@d40 accepted, 3@d1 rejected)\n");
  }

  {
    auto ctor_termsig = [](int depth) -> int {
      pid_t pid = fork();
      if (pid == 0) {
        signal(SIGABRT, SIG_DFL);
        PersistIndexedState<MemBackend> e(depth);
        (void)e;
        _exit(0);
      }
      int st = 0;
      if (waitpid(pid, &st, 0) != pid)
        _exit(9);
      return WIFSIGNALED(st) ? WTERMSIG(st) : 0;
    };
    bool d31_ok = ctor_termsig(31) == 0;
    bool d32_rejected = ctor_termsig(32) == SIGABRT;
    if (!(d31_ok && d32_rejected)) {
      fail++;
      printf("  FAIL idx_w8 depth bound (d31_ok=%d d32_rejected=%d)\n", d31_ok, d32_rejected);
    } else
      printf("  OK   engine ctor rejects depth > 31 (idx_w8 31-bit index; d31 ok, d32 rejected)\n");
  }

  printf("==== ledger persistence strategy-(b) (FLAT reopen of root+H+free+map): "
         "%d ops, %d commits, %d reopens, %zu live | reopen reads: max %zu / final %zu (vs live %zu) | "
         "uncommitted-tail snap-back: %s | %s ====\n",
         ops,
         commits,
         reopens,
         live_n,
         max_reopen_reads,
         final_reads,
         live_n,
         (changed && restored && snap_ok) ? "ok" : "BAD",
         fail == 0 ? "PASS" : "FAIL");
  return fail == 0 ? 0 : 1;
}
