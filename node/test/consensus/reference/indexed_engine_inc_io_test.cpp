// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// I/O and corruption fault-injection test for the incremental ledger engine's LevelDB layer.
// A fault-injecting environment fails or corrupts the k-th read (swept over every k) or a write.
// Checks: a read error poisons the engine and reopen() restores the pre-op checkpoint exactly;
// a failed commit write leaves a fresh handle on exactly one of old or new; reopen() throws
// rather than return a truncated free set; corrupt or misplaced records raise LdbCorruptError,
// never an out-of-bounds read; a failed open() leaves the object unusable until a good open();
// poison stays sticky across every entry point until reopen() succeeds.
#include "indexed_engine_inc.hpp"

#include <leveldb/env.h>

#include <sys/wait.h>
#include <unistd.h>

#include <csignal>

#include <atomic>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <functional>
#include <set>
#include <string>
#include <vector>

using namespace specie_core;
namespace fs = std::filesystem;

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

struct FaultEnv : leveldb::EnvWrapper {
  std::atomic<long> reads_left{-1};
  std::atomic<long> reads_total{0};
  bool corrupt_mode = false;
  bool fail_writes = false;
  bool fail_sync = false;
  FaultEnv() : leveldb::EnvWrapper(leveldb::Env::Default()) {}
  void arm_io(long k) {
    corrupt_mode = false;
    reads_left = k;
  }
  void arm_corrupt(long k) {
    corrupt_mode = true;
    reads_left = k;
  }
  void disarm() {
    reads_left = -1;
    corrupt_mode = false;
    fail_writes = false;
    fail_sync = false;
  }

  struct Raf : leveldb::RandomAccessFile {
    leveldb::RandomAccessFile* base;
    FaultEnv* env;
    Raf(leveldb::RandomAccessFile* b, FaultEnv* e) : base(b), env(e) {}
    ~Raf() override { delete base; }
    leveldb::Status Read(uint64_t off, size_t n, leveldb::Slice* result, char* scratch) const override {
      env->reads_total++;
      long left = env->reads_left.load();
      bool fire = false;
      if (left == 0) {
        fire = true;
        env->reads_left = -1;
      } else if (left > 0)
        env->reads_left--;
      if (fire && !env->corrupt_mode)
        return leveldb::Status::IOError("injected read fault");
      leveldb::Status s = base->Read(off, n, result, scratch);
      if (!s.ok() || !fire || result->size() == 0)
        return s;
      if (result->data() != scratch) {
        std::memcpy(scratch, result->data(), result->size());
        *result = leveldb::Slice(scratch, result->size());
      }
      scratch[0] ^= 0x5A;
      return s;
    }
  };
  struct Wf : leveldb::WritableFile {
    leveldb::WritableFile* base;
    FaultEnv* env;
    Wf(leveldb::WritableFile* b, FaultEnv* e) : base(b), env(e) {}
    ~Wf() override { delete base; }
    leveldb::Status Append(const leveldb::Slice& d) override {
      if (env->fail_writes)
        return leveldb::Status::IOError("injected write fault");
      return base->Append(d);
    }
    leveldb::Status Close() override { return base->Close(); }
    leveldb::Status Flush() override { return base->Flush(); }
    leveldb::Status Sync() override {
      if (env->fail_writes || env->fail_sync)
        return leveldb::Status::IOError("injected sync fault");
      return base->Sync();
    }
  };
  leveldb::Status NewRandomAccessFile(const std::string& f, leveldb::RandomAccessFile** r) override {
    leveldb::RandomAccessFile* b = nullptr;
    leveldb::Status s = target()->NewRandomAccessFile(f, &b);
    if (!s.ok())
      return s;
    *r = new Raf(b, this);
    return s;
  }
  leveldb::Status NewWritableFile(const std::string& f, leveldb::WritableFile** r) override {
    leveldb::WritableFile* b = nullptr;
    leveldb::Status s = target()->NewWritableFile(f, &b);
    if (!s.ok())
      return s;
    *r = new Wf(b, this);
    return s;
  }
  leveldb::Status NewAppendableFile(const std::string& f, leveldb::WritableFile** r) override {
    leveldb::WritableFile* b = nullptr;
    leveldb::Status s = target()->NewAppendableFile(f, &b);
    if (!s.ok())
      return s;
    *r = new Wf(b, this);
    return s;
  }
};
static FaultEnv g_env;

struct Expected {
  W12 root;
  uint64_t h;
  std::set<uint64_t> free;
  W12 live;
  W12 fresh;
  std::string root_key;
};
static const int DEPTH = 30;

static Expected build_fixture(const fs::path& dir) {
  Expected e;
  IncIndexedState p(DEPTH);
  p.open(dir.string(), &g_env);
  bool ok = true;
  for (uint64_t s = 1; s <= 1000; s++)
    ok &= p.create(cm(s)) == LedgerReject::Ok;
  check(ok, "fixture: 1000 creates");
  p.commit();
  ok = true;
  for (uint64_t s = 3; s <= 602; s++)
    ok &= p.spend(cm(s)) == LedgerReject::Ok;
  for (uint64_t s = 1001; s <= 1002; s++)
    ok &= p.create(cm(s)) == LedgerReject::Ok;
  check(ok, "fixture: 600 spends + 2 creates");
  p.commit();
  p.tree.store.backend.db->CompactRange(nullptr, nullptr);
  e.root = p.root();
  e.h = p.alloc.h;
  e.free = p.alloc.free;
  check(e.free.size() == 600, "fixture: 600 free slots");
  e.live = cm(700);
  e.fresh = cm(5000);
  e.root_key = LdbBackend::nkey(*p.tree.store.committed_root);
  return e;
}
static bool state_matches(IncIndexedState& p, const Expected& e) {
  return p.root() == e.root && p.alloc.h == e.h && p.alloc.free == e.free;
}
template <class F> static bool throws_io(F&& f) {
  try {
    f();
    return false;
  } catch (const LdbIoError&) {
    return true;
  }
}
template <class F> static bool throws_corrupt(F&& f) {
  try {
    f();
    return false;
  } catch (const LdbCorruptError&) {
    return true;
  }
}
template <class F> static bool throws_poisoned(F&& f, EnginePoisoned::Cause want) {
  try {
    f();
    return false;
  } catch (const EnginePoisoned& e) {
    return e.cause == want;
  }
}
static bool sticky_poison(IncIndexedState& p, EnginePoisoned::Cause c, const Expected& e) {
  return throws_poisoned([&] { (void)p.root(); }, c) && throws_poisoned([&] { (void)p.lookup(e.live); }, c) &&
         throws_poisoned([&] { (void)p.create(e.fresh); }, c) && throws_poisoned([&] { (void)p.spend(e.live); }, c) &&
         throws_poisoned([&] { p.commit(); }, c) && throws_poisoned([&] { (void)p.check_consistency(); }, c) &&
         throws_poisoned([&] { (void)p.tree.store.committed_keys(); }, c) &&
         throws_poisoned([&] { (void)p.tree.get_persisted_root(); }, c) &&
         throws_poisoned([&] { (void)p.tree.contains(e.live); }, c) &&
         throws_poisoned([&] { (void)p.tree.deep_audit(); }, c) &&
         throws_poisoned([&] { (void)p.tree.insert(e.fresh); }, c) &&
         throws_poisoned([&] { (void)p.tree.remove(e.live); }, c) &&
         throws_poisoned([&] { (void)p.check_consistency_full(); }, c);
}
static void raw_put(const fs::path& dir, const std::string& k, const std::string& v) {
  leveldb::DB* db = nullptr;
  leveldb::Options o;
  o.create_if_missing = false;
  leveldb::Status s = leveldb::DB::Open(o, dir.string(), &db);
  check(s.ok(), "raw open");
  if (!s.ok()) {
    printf("    raw open: %s\n", s.ToString().c_str());
    return;
  }
  leveldb::WriteOptions w;
  w.sync = true;
  check(db->Put(w, k, v).ok(), "raw put");
  delete db;
}
static void raw_del(const fs::path& dir, const std::string& k) {
  leveldb::DB* db = nullptr;
  leveldb::Options o;
  o.create_if_missing = false;
  leveldb::Status s = leveldb::DB::Open(o, dir.string(), &db);
  check(s.ok(), "raw open");
  if (!s.ok()) {
    printf("    raw open: %s\n", s.ToString().c_str());
    return;
  }
  leveldb::WriteOptions w;
  w.sync = true;
  check(db->Delete(w, k).ok(), "raw del");
  delete db;
}
static std::string raw_get(const fs::path& dir, const std::string& k) {
  leveldb::DB* db = nullptr;
  leveldb::Options o;
  o.create_if_missing = false;
  leveldb::Status s = leveldb::DB::Open(o, dir.string(), &db);
  check(s.ok(), "raw open");
  if (!s.ok()) {
    printf("    raw open: %s\n", s.ToString().c_str());
    return std::string();
  }
  std::string v;
  check(db->Get(leveldb::ReadOptions(), k, &v).ok(), "raw get");
  delete db;
  return v;
}
static std::string raw_some_node_key_other_than(const fs::path& dir, const std::string& not_this) {
  leveldb::DB* db = nullptr;
  leveldb::Options o;
  o.create_if_missing = false;
  leveldb::Status s = leveldb::DB::Open(o, dir.string(), &db);
  check(s.ok(), "raw open");
  if (!s.ok()) {
    printf("    raw open: %s\n", s.ToString().c_str());
    return std::string();
  }
  std::string found;
  std::unique_ptr<leveldb::Iterator> it(db->NewIterator(leveldb::ReadOptions()));
  for (it->Seek("n"); it->Valid(); it->Next()) {
    std::string k = it->key().ToString();
    if (k[0] != 'n')
      break;
    if (k != not_this) {
      found = k;
      break;
    }
  }
  it.reset();
  delete db;
  return found;
}

int main() {
  setvbuf(stdout, nullptr, _IONBF, 0);
  fs::path dir = fs::temp_directory_path() / ("specie_ledger_inc_io_test_" + std::to_string((unsigned)getpid()));
  fs::remove_all(dir);
  Expected e = build_fixture(dir);
  auto fresh = [&]() {
    auto p = std::make_unique<IncIndexedState>(DEPTH);
    p->open(dir.string(), &g_env);
    return p;
  };

  {
    auto p = fresh();
    check(p->reopen() && state_matches(*p, e) && p->check_consistency_full() == IncIndexedState::Consistency::Ok,
          "baseline: fresh handle reopens to the fixture");
  }

  {
    long R;
    {
      auto p = fresh();
      check(p->reopen(), "measure: reopen");
      g_env.reads_total = 0;
      check(p->spend(e.live) == LedgerReject::Ok && p->create(e.fresh) == LedgerReject::Ok,
            "measure: clean spend+create");
      R = g_env.reads_total.load();
    }
    check(R > 0, "the op reads the device (the fixture is on disk, not in a cache)");
    bool all_ok = true;
    int faulted = 0;
    for (long k = 0; k < R; k++) {
      auto p = fresh();
      if (!p->reopen()) {
        all_ok = false;
        break;
      }
      g_env.arm_io(k);
      bool caught = throws_io([&] {
        if (p->spend(e.live) == LedgerReject::Ok)
          (void)p->create(e.fresh);
      });
      if (caught) {
        faulted++;
        if (!sticky_poison(*p, EnginePoisoned::Cause::Io, e)) {
          all_ok = false;
          printf("    k=%ld: poison not sticky\n", k);
        }
        g_env.disarm();
        bool re = p->reopen();
        if (!(re && state_matches(*p, e) && p->check_consistency_full() == IncIndexedState::Consistency::Ok)) {
          all_ok = false;
          printf("    k=%ld: reopen did not restore the checkpoint\n", k);
        }
      } else {
        g_env.disarm();
        if (!(p->lookup(e.fresh).has_value() && !p->lookup(e.live).has_value())) {
          all_ok = false;
          printf("    k=%ld: no fault but the op did not apply\n", k);
        }
      }
    }
    g_env.disarm();
    check(
        all_ok,
        "a read fault at ANY point of spend+create poisons the engine (root/lookup/create/spend/commit/audit throw Io) and reopen() restores the checkpoint");
    printf("    faulted at %d of %ld read positions\n", faulted, R);
    check(faulted == R, "every read position faulted (deterministic read sequence; the injector fired at each k)");
  }

  {
    auto p = fresh();
    check(p->reopen(), "reopen");
    check(p->spend(e.live) == LedgerReject::Ok && p->create(e.fresh) == LedgerReject::Ok, "ops staged");
    g_env.fail_writes = true;
    check(throws_io([&] { p->commit(); }), "commit under a write fault throws LdbIoError");
    g_env.disarm();
    check(sticky_poison(*p, EnginePoisoned::Cause::Io, e), "poisoned after the failed commit");
    check(throws_poisoned([&] { p->open(dir.string(), &g_env); }, EnginePoisoned::Cause::Io),
          "open() on a poisoned engine that holds a database refuses (EnginePoisoned, original class kept)");
    check(throws_poisoned([&] { (void)p->reopen(); }, EnginePoisoned::Cause::Io),
          "reopen() after a write fault refuses — this handle cannot recover");
    check(sticky_poison(*p, EnginePoisoned::Cause::Io, e), "still poisoned after the refused reopen()");
    p.reset();
    auto q = fresh();
    check(q->reopen() && state_matches(*q, e),
          "Append failed before anything reached the log: a fresh handle recovers the previous checkpoint");
  }

  {
    auto p = fresh();
    check(p->reopen(), "reopen");
    check(p->spend(e.live) == LedgerReject::Ok && p->create(e.fresh) == LedgerReject::Ok, "ops staged");
    W12 new_root = p->root();
    g_env.fail_sync = true;
    check(throws_io([&] { p->commit(); }), "commit under a sync fault throws LdbIoError");
    g_env.disarm();
    check(sticky_poison(*p, EnginePoisoned::Cause::Io, e), "poisoned");
    check(throws_poisoned([&] { (void)p->reopen(); }, EnginePoisoned::Cause::Io),
          "reopen() refuses: this handle's view (memtable never took the batch) and a restart (log replay) can differ");
    p.reset();
    auto q = fresh();
    check(q->reopen(), "a fresh handle reopens");
    bool is_old = state_matches(*q, e);
    bool is_new = q->root() == new_root;
    printf("    restart recovered the %s checkpoint\n", is_old ? "OLD" : is_new ? "NEW" : "?? NEITHER");
    check(is_old || is_new,
          "the recovered checkpoint is exactly one of {old, new} (atomic either way; the node reconciles which)");
    check(q->check_consistency_full() == IncIndexedState::Consistency::Ok,
          "and it is internally consistent (full fsck)");
    if (is_new) {
      e.root = q->root();
      e.h = q->alloc.h;
      e.free = q->alloc.free;
      e.live = cm(701);
      e.fresh = cm(5001);
      e.root_key = LdbBackend::nkey(*q->tree.store.committed_root);
      check(q->lookup(e.live).has_value() && !q->lookup(e.fresh).has_value(),
            "re-pointed fixture: live/fresh commitments");
    }
  }

  {
    long R;
    {
      auto p = fresh();
      g_env.reads_total = 0;
      check(p->reopen(), "measure: clean reopen");
      R = g_env.reads_total.load();
    }
    check(R > 0, "reopen reads the device");
    bool all_ok = true;
    int faulted = 0;
    for (long k = 0; k < R; k++) {
      auto p = fresh();
      g_env.arm_io(k);
      bool threw = false, ok = false, wrong_class = false;
      try {
        ok = p->reopen();
      } catch (const LdbIoError&) {
        threw = true;
      } catch (const StorageError&) {
        wrong_class = true;
      }
      if (wrong_class) {
        all_ok = false;
        printf("    k=%ld: a first-fault reopen() threw a non-Io class\n", k);
      }
      g_env.disarm();
      if (getenv("IO_DEBUG"))
        printf("    [k=%ld] threw=%d ok=%d free=%zu/%zu reads_total=%ld\n",
               k,
               (int)threw,
               (int)ok,
               p->alloc.free.size(),
               e.free.size(),
               g_env.reads_total.load());
      if (threw) {
        faulted++;
        if (!(throws_poisoned([&] { (void)p->root(); }, EnginePoisoned::Cause::Io))) {
          all_ok = false;
          printf("    k=%ld: not poisoned after a reopen fault\n", k);
        }
        if (!(p->reopen() && state_matches(*p, e))) {
          all_ok = false;
          printf("    k=%ld: healed reopen did not recover the full state\n", k);
        }
      } else if (!(ok && p->alloc.free == e.free && p->alloc.h == e.h)) {
        all_ok = false;
        printf("    k=%ld: reopen returned %d with a WRONG free set (truncated?)\n", k, (int)ok);
      }
    }
    check(
        all_ok,
        "a read fault at ANY point of reopen() throws or recovers the FULL free set — never `true` with a truncated one");
    printf("    faulted at %d of %ld read positions\n", faulted, R);
    check(faulted == R, "every read position faulted");
  }

  {
    raw_put(dir, std::string("F") + std::string(7, '\x01'), "1");
    auto p = fresh();
    check(throws_corrupt([&] { (void)p->reopen(); }),
          "malformed 'F' key: reopen() throws LdbCorruptError (not a truncated free set)");
    check(throws_poisoned([&] { (void)p->root(); }, EnginePoisoned::Cause::Corrupt), "poisoned {Corrupt}");
    p.reset();
    raw_del(dir, std::string("F") + std::string(7, '\x01'));
    auto q = fresh();
    check(q->reopen() && state_matches(*q, e), "repaired store reopens to the fixture");
  }

  {
    long R;
    {
      auto p = fresh();
      check(p->reopen(), "measure");
      g_env.reads_total = 0;
      check(p->spend(e.live) == LedgerReject::Ok && p->create(e.fresh) == LedgerReject::Ok, "clean");
      R = g_env.reads_total.load();
    }
    bool all_ok = true;
    int faulted = 0;
    for (long k = 0; k < R; k++) {
      auto p = fresh();
      if (!p->reopen()) {
        all_ok = false;
        break;
      }
      g_env.arm_corrupt(k);
      bool corrupt = false, io = false;
      try {
        if (p->spend(e.live) == LedgerReject::Ok)
          (void)p->create(e.fresh);
      } catch (const LdbCorruptError&) {
        corrupt = true;
      } catch (const LdbIoError&) {
        io = true;
      }
      if (io) {
        all_ok = false;
        printf("    k=%ld: a flipped byte classified as Io\n", k);
      }
      if (corrupt) {
        faulted++;
        if (!sticky_poison(*p, EnginePoisoned::Cause::Corrupt, e)) {
          all_ok = false;
          printf("    k=%ld: poison not sticky/Corrupt\n", k);
        }
        g_env.arm_corrupt(0);
        if (!throws_corrupt([&] { (void)p->reopen(); })) {
          all_ok = false;
          printf("    k=%ld: reopen on a still-corrupt store did not throw\n", k);
        }
      }
      g_env.disarm();
    }
    g_env.disarm();
    check(
        all_ok,
        "a flipped byte at ANY read is LdbCorruptError (never Io), poisons {Corrupt}, and reopen() on the still-corrupt store throws again");
    printf(
        "    corrupted at %d of %ld read positions (a flipped byte on a non-table read can be a no-op; not every k)\n",
        faulted,
        R);
    check(faulted >= 1, "at least one k corrupted");
  }

  {
    std::string other = raw_some_node_key_other_than(dir, e.root_key);
    check(!other.empty(), "a second node key exists");
    std::string other_bytes = raw_get(dir, other);
    std::string root_bytes = raw_get(dir, e.root_key);
    raw_put(dir, e.root_key, other_bytes);
    auto p = fresh();
    check(throws_corrupt([&] { (void)p->reopen(); }),
          "valid-CRC record under the wrong key: LdbCorruptError from the self-id check");
    check(throws_poisoned([&] { (void)p->root(); }, EnginePoisoned::Cause::Corrupt), "poisoned {Corrupt}");
    p.reset();
    raw_put(dir, e.root_key, root_bytes);
    auto q = fresh();
    check(q->reopen() && state_matches(*q, e), "repaired store reopens to the fixture");
  }

  {
    std::string h_bytes = raw_get(dir, "H");
    raw_put(dir, "H", "\x01\x02\x03");
    {
      auto p = fresh();
      check(throws_corrupt([&] { (void)p->reopen(); }), "malformed 'H': reopen() throws LdbCorruptError (was `false`)");
    }
    raw_put(dir, "H", h_bytes);
    std::string meta = raw_get(dir, "m/meta");
    raw_put(dir, "m/meta", meta.substr(0, meta.size() - 1));
    {
      auto p = fresh();
      check(throws_corrupt([&] { (void)p->reopen(); }), "malformed m/meta: reopen() throws LdbCorruptError");
    }
    raw_put(dir, "m/meta", meta);
    std::string kkey = IncIndexedState::mapkey(e.live);
    std::string kval = raw_get(dir, kkey);
    raw_put(dir, kkey, kval + "\x07");
    {
      auto p = fresh();
      check(p->reopen(), "reopen does not touch the K blob");
      check(throws_corrupt([&] { (void)p->lookup(e.live); }), "malformed 'K' blob: lookup() throws LdbCorruptError");
      check(throws_poisoned([&] { (void)p->root(); }, EnginePoisoned::Cause::Corrupt), "poisoned {Corrupt}");
    }
    raw_put(dir, kkey, kval);
    {
      auto p = fresh();
      check(p->reopen() && state_matches(*p, e) && p->lookup(e.live).has_value(),
            "repaired store reopens to the fixture");
    }
    std::string root_bytes = raw_get(dir, e.root_key);
    std::string bad = root_bytes;
    bad[1] = (char)0xFF;
    bad[2] = (char)0xFF;
    raw_put(dir, e.root_key, bad);
    {
      auto p = fresh();
      check(throws_corrupt([&] { (void)p->reopen(); }),
            "height 65535 in a right-sized record: LdbCorruptError, no out-of-bounds read");
    }
    bad = root_bytes;
    bad[1] = (char)0x00;
    bad[2] = (char)0x00;
    raw_put(dir, e.root_key, bad);
    {
      auto p = fresh();
      check(throws_corrupt([&] { (void)p->reopen(); }), "internal record at height 0: LdbCorruptError");
    }
    bad = root_bytes;
    bad[1] = (char)(DEPTH + 1);
    bad[2] = 0;
    raw_put(dir, e.root_key, bad);
    {
      auto p = fresh();
      check(throws_corrupt([&] { (void)p->reopen(); }),
            "height above the tree depth (within MAX_DEPTH): LdbCorruptError");
    }
    raw_put(dir, e.root_key, root_bytes);
    {
      auto p = fresh();
      check(p->reopen() && state_matches(*p, e), "repaired store reopens to the fixture");
    }
  }

  {
    fs::path blocker = dir.parent_path() / ("specie_ledger_inc_io_blocker_" + std::to_string((unsigned)getpid()));
    {
      std::ofstream f(blocker);
      f << "not a directory";
    }
    IncIndexedState q(DEPTH);
    check(throws_poisoned([&] { (void)q.root(); }, EnginePoisoned::Cause::NotOpened),
          "never opened: root() throws NotOpened (no null deref)");
    check(throws_io([&] { q.open((blocker / "db").string(), &g_env); }), "open() on a bad path throws LdbIoError");
    check(q.tree.store.backend.db == nullptr, "db == nullptr after the failed open");
    check(throws_poisoned([&] { (void)q.root(); }, EnginePoisoned::Cause::NotOpened), "root() throws NotOpened");
    check(throws_poisoned([&] { (void)q.create(e.fresh); }, EnginePoisoned::Cause::NotOpened),
          "create() throws NotOpened");
    check(throws_poisoned([&] { (void)q.reopen(); }, EnginePoisoned::Cause::NotOpened),
          "reopen() throws NotOpened without touching leveldb");
    check(throws_poisoned([&] { (void)q.root(); }, EnginePoisoned::Cause::NotOpened),
          "still NotOpened after the failed reopen (poison not cleared)");
    q.open(dir.string(), &g_env);
    check(q.reopen() && state_matches(q, e), "a later good open() clears NotOpened; reopen() recovers the fixture");
    {
      pid_t pid = fork();
      if (pid == 0) {
        std::signal(SIGABRT, SIG_DFL);
        q.open(dir.string(), &g_env);
        _exit(0);
      }
      int st = 0;
      waitpid(pid, &st, 0);
      check(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT,
            "a second open() on a HEALTHY opened engine aborts (API misuse, not a storage fault)");
    }
    check(q.reopen() && state_matches(q, e), "and the parent's opened engine is intact");
    fs::remove(blocker);
  }

  {
    uint64_t live_slot = 0, out_slot = 0;
    {
      auto p = fresh();
      check(p->reopen(), "TP  fixture: reopen for coordinates");
      auto v = p->set_load(e.live);
      check(v.size() == 1, "TP  fixture: the chosen live commitment sits at exactly one slot");
      live_slot = v.empty() ? 0 : v.front();
      out_slot = p->alloc.h + 4000;
    }
    auto mk_block = [&]() {
      PlacedLedgerBlock b;
      PlacedLedgerBlock::Tx tx;
      tx.inputs.push_back({e.live, live_slot});
      tx.outputs.push_back({e.fresh, out_slot});
      b.txs.push_back(tx);
      return b;
    };

    long apply_reads = 0;
    bool baseline = false;
    {
      auto p = fresh();
      bool ro = p->reopen();
      g_env.reads_total = 0;
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      baseline = ro && (p->apply_block_placed(mk_block(), j, aj) == LedgerReject::Ok);
      apply_reads = g_env.reads_total.load();
    }
    check(baseline && apply_reads > 0,
          "TP  baseline: the placed block is VALID and apply_block_placed ITSELF reads the device");

    int faulted = 0, unaffected = 0, wrong_class = 0, became_verdict = 0, not_poisoned = 0, not_healed = 0;
    for (long k = 0; k < apply_reads; k++) {
      auto p = fresh();
      if (!p->reopen()) {
        not_healed++;
        continue;
      }
      g_env.arm_io(k);
      LedgerReject verdict = LedgerReject::Ok;
      bool threw_io = false;
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      try {
        verdict = p->apply_block_placed(mk_block(), j, aj);
      } catch (const LdbIoError&) {
        threw_io = true;
      } catch (const StorageError&) {
        wrong_class++;
      }
      g_env.disarm();
      if (threw_io) {
        faulted++;
        if (!throws_poisoned([&] { (void)p->root(); }, EnginePoisoned::Cause::Io))
          not_poisoned++;
        if (!(p->reopen() && state_matches(*p, e)))
          not_healed++;
      } else if (verdict != LedgerReject::Ok) {
        became_verdict++;
        printf("    TP k=%ld: a storage fault produced LedgerReject %d — a disk fault became a peer verdict\n",
               k,
               (int)verdict);
      } else {
        unaffected++;
      }
    }
    check(faulted == apply_reads && unaffected == 0 && became_verdict == 0 && wrong_class == 0 && not_poisoned == 0 &&
              not_healed == 0,
          "TP  EVERY apply-internal read fault throws Io, poisons, and heals — none becomes a LedgerReject");
    printf("    TP %ld apply-internal reads: %d fired, %d unaffected, %d verdicts, %d wrong-class, "
           "%d not-poisoned, %d not-healed\n",
           apply_reads,
           faulted,
           unaffected,
           became_verdict,
           wrong_class,
           not_poisoned,
           not_healed);
  }

  {
    uint64_t live_slot = 0, out_slot = 0;
    {
      auto p = fresh();
      check(p->reopen(), "TPR fixture: reopen");
      auto v = p->set_load(e.live);
      live_slot = v.empty() ? 0 : v.front();
      out_slot = p->alloc.h + 9000;
    }
    auto mk_reject = [&]() {
      PlacedLedgerBlock b;
      PlacedLedgerBlock::Tx tx;
      tx.inputs.push_back({e.live, live_slot});
      tx.outputs.push_back({e.fresh, out_slot});
      tx.outputs.push_back({cm(424242), out_slot});
      b.txs.push_back(tx);
      return b;
    };
    long reads = 0;
    bool base_rejects = false;
    {
      auto p = fresh();
      bool ro = p->reopen();
      p->tree.set_cache_cap(1);
      g_env.reads_total = 0;
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      base_rejects = ro && (p->apply_block_placed(mk_reject(), j, aj) == LedgerReject::OutputSlotOccupied);
      reads = g_env.reads_total.load();
      base_rejects = base_rejects && (p->root() == e.root) && (p->alloc.h == e.h) && (p->alloc.free == e.free);
    }
    check(base_rejects && reads > 0,
          "TPR baseline: the block REJECTS OutputSlotOccupied, rolls back exactly, and reads the device");
    {
      auto p = fresh();
      bool ro = p->reopen();
      p->tree.set_cache_cap(1);
      g_env.reads_total = 0;
      PlacedLedgerBlock vb;
      PlacedLedgerBlock::Tx vt;
      vt.inputs.push_back({e.live, live_slot});
      vt.outputs.push_back({e.fresh, out_slot});
      vb.txs.push_back(vt);
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      bool vok = ro && (p->apply_block_placed(vb, j, aj) == LedgerReject::Ok);
      long reads_valid = g_env.reads_total.load();
      printf("    TPR device reads: reject block %ld, valid block %ld\n", reads, reads_valid);
      check(vok && reads > reads_valid,
            "TPR the reject check and rollback read the device beyond the valid block's reads");
    }

    int fired = 0, verdicts = 0, unaffected = 0, wrong_class = 0, not_poisoned = 0, not_healed = 0;
    for (long k = 0; k < reads; k++) {
      auto p = fresh();
      if (!p->reopen()) {
        not_healed++;
        continue;
      }
      p->tree.set_cache_cap(1);
      g_env.arm_io(k);
      LedgerReject v = LedgerReject::Ok;
      bool threw = false;
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      try {
        v = p->apply_block_placed(mk_reject(), j, aj);
      } catch (const LdbIoError&) {
        threw = true;
      } catch (const StorageError&) {
        wrong_class++;
      }
      g_env.disarm();
      if (threw) {
        fired++;
        if (!throws_poisoned([&] { (void)p->root(); }, EnginePoisoned::Cause::Io))
          not_poisoned++;
        if (!(p->reopen() && state_matches(*p, e)))
          not_healed++;
      } else if (v != LedgerReject::Ok) {
        verdicts++;
        printf("    TPR k=%ld: a fault in the reject/rollback window still returned LedgerReject %d\n", k, (int)v);
      } else {
        unaffected++;
      }
    }
    check(fired == reads && verdicts == 0 && unaffected == 0 && wrong_class == 0 && not_poisoned == 0 &&
              not_healed == 0,
          "TPR every read fault in the reject block, including the rollback, throws Io, poisons and heals; no verdict");
    printf("    TPR %ld reads in the reject block: %d fired, %d verdicts, %d unaffected\n",
           reads,
           fired,
           verdicts,
           unaffected);
  }

  {
    uint64_t live_slot = 0, out_slot = 0;
    {
      auto p = fresh();
      check(p->reopen(), "TPR2 fixture: reopen");
      auto v = p->set_load(e.live);
      live_slot = v.empty() ? 0 : v.front();
      out_slot = p->alloc.h + 13000;
    }
    auto mk = [&]() {
      PlacedLedgerBlock b;
      PlacedLedgerBlock::Tx tx;
      tx.inputs.push_back({e.live, live_slot});
      tx.outputs.push_back({e.fresh, out_slot});
      b.txs.push_back(tx);
      return b;
    };
    long undo_reads = 0;
    bool base_ok = false;
    {
      auto p = fresh();
      bool ro = p->reopen();
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      bool applied = ro && p->apply_block_placed(mk(), j, aj) == LedgerReject::Ok;
      p->tree.set_cache_cap(1);
      g_env.reads_total = 0;
      p->revert_placed(j, aj);
      undo_reads = g_env.reads_total.load();
      base_ok = applied && p->root() == e.root && p->alloc.h == e.h && p->alloc.free == e.free;
    }
    check(base_ok && undo_reads > 0,
          "TPR2 baseline: the undo restores the checkpoint exactly AND reads the device (cold cache)");
    printf("    TPR2 revert_placed performs %ld device reads with a 1-entry cache\n", undo_reads);

    int fired = 0, not_fired = 0, no_throw = 0, not_poisoned = 0, not_recovered = 0, wrong_class = 0;
    for (long k = 0; k < undo_reads; k++) {
      auto p = fresh();
      if (!p->reopen()) {
        not_recovered++;
        continue;
      }
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      if (p->apply_block_placed(mk(), j, aj) != LedgerReject::Ok) {
        not_recovered++;
        continue;
      }
      p->tree.set_cache_cap(1);
      g_env.arm_io(k);
      bool threw = false;
      try {
        p->revert_placed(j, aj);
      } catch (const LdbIoError&) {
        threw = true;
      } catch (const StorageError&) {
        wrong_class++;
      }
      const bool did_fire = (g_env.reads_left.load() == -1);
      g_env.disarm();
      if (!did_fire) {
        not_fired++;
        p.reset();
        continue;
      }
      if (!threw) {
        no_throw++;
        printf("    TPR2 k=%ld: the fault FIRED inside the undo and nothing was raised\n", k);
      } else {
        fired++;
        if (!throws_poisoned([&] { (void)p->root(); }, EnginePoisoned::Cause::Io))
          not_poisoned++;
        p.reset();
        auto q = fresh();
        if (!(q->reopen() && state_matches(*q, e) && q->check_consistency_full() == IncIndexedState::Consistency::Ok))
          not_recovered++;
      }
    }
    check(no_throw == 0 && wrong_class == 0 && not_poisoned == 0 && not_recovered == 0 && fired > 0,
          "TPR2 EVERY fault that fires inside revert_placed raises a storage error, poisons, and recovers");
    printf("    TPR2 %ld undo reads swept: %d fired+threw, %d never fired, %d fired-without-raising\n",
           undo_reads,
           fired,
           not_fired,
           no_throw);
  }

  {
    uint64_t live_slot = 0, out_slot = 0;
    {
      auto p = fresh();
      check(p->reopen(), "TPC fixture: reopen");
      auto v = p->set_load(e.live);
      live_slot = v.empty() ? 0 : v.front();
      out_slot = p->alloc.h + 11000;
    }
    PlacedLedgerBlock b;
    PlacedLedgerBlock::Tx tx;
    tx.inputs.push_back({e.live, live_slot});
    tx.outputs.push_back({e.fresh, out_slot});
    b.txs.push_back(tx);

    auto p = fresh();
    check(p->reopen(), "TPC reopen");
    std::vector<PlacedJournal> j;
    AllocJournal aj;
    check(p->apply_block_placed(b, j, aj) == LedgerReject::Ok, "TPC the placed block applies");
    g_env.fail_writes = true;
    check(throws_io([&] { p->commit(); }), "TPC commit of a placed block under a write fault throws LdbIoError");
    g_env.disarm();
    check(sticky_poison(*p, EnginePoisoned::Cause::Io, e), "TPC poisoned after the failed placed commit");
    check(throws_poisoned([&] { (void)p->reopen(); }, EnginePoisoned::Cause::Io),
          "TPC reopen() after a write fault refuses — this handle cannot recover (contract 4.5)");
    p.reset();
    auto q = fresh();
    check(q->reopen() && state_matches(*q, e),
          "TPC a FRESH handle recovers the previous checkpoint — the placed block was not half-flushed");
    check(q->alloc.holes.empty(), "TPC the failed placed commit left no phantom hole on disk");
    check(q->check_consistency_full() == IncIndexedState::Consistency::Ok, "TPC deep audit Ok after recovery");
  }

  {
    fs::path d2 = dir.string() + "_sparse";
    auto mk2 = [&]() {
      auto p = std::make_unique<IncIndexedState>(DEPTH);
      p->open(d2.string(), &g_env);
      return p;
    };
    using Cons = IncIndexedState::Consistency;
    struct S {
      W12 root;
      uint64_t h;
      std::set<uint64_t> free;
      std::map<uint64_t, uint64_t> holes;
    };
    auto grab = [](IncIndexedState& p) { return S{p.root(), p.alloc.h, p.alloc.free, p.alloc.holes}; };
    auto eq = [](const S& a, const S& b) {
      return a.root == b.root && a.h == b.h && a.free == b.free && a.holes == b.holes;
    };

    S ck{};
    {
      fs::remove_all(d2);
      auto p = mk2();
      PlacedLedgerBlock b;
      b.coinbase_matured = {{cm(60001), 40}};
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      check(p->apply_block_placed(b, j, aj) == LedgerReject::Ok, "TPC2 sparse checkpoint applies");
      p->commit();
      ck = grab(*p);
      check(ck.holes == std::map<uint64_t, uint64_t>{{0, 40}}, "TPC2 the checkpoint really holds a hole");
    }
    S nxt{};
    {
      fs::path d3 = dir.string() + "_sparse_ref";
      fs::remove_all(d3);
      {
        auto p = std::make_unique<IncIndexedState>(DEPTH);
        p->open(d3.string(), &g_env);
        PlacedLedgerBlock b0;
        b0.coinbase_matured = {{cm(60001), 40}};
        std::vector<PlacedJournal> j0;
        AllocJournal a0;
        p->apply_block_placed(b0, j0, a0);
        p->commit();
        PlacedLedgerBlock b;
        PlacedLedgerBlock::Tx tx;
        tx.outputs.push_back({cm(60002), 17});
        b.txs.push_back(tx);
        std::vector<PlacedJournal> j;
        AllocJournal aj;
        check(p->apply_block_placed(b, j, aj) == LedgerReject::Ok, "TPC2 the hole-splitting block is valid");
        p->commit();
        nxt = grab(*p);
        check(nxt.holes == (std::map<uint64_t, uint64_t>{{0, 17}, {18, 40}}), "TPC2 it really splits the hole");
      }
      fs::remove_all(d3);
    }

    auto stage_hole_change = [&](IncIndexedState& p) {
      PlacedLedgerBlock b;
      PlacedLedgerBlock::Tx tx;
      tx.outputs.push_back({cm(60002), 17});
      b.txs.push_back(tx);
      std::vector<PlacedJournal> j;
      AllocJournal aj;
      return p.apply_block_placed(b, j, aj);
    };

    {
      auto p = mk2();
      check(p->reopen() && eq(grab(*p), ck), "TPC2 reopen to the sparse checkpoint");
      check(stage_hole_change(*p) == LedgerReject::Ok, "TPC2 the hole change stages");
      g_env.fail_writes = true;
      check(throws_io([&] { p->commit(); }), "TPC2 checkpoint under a WRITE fault throws LdbIoError");
      g_env.disarm();
      check(throws_poisoned([&] { (void)p->root(); }, EnginePoisoned::Cause::Io),
            "TPC2 poisoned after the failed checkpoint");
      p.reset();
      auto q = mk2();
      bool ok = q->reopen();
      check(ok && eq(grab(*q), ck), "TPC2 WRITE fault: recovers the COMPLETE old checkpoint (root,H,free,HOLES)");
      check(q->tree.store.backend.kv_count('O') == ck.holes.size(),
            "TPC2 WRITE fault: on-disk 'O' entries match the checkpoint");
      check(q->check_consistency_full() == Cons::Ok, "TPC2 WRITE fault: deep audit Ok");
    }

    {
      fs::remove_all(d2);
      auto p = mk2();
      {
        PlacedLedgerBlock b;
        b.coinbase_matured = {{cm(60001), 40}};
        std::vector<PlacedJournal> j;
        AllocJournal aj;
        p->apply_block_placed(b, j, aj);
        p->commit();
      }
      check(eq(grab(*p), ck), "TPC2 sync case: rebuilt the same sparse checkpoint");
      check(stage_hole_change(*p) == LedgerReject::Ok, "TPC2 sync case: the hole change stages");
      g_env.fail_sync = true;
      bool threw = throws_io([&] { p->commit(); });
      g_env.disarm();
      check(threw, "TPC2 checkpoint under a SYNC fault throws LdbIoError");
      p.reset();
      auto q = mk2();
      bool ok = q->reopen();
      S got = grab(*q);
      bool old_or_new = ok && (eq(got, ck) || eq(got, nxt));
      check(old_or_new, "TPC2 SYNC fault: recovers OLD-XOR-NEW, never a torn allocator");
      check(q->tree.store.backend.kv_count('O') == (eq(got, nxt) ? nxt.holes.size() : ck.holes.size()),
            "TPC2 SYNC fault: the 'O' entries match whichever checkpoint was recovered");
      check(q->alloc.holes_canonical(), "TPC2 SYNC fault: the recovered hole set is canonical");
      check(q->check_consistency_full() == Cons::Ok, "TPC2 SYNC fault: deep audit Ok");
      printf("    TPC2 sync fault recovered the %s checkpoint\n", eq(got, nxt) ? "NEW" : "OLD");
    }
    fs::remove_all(d2);
  }

  printf(
      "==== ledger INCREMENTAL engine STORAGE-FAULT CONTRACT (Env fault injection: IOError / flipped-byte sweeps, raw "
      "valid-CRC corruptions, failed open; poison-until-reopen): %d ok, %d fail ====\n",
      g_pass,
      g_fail);
  fs::remove_all(dir);
  return g_fail ? 1 : 0;
}
