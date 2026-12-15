// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// SIGKILL-injection tests for the durable leveldb coin state.
// The process is killed around the single atomic commit, and recovery must yield the OLD or the NEW
// checkpoint, never a torn mix:
//   - engine_commit_pre (before the leveldb write): recovery returns the old checkpoint root.
//   - engine_commit_post (after the write returned): recovery returns the new checkpoint root.
// A kill during the write is also old-or-new, because leveldb batches are all-or-nothing.
// Cases cover one-coin, three-coin and empty-tree baselines, and a crashed block that also spends. After every kill the recovered store must
// hold exactly one side's root, coin set and allocator (high-water, free, holes, pending), pass the deep
// consistency check, and accept a new durable checkpoint. Built with -DSPECIE_CRASH_INJECT so the kill
// hooks are live.
// leveldb allows one opener per directory; the lock dies with the process, so the parent can reopen
// after a kill. Within one process never hold two opens on one directory; use Reopen() instead.

#include <ledger/coin_state.hpp>

#include "../util/placed_record.hpp"

#include <algorithm>
#include <array>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <functional>
#include <span>
#include <vector>

#include <csignal>
#include <sys/wait.h>
#include <unistd.h>

#include <leveldb/db.h>
#include <leveldb/write_batch.h>

namespace stdfs = std::filesystem;
using specie::ledger::CoinState;
using specie::ledger::CoinStateStatus;
using Consistency = specie::ledger::ICoinState::Consistency;
using Word = specie::ledger::Word;

namespace {
int g_fail = 0;
void Out(const char* fmt, ...) {
  char buf[512];
  va_list ap;
  va_start(ap, fmt);
  int n = std::vsnprintf(buf, sizeof buf, fmt, ap);
  va_end(ap);
  if (n > 0) {
    ssize_t w = ::write(STDOUT_FILENO, buf, (size_t)(n < (int)sizeof buf ? n : (int)sizeof buf - 1));
    (void)w;
  }
}
void Check(bool c, const char* w) {
  Out("    [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

std::array<uint8_t, 48> Key(uint32_t salt) {
  std::array<uint8_t, 48> key{};
  for (int i = 0; i < 4; ++i)
    key[i] = (uint8_t)((salt >> (8 * i)) & 0xff);
  return key;
}

std::vector<uint8_t> Fx(uint32_t salt) {
  std::vector<uint8_t> b{1, 0, 0, 0, 0x00};
  const auto key = Key(salt);
  b.insert(b.end(), key.begin(), key.end());
  return b;
}

constexpr uint32_t kNoSpend = 0;

// Creates the coin for salt and, unless spend is kNoSpend, spends the coin for spend.
std::vector<uint8_t> FxBlock(uint32_t salt, uint32_t spend) {
  if (spend == kNoSpend)
    return Fx(salt);
  std::vector<uint8_t> b{2, 0, 0, 0, 0x01};
  const auto sk = Key(spend);
  b.insert(b.end(), sk.begin(), sk.end());
  b.push_back(0x00);
  const auto key = Key(salt);
  b.insert(b.end(), key.begin(), key.end());
  return b;
}

CoinStateStatus ApplySeed(CoinState& cs, std::span<const uint8_t> eff, Word& r) {
  std::vector<uint8_t> rec;
  return specie::testutil::ApplyEffectsAsPlaced(cs, eff, r, rec) ? CoinStateStatus::OK : CoinStateStatus::REJECTED;
}

int RunChild(const std::function<int()>& fn) {
  pid_t pid = fork();
  if (pid == 0) {
    int rc = fn();
    _exit(rc & 0xff);
  }
  int status = 0;
  waitpid(pid, &status, 0);
  return status;
}
bool DiedBySigkill(int s) {
  return WIFSIGNALED(s) && WTERMSIG(s) == SIGKILL;
}
int ExitCode(int s) {
  return WIFEXITED(s) ? WEXITSTATUS(s) : -1;
}

bool IsPost(const char* point) {
  return std::strcmp(point, "engine_commit_post") == 0;
}

struct Scenario {
  const char* name;
  std::vector<uint32_t> base;
  uint32_t crash;
  uint32_t spend = kNoSpend;  // a base coin the crashed block also spends
};

// Expected roots from a separate durable reference store driven through the same blocks.
bool ExpectedRoots(const Scenario& s, Word& old_root, Word& new_root) {
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-se-c2-ref-") + s.name);
  stdfs::remove_all(dir);
  bool ok = true;
  {
    CoinState e(dir);
    Word r{};
    for (const uint32_t salt : s.base)
      ok = ok && ApplySeed(e, Fx(salt), r) == CoinStateStatus::OK;
    old_root = e.Root();
    ok = ok && ApplySeed(e, FxBlock(s.crash, s.spend), r) == CoinStateStatus::OK && r == e.Root();
    new_root = e.Root();
  }
  stdfs::remove_all(dir);
  return ok;
}

int Baseline(const stdfs::path& dir, const Scenario& s) {
  CoinState eng(dir);
  Word r{};
  for (const uint32_t salt : s.base)
    if (ApplySeed(eng, Fx(salt), r) != CoinStateStatus::OK)
      return 1;
  return eng.Checkpoint() == CoinStateStatus::OK ? 0 : 1;
}

int KillDuringCheckpoint(const stdfs::path& dir, const Scenario& s, const char* point) {
  CoinState eng(dir);
  Word r{};
  if (ApplySeed(eng, FxBlock(s.crash, s.spend), r) != CoinStateStatus::OK)
    return 1;
  setenv("SPECIE_KILL_AT", point, 1);
  eng.Checkpoint();
  return 7;
}

// The allocator has high-water h and exactly nfree free slots, with no holes and nothing pending.
bool AllocIs(const CoinState& eng, uint64_t h, size_t nfree) {
  specie::ledger::ICoinState::AllocatorSnapshot a;
  if (!eng.TestAllocatorSnapshot(a))
    return false;
  Out("    (allocator h=%llu free=%zu holes=%zu pending=%zu)\n",
      (unsigned long long)a.h,
      a.free.size(),
      a.holes.size(),
      a.pending.size());
  return a.h == h && a.free.size() == nfree && a.holes.empty() && a.pending.empty();
}

// Exactly the listed coins (checked against every coin the scenario ever touches) are members.
bool CoinSetIs(const CoinState& eng, const std::vector<uint32_t>& members, const std::vector<uint32_t>& universe) {
  for (const uint32_t salt : universe) {
    const bool want = std::find(members.begin(), members.end(), salt) != members.end();
    if (eng.Contains(Key(salt).data()) != want)
      return false;
  }
  return true;
}

int Verify(const stdfs::path& dir, const Scenario& s, const char* point, const Word& old_root, const Word& new_root) {
  g_fail = 0;
  const bool post = IsPost(point);
  const Word& want = post ? new_root : old_root;
  CoinState eng(dir);
  Check(!eng.FailedOpen(), "reopen after the kill succeeds (no reindex demanded)");
  Check(eng.Root() == want,
        post ? "recovered the NEW checkpoint (post-commit durable)"
             : "recovered the OLD checkpoint (pre-commit, batch not written)");
  Check(eng.PersistedRoot() == want, "PersistedRoot matches the recovered root (old-XOR-new, not torn)");
  std::vector<uint32_t> universe = s.base;
  universe.push_back(s.crash);
  universe.push_back(0xC0FFEE);
  universe.push_back(0xBADC0DE);
  std::vector<uint32_t> members = s.base;
  if (post) {
    members.erase(std::remove(members.begin(), members.end(), s.spend), members.end());
    members.push_back(s.crash);
  }
  Check(CoinSetIs(eng, members, universe),
        post ? "coin set is the NEW side's exactly (crashed block's create and spend both applied)"
             : "coin set is the OLD side's exactly (crashed block's create and spend both absent)");
  // Pre: one slot per base coin. Post: one more slot, and a spent coin's slot is on the free list.
  const uint64_t h = s.base.size() + (post ? 1 : 0);
  const size_t nfree = (post && s.spend != kNoSpend) ? 1 : 0;
  Check(AllocIs(eng, h, nfree), "allocator matches the recovered side exactly (high-water and free list)");
  Check(eng.CheckConsistency(true) == Consistency::Ok, "deep consistency check Ok on the recovered store");

  Word r{};
  Check(ApplySeed(eng, Fx(0xC0FFEE), r) == CoinStateStatus::OK, "a new coin applies on the recovered store");
  Check(!(r == want), "and it moves the root");
  Check(eng.Checkpoint() == CoinStateStatus::OK, "post-recovery checkpoint OK");
  Check(eng.Reopen() && eng.Root() == r, "post-recovery checkpoint is itself durable (reopen)");
  members.push_back(0xC0FFEE);
  Check(CoinSetIs(eng, members, universe), "after reopen the coin set holds the new coin too");
  // The new coin reuses a free slot if there is one, else takes the next high-water slot.
  Check(nfree ? AllocIs(eng, h, nfree - 1) : AllocIs(eng, h + 1, 0),
        "after reopen the allocator advanced by exactly the new coin's slot");
  Check(eng.CheckConsistency(true) == Consistency::Ok, "deep consistency check Ok after progress and reopen");
  return g_fail;
}

void RunPoint(const Scenario& s, const char* point, const Word& old_root, const Word& new_root) {
  Out("  [%s] kill @ %s:\n", s.name, point);
  const stdfs::path dir = stdfs::temp_directory_path() / (std::string("specie-se-c2-") + s.name + "-" + point);
  stdfs::remove_all(dir);
  Check(ExitCode(RunChild([&] { return Baseline(dir, s); })) == 0, "baseline checkpoint built");
  Check(DiedBySigkill(RunChild([&] { return KillDuringCheckpoint(dir, s, point); })), "killed inside Checkpoint");
  g_fail += ExitCode(RunChild([&] { return Verify(dir, s, point, old_root, new_root); }));
  stdfs::remove_all(dir);
}
std::string MapKeyForSalt(uint32_t salt) {
  std::string k = "K";
  for (int i = 0; i < 4; ++i)
    k.push_back((char)((salt >> (8 * i)) & 0xff));
  for (int i = 0; i < 44; ++i)
    k.push_back('\0');
  return k;
}

void RunTornStateDetection() {
  Out("  [torn-state detection]:\n");
  const stdfs::path dir = stdfs::temp_directory_path() / "specie-se-c3-torn";
  stdfs::remove_all(dir);

  {
    CoinState eng(dir);
    Word r{};
    Check(ApplySeed(eng, Fx(1), r) == CoinStateStatus::OK, "apply leaf 1");
    Check(ApplySeed(eng, Fx(2), r) == CoinStateStatus::OK, "apply leaf 2");
    Check(ApplySeed(eng, Fx(3), r) == CoinStateStatus::OK, "apply leaf 3");
    Check(eng.Checkpoint() == CoinStateStatus::OK, "checkpoint the 3-leaf set");
    Check(eng.CheckConsistency(false) == Consistency::Ok, "healthy: cheap check Ok");
    Check(eng.CheckConsistency(true) == Consistency::Ok, "healthy: deep fsck Ok");
  }

  {
    CoinState eng(dir);
    Check(eng.CheckConsistency(true) == Consistency::Ok, "healthy after reopen: deep fsck Ok");
  }

  {
    leveldb::DB* db = nullptr;
    leveldb::Options o;
    o.create_if_missing = false;
    o.paranoid_checks = true;
    o.compression = leveldb::kNoCompression;
    leveldb::Status s = leveldb::DB::Open(o, dir.string(), &db);
    Check(s.ok() && db, "raw-open the coin state store for surgery");
    if (db) {
      leveldb::WriteOptions w;
      w.sync = true;
      Check(db->Delete(w, MapKeyForSalt(2)).ok(), "deleted one 'K' map entry (forge the tear)");
      delete db;
    }
  }

  {
    CoinState eng(dir);
    Check(eng.CheckConsistency(false) == Consistency::Ok, "torn store: cheap check still Ok (H + free range intact)");
    Check(eng.CheckConsistency(true) == Consistency::MapCountMismatch,
          "torn store: deep fsck reports MapCountMismatch (nodes-vs-map split)");
  }
  stdfs::remove_all(dir);
}
}

int main() {
  Out("== CoinState SIGKILL-injection (leveldb NodeStore, old-XOR-new) ==\n");

  const Scenario scenarios[] = {
      {"nonempty", {1}, 2},
      {"multi", {4, 5, 6}, 7},
      {"empty", {}, 3},
      {"spend", {8, 9}, 10, 8},
  };
  for (const auto& s : scenarios) {
    Word old_root{}, new_root{};
    Check(ExpectedRoots(s, old_root, new_root), "reference store applied every block of the scenario");
    Check(!(old_root == new_root), "old_root != new_root (sanity: the crashed commit changes the root)");
    RunPoint(s, "engine_commit_pre", old_root, new_root);
    RunPoint(s, "engine_commit_post", old_root, new_root);
  }

  RunTornStateDetection();

  Out("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
