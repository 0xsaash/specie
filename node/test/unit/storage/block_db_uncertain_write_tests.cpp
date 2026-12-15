// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests BlockDB against real LevelDB write and sync faults, injected through a fault Env passed
// as DBParams::testing_env (a test-only constructor argument). This exercises the actual
// CDBWrapper to LevelDB synced WriteBatch path, not a synthetic exception thrown before LevelDB.
// The main case fails only the fsync barrier after append and flush succeed, so durability of the
// commit is indeterminate. After reopen the tip must be either the old one or the new one, each
// paired with its own index entry and the matching pending-connect marker state, never a tip
// whose index entry is missing. A second case checks that a total write fault makes CommitConnect
// throw and lands nothing.

#include <storage/block_db.hpp>

#include <dbwrapper.h>

#include <leveldb/env.h>
#include <leveldb/status.h>
#include <leveldb/slice.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <atomic>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <span>
#include <vector>

using specie::storage::BlockDB;
using specie::storage::TipPointer;

namespace {
namespace sfs = std::filesystem;

class FaultWritableFile : public leveldb::WritableFile {
  std::unique_ptr<leveldb::WritableFile> t_;
  std::atomic<bool>& fail_all_;
  std::atomic<bool>& fail_sync_;
  std::atomic<int>& sync_faults_;

public:
  FaultWritableFile(leveldb::WritableFile* t, std::atomic<bool>& fa, std::atomic<bool>& fs, std::atomic<int>& sc)
      : t_(t), fail_all_(fa), fail_sync_(fs), sync_faults_(sc) {}
  leveldb::Status Append(const leveldb::Slice& d) override {
    return fail_all_.load() ? leveldb::Status::IOError("injected append fault") : t_->Append(d);
  }
  leveldb::Status Flush() override {
    return fail_all_.load() ? leveldb::Status::IOError("injected flush fault") : t_->Flush();
  }
  leveldb::Status Sync() override {
    if (fail_all_.load() || fail_sync_.load()) {
      sync_faults_.fetch_add(1, std::memory_order_relaxed);
      return leveldb::Status::IOError("injected sync fault (fsync barrier failed)");
    }
    return t_->Sync();
  }
  leveldb::Status Close() override { return t_->Close(); }
  std::string GetName() const override { return t_->GetName(); }
};
class FaultEnv : public leveldb::EnvWrapper {
  std::atomic<bool> fail_all_{false};
  std::atomic<bool> fail_sync_{false};
  std::atomic<int> sync_faults_{0};

public:
  FaultEnv() : leveldb::EnvWrapper(leveldb::Env::Default()) {}
  void ArmAll(bool on) { fail_all_.store(on); }
  void ArmSyncOnly(bool on) { fail_sync_.store(on); }
  int SyncFaults() const { return sync_faults_.load(std::memory_order_relaxed); }
  leveldb::Status NewWritableFile(const std::string& f, leveldb::WritableFile** r) override {
    leveldb::WritableFile* raw = nullptr;
    const auto s = target()->NewWritableFile(f, &raw);
    if (!s.ok())
      return s;
    *r = new FaultWritableFile(raw, fail_all_, fail_sync_, sync_faults_);
    return s;
  }
  leveldb::Status NewAppendableFile(const std::string& f, leveldb::WritableFile** r) override {
    leveldb::WritableFile* raw = nullptr;
    const auto s = target()->NewAppendableFile(f, &raw);
    if (!s.ok())
      return s;
    *r = new FaultWritableFile(raw, fail_all_, fail_sync_, sync_faults_);
    return s;
  }
};

std::array<uint8_t, 32> Hash32(uint8_t b) {
  std::array<uint8_t, 32> h{};
  h.fill(b);
  return h;
}
sfs::path FreshDir(const char* n) {
  const auto d = sfs::temp_directory_path() / n;
  sfs::remove_all(d);
  return d;
}

}

BOOST_AUTO_TEST_SUITE(block_db_uncertain_write)

BOOST_AUTO_TEST_CASE(commit_connect_sync_fault_is_uncertain_and_atomic_on_reopen) {
  const sfs::path dir = FreshDir("specie-blockdb-syncuncertain");
  const auto gen = Hash32(0x00);
  const auto b1 = Hash32(0x11);
  const std::vector<uint8_t> entry_g{0xA0, 0xA1, 0xA2, 0xA3};
  const std::vector<uint8_t> entry_1{0xB0, 0xB1, 0xB2, 0xB3};

  FaultEnv env;
  {
    BlockDB db(dir / "blockdb", false, true, &env);

    TipPointer tg;
    tg.height = 0;
    tg.hash = gen;
    db.CommitConnect(std::span<const uint8_t>(gen.data(), 32),
                     std::span<const uint8_t>(entry_g.data(), entry_g.size()),
                     tg);

    uint64_t ph = 0;
    std::array<uint8_t, 32> phash{};
    BOOST_REQUIRE_MESSAGE(!db.ReadPendingConnect(ph, phash), "CommitConnect erases the pending-connect marker");
    db.WritePendingConnect(1, std::span<const uint8_t>(b1.data(), 32));
    BOOST_REQUIRE(db.ReadPendingConnect(ph, phash) && ph == 1u && phash == b1);

    env.ArmSyncOnly(true);
    TipPointer t1;
    t1.height = 1;
    t1.hash = b1;
    BOOST_CHECK_THROW(db.CommitConnect(std::span<const uint8_t>(b1.data(), 32),
                                       std::span<const uint8_t>(entry_1.data(), entry_1.size()),
                                       t1),
                      dbwrapper_error);
    env.ArmSyncOnly(false);
    BOOST_CHECK_MESSAGE(
        env.SyncFaults() >= 1,
        "the commit reached the fsync BARRIER (a sync-uncertainty fault), not an earlier Append failure");
  }

  BlockDB db2(dir / "blockdb", false, false);
  TipPointer p{};
  BOOST_REQUIRE_MESSAGE(db2.ReadTip(p), "a committed tip is readable after the uncertain write");
  std::vector<uint8_t> e;
  if (p.height == 0) {
    BOOST_CHECK_MESSAGE(p.hash == gen, "OLD side: the tip is genesis");
    BOOST_CHECK_MESSAGE(db2.ReadIndex(std::span<const uint8_t>(gen.data(), 32), e) && e == entry_g,
                        "OLD side: genesis's index entry is present and intact");
    std::vector<uint8_t> e1;
    BOOST_CHECK_MESSAGE(!db2.ReadIndex(std::span<const uint8_t>(b1.data(), 32), e1),
                        "OLD side: block-1's index entry is ABSENT — the whole batch rolled back together (atomic)");
    uint64_t ph = 0;
    std::array<uint8_t, 32> phash{};
    BOOST_CHECK_MESSAGE(db2.ReadPendingConnect(ph, phash) && ph == 1u && phash == b1,
                        "OLD side: the pending-connect marker is still present (its erase is in the same batch)");
  } else {
    BOOST_REQUIRE_EQUAL(p.height, 1u);
    BOOST_CHECK_MESSAGE(p.hash == b1, "NEW side: the tip is block-1");
    BOOST_CHECK_MESSAGE(
        db2.ReadIndex(std::span<const uint8_t>(b1.data(), 32), e) && e == entry_1,
        "NEW side: block-1's index entry is present and intact — tip and entry landed together (atomic)");
    uint64_t ph = 0;
    std::array<uint8_t, 32> phash{};
    BOOST_CHECK_MESSAGE(!db2.ReadPendingConnect(ph, phash),
                        "NEW side: the pending-connect marker is gone (its erase landed with the tip)");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(commit_connect_total_write_fault_throws) {
  const sfs::path dir = FreshDir("specie-blockdb-writefault");
  const auto gen = Hash32(0x00);
  const std::vector<uint8_t> entry_g{0xA0, 0xA1, 0xA2, 0xA3};

  FaultEnv env;
  {
    BlockDB db(dir / "blockdb", false, true, &env);
    env.ArmAll(true);
    TipPointer tg;
    tg.height = 0;
    tg.hash = gen;
    BOOST_CHECK_THROW(db.CommitConnect(std::span<const uint8_t>(gen.data(), 32),
                                       std::span<const uint8_t>(entry_g.data(), entry_g.size()),
                                       tg),
                      dbwrapper_error);
    env.ArmAll(false);
  }
  {
    BlockDB db2(dir / "blockdb", false, false);
    TipPointer p{};
    std::vector<uint8_t> e;
    BOOST_CHECK_MESSAGE(!db2.ReadTip(p), "a failed write lands no tip");
    BOOST_CHECK_MESSAGE(!db2.ReadIndex(std::span<const uint8_t>(gen.data(), 32), e), "and no index entry");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
