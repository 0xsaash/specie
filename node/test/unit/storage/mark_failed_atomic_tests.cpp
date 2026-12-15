// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that condemning a block writes both durable records in one batch.
// Marking a block FAILED has two halves: the index entry (FAILED status plus body position,
// so the body is retained and the rejection survives a restart) and the durable failed-set mark.
// The pair cannot be split: ReloadFailedBlocks iterates the set, so an entry without its mark is
// not re-materialised at startup and its FAILED status is invisible. For a consensus-invalid block
// this self-heals by re-validation, but a manual invalidateblock would be silently reversed by a
// crash between the writes. No ordering of two writes fixes this, so the tests require both records
// after one call, and both or neither after a call whose fsync failed.

#include <storage/block_db.hpp>

#include <dbwrapper.h>

#include <leveldb/env.h>
#include <leveldb/slice.h>
#include <leveldb/status.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <string>
#include <vector>

namespace sfs = std::filesystem;

namespace {

// Fails only the fsync barrier: the appended bytes reach the log, so the outcome of the write is
// uncertain and a reopen replays whatever was appended.
class SyncFaultFile : public leveldb::WritableFile {
  std::unique_ptr<leveldb::WritableFile> t_;
  std::atomic<bool>& fail_;

public:
  SyncFaultFile(leveldb::WritableFile* t, std::atomic<bool>& f) : t_(t), fail_(f) {}
  leveldb::Status Append(const leveldb::Slice& d) override { return t_->Append(d); }
  leveldb::Status Flush() override { return t_->Flush(); }
  leveldb::Status Close() override { return t_->Close(); }
  leveldb::Status Sync() override {
    if (fail_.load()) {
      (void)t_->Flush();
      return leveldb::Status::IOError("injected sync fault");
    }
    return t_->Sync();
  }
  std::string GetName() const override { return t_->GetName(); }
};
class SyncFaultEnv : public leveldb::EnvWrapper {
  std::atomic<bool> fail_{false};

public:
  SyncFaultEnv() : leveldb::EnvWrapper(leveldb::Env::Default()) {}
  void Arm(bool on) { fail_.store(on); }
  leveldb::Status NewWritableFile(const std::string& f, leveldb::WritableFile** r) override {
    leveldb::WritableFile* raw = nullptr;
    const auto s = target()->NewWritableFile(f, &raw);
    if (!s.ok())
      return s;
    *r = new SyncFaultFile(raw, fail_);
    return s;
  }
  leveldb::Status NewAppendableFile(const std::string& f, leveldb::WritableFile** r) override {
    leveldb::WritableFile* raw = nullptr;
    const auto s = target()->NewAppendableFile(f, &raw);
    if (!s.ok())
      return s;
    *r = new SyncFaultFile(raw, fail_);
    return s;
  }
};

}

BOOST_AUTO_TEST_SUITE(mark_failed_atomic)

BOOST_AUTO_TEST_CASE(condemning_a_block_writes_the_entry_and_the_mark_together) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-mark-failed-atomic";
  sfs::remove_all(dir);
  specie::storage::BlockDB db(dir, false, true);

  std::array<uint8_t, 32> hash{};
  for (int i = 0; i < 32; ++i)
    hash[i] = static_cast<uint8_t>(0xA0 + i);
  const std::vector<uint8_t> entry{0x01, 0x02, 0x03, 0x04};

  db.MarkFailedAtomic(hash, entry);

  std::vector<uint8_t> got;
  BOOST_REQUIRE_MESSAGE(db.ReadIndex(hash, got), "the FAILED index entry must be durable");
  BOOST_CHECK_MESSAGE(got == entry, "and must round-trip byte for byte");

  std::vector<std::array<uint8_t, 32>> marks;
  db.ReadFailedMarks(marks);
  const bool marked = std::find(marks.begin(), marks.end(), hash) != marks.end();
  BOOST_CHECK_MESSAGE(
      marked,
      "the durable failed-SET mark is missing. ReloadFailedBlocks iterates the SET, so this block is never "
      "re-materialised at startup and its durable FAILED status is invisible — which silently reverses a "
      "manual invalidateblock");
}

BOOST_AUTO_TEST_CASE(condemning_the_same_block_twice_does_not_duplicate_the_mark) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-mark-failed-atomic-dup";
  sfs::remove_all(dir);
  specie::storage::BlockDB db(dir, false, true);

  std::array<uint8_t, 32> hash{};
  for (int i = 0; i < 32; ++i)
    hash[i] = static_cast<uint8_t>(0xB0 + i);
  const std::vector<uint8_t> entry{0x09};

  const std::vector<uint8_t> entry2{0x0A, 0x0B};
  db.MarkFailedAtomic(hash, entry);
  db.MarkFailedAtomic(hash, entry2);

  std::vector<std::array<uint8_t, 32>> marks;
  db.ReadFailedMarks(marks);
  const size_t n = static_cast<size_t>(std::count(marks.begin(), marks.end(), hash));
  BOOST_CHECK_MESSAGE(n == 1, "the mark must appear exactly once, got " << n);
  BOOST_CHECK_EQUAL(marks.size(), 1u);
  std::vector<uint8_t> got;
  BOOST_REQUIRE(db.ReadIndex(hash, got));
  BOOST_CHECK_MESSAGE(got == entry2, "the second condemn rewrites the index entry");
}

// With the fsync barrier failing, the call throws and its outcome is uncertain. After a reopen the
// index entry and the failed mark are either both present or both absent, never one without the other.
BOOST_AUTO_TEST_CASE(an_uncertain_condemn_lands_both_records_or_neither) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-mark-failed-atomic-sync";
  sfs::remove_all(dir);
  std::array<uint8_t, 32> hash{};
  for (int i = 0; i < 32; ++i)
    hash[i] = static_cast<uint8_t>(0xC0 + i);
  const std::vector<uint8_t> entry{0x05, 0x06, 0x07};

  SyncFaultEnv env;
  {
    specie::storage::BlockDB db(dir, false, true, &env);
    env.Arm(true);
    BOOST_CHECK_THROW(db.MarkFailedAtomic(hash, entry), dbwrapper_error);
    env.Arm(false);
  }

  specie::storage::BlockDB db2(dir, false, false);
  std::vector<uint8_t> got;
  const bool have_entry = db2.ReadIndex(hash, got);
  std::vector<std::array<uint8_t, 32>> marks;
  bool complete = false;
  db2.ReadFailedMarks(marks, &complete);
  BOOST_REQUIRE(complete);
  const bool have_mark = std::find(marks.begin(), marks.end(), hash) != marks.end();
  BOOST_CHECK_MESSAGE(have_entry == have_mark,
                      "entry and mark landed apart: entry=" << have_entry << " mark=" << have_mark);
  if (have_entry)
    BOOST_CHECK(got == entry);
}

BOOST_AUTO_TEST_CASE(many_marks_scale_remove_and_survive_reopen) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-mark-failed-atomic-scale";
  sfs::remove_all(dir);

  constexpr int N = 300;
  auto hashN = [](int n) {
    std::array<uint8_t, 32> h{};
    h[0] = static_cast<uint8_t>(n & 0xff);
    h[1] = static_cast<uint8_t>((n >> 8) & 0xff);
    for (int i = 2; i < 32; ++i)
      h[i] = 0xA0;
    return h;
  };

  {
    specie::storage::BlockDB db(dir, false, true);
    for (int n = 0; n < N; ++n)
      db.MarkFailedAtomic(hashN(n), std::vector<uint8_t>{static_cast<uint8_t>(n)});

    std::vector<std::array<uint8_t, 32>> marks;
    db.ReadFailedMarks(marks);
    BOOST_CHECK_MESSAGE(marks.size() == static_cast<size_t>(N),
                        "all " << N << " per-hash marks must read back, got " << marks.size());
    for (int n = 0; n < N; ++n)
      BOOST_CHECK_MESSAGE(std::find(marks.begin(), marks.end(), hashN(n)) != marks.end(),
                          "mark " << n << " missing from the prefix scan");

    db.RemoveFailedMark(hashN(150));
    marks.clear();
    db.ReadFailedMarks(marks);
    BOOST_CHECK_EQUAL(marks.size(), static_cast<size_t>(N - 1));
    BOOST_CHECK_MESSAGE(std::find(marks.begin(), marks.end(), hashN(150)) == marks.end(),
                        "the removed mark must be gone");
    BOOST_CHECK_MESSAGE(std::find(marks.begin(), marks.end(), hashN(149)) != marks.end() &&
                            std::find(marks.begin(), marks.end(), hashN(151)) != marks.end(),
                        "removing one key must not disturb its neighbours");
  }

  specie::storage::BlockDB db2(dir, false, false);
  std::vector<std::array<uint8_t, 32>> marks;
  db2.ReadFailedMarks(marks);
  BOOST_CHECK_MESSAGE(marks.size() == static_cast<size_t>(N - 1),
                      "the failed set must survive a reopen (durable per-hash keys), got " << marks.size());
  BOOST_CHECK_MESSAGE(std::find(marks.begin(), marks.end(), hashN(150)) == marks.end(),
                      "the removed mark must stay removed across a reopen");
  BOOST_CHECK_MESSAGE(std::find(marks.begin(), marks.end(), hashN(0)) != marks.end(),
                      "a kept mark must survive the reopen");
}

BOOST_AUTO_TEST_SUITE_END()
