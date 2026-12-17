// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Storage fault injection for the durable CoinState, using a leveldb Env that fails writes on demand.
// Checks the I/O error contract on the real engine: a commit write fault throws, poisons the engine
// and makes Checkpoint return IO_ERROR instead of aborting; the poison persists for later operations
// on the same handle, so read paths refuse; and a fresh handle from Reopen() recovers to the last
// good checkpoint. Also covers faults while opening the database, in the constructor and on reopen.

#include <ledger/coin_state.hpp>
#include "util/placed_record.hpp"
#include <ledger/i_coin_state.hpp>
#include <consensus/consensus_constants.h>

#include <leveldb/db.h>
#include <leveldb/env.h>
#include <leveldb/status.h>
#include <leveldb/slice.h>

#include <boost/test/unit_test.hpp>

#include <atomic>
#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <memory>
#include <span>
#include <stdexcept>
#include <vector>

using specie::ledger::CoinState;
using specie::ledger::CoinStateStatus;
using Word = specie::ledger::Word;

namespace {
namespace cfs = std::filesystem;

class FaultWritableFile : public leveldb::WritableFile {
  std::unique_ptr<leveldb::WritableFile> t_;
  std::atomic<bool>& fail_;

public:
  FaultWritableFile(leveldb::WritableFile* t, std::atomic<bool>& f) : t_(t), fail_(f) {}
  leveldb::Status Append(const leveldb::Slice& d) override {
    return fail_.load() ? leveldb::Status::IOError("injected write fault") : t_->Append(d);
  }
  leveldb::Status Flush() override {
    return fail_.load() ? leveldb::Status::IOError("injected flush fault") : t_->Flush();
  }
  leveldb::Status Sync() override {
    return fail_.load() ? leveldb::Status::IOError("injected sync fault") : t_->Sync();
  }
  leveldb::Status Close() override { return t_->Close(); }
  std::string GetName() const override { return t_->GetName(); }
};

int RC(CoinStateStatus s) {
  return static_cast<int>(s);
}

CoinStateStatus ApplySeed(CoinState& cs, std::span<const uint8_t> eff, Word& r) {
  std::vector<uint8_t> rec;
  return specie::testutil::ApplyEffectsAsPlaced(cs, eff, r, rec) ? CoinStateStatus::OK : CoinStateStatus::REJECTED;
}

class FaultEnv : public leveldb::EnvWrapper {
  std::atomic<bool> fail_{false};
  std::atomic<bool> open_fail_{false};

public:
  FaultEnv() : leveldb::EnvWrapper(leveldb::Env::Default()) {}
  void ArmWriteFault(bool on) { fail_.store(on); }
  void ArmOpenFault(bool on) { open_fail_.store(on); }
  leveldb::Status NewWritableFile(const std::string& f, leveldb::WritableFile** r) override {
    if (open_fail_.load())
      return leveldb::Status::IOError("injected open fault (NewWritableFile)");
    leveldb::WritableFile* raw = nullptr;
    const auto s = target()->NewWritableFile(f, &raw);
    if (!s.ok())
      return s;
    *r = new FaultWritableFile(raw, fail_);
    return s;
  }
  leveldb::Status NewAppendableFile(const std::string& f, leveldb::WritableFile** r) override {
    if (open_fail_.load())
      return leveldb::Status::IOError("injected open fault (NewAppendableFile)");
    leveldb::WritableFile* raw = nullptr;
    const auto s = target()->NewAppendableFile(f, &raw);
    if (!s.ok())
      return s;
    *r = new FaultWritableFile(raw, fail_);
    return s;
  }
};

std::vector<uint8_t> OneInsert(uint32_t seed) {
  std::vector<uint8_t> e(4 + 1 + 48, 0);
  e[0] = 1;
  e[4] = 0;
  for (int k = 0; k < 12; ++k) {
    const uint32_t limb = (seed * 31u + static_cast<uint32_t>(k) + 1u) % 0x7F000001u;
    for (int b = 0; b < 4; ++b)
      e[5 + 4 * k + b] = static_cast<uint8_t>(limb >> (8 * b));
  }
  return e;
}
specie::ledger::PlacedBlock FaultProbeBlock(uint32_t seed) {
  Word c{};
  for (int k = 0; k < 12; ++k) {
    const uint32_t limb = (seed * 31u + static_cast<uint32_t>(k) + 1u) % 0x7F000001u;
    for (int b = 0; b < 4; ++b)
      c[4 * k + b] = static_cast<uint8_t>(limb >> (8 * b));
  }
  specie::ledger::PlacedBlock b;
  b.txs.push_back({{}, {{c, 0}}});
  return b;
}
cfs::path FreshDir(const char* n) {
  const auto d = cfs::temp_directory_path() / n;
  cfs::remove_all(d);
  return d;
}

}

BOOST_AUTO_TEST_SUITE(coin_state_io_fault)

BOOST_AUTO_TEST_CASE(write_fault_poisons_then_fresh_handle_reopen_recovers) {
  const cfs::path dir = FreshDir("specie-cs-iofault");
  const int depth = static_cast<int>(specie::consensus::TREE_DEPTH);
  FaultEnv env;

  Word good_root{};
  Word final_root{};
  const auto c1 = OneInsert(1), c100 = OneInsert(100), c50 = OneInsert(50);
  {
    CoinState cs(dir, depth, &env);
    BOOST_REQUIRE(!cs.FailedOpen());

    Word r{};
    BOOST_REQUIRE_EQUAL(RC(ApplySeed(cs, OneInsert(1), r)), RC(CoinStateStatus::OK));
    BOOST_REQUIRE_EQUAL(RC(cs.Checkpoint()), RC(CoinStateStatus::OK));
    good_root = cs.PersistedRoot();
    BOOST_REQUIRE(good_root == r);

    Word r2{};
    BOOST_REQUIRE_EQUAL(RC(ApplySeed(cs, OneInsert(100), r2)), RC(CoinStateStatus::OK));
    env.ArmWriteFault(true);
    BOOST_CHECK_EQUAL(RC(cs.Checkpoint()), RC(CoinStateStatus::IO_ERROR));

    Word r3{};
    std::vector<uint8_t> rec;
    const auto st = cs.ApplyPlaced(FaultProbeBlock(200), r3, rec);
    BOOST_CHECK_MESSAGE(st == CoinStateStatus::IO_ERROR || st == CoinStateStatus::CORRUPT,
                        "a poisoned engine must fault, not apply; got " << RC(st));

    env.ArmWriteFault(false);
    BOOST_REQUIRE_MESSAGE(cs.Reopen(), "fresh-handle Reopen must recover the last committed checkpoint");
    BOOST_CHECK(!cs.FailedOpen());
    BOOST_CHECK(cs.PersistedRoot() == good_root);
    BOOST_CHECK_MESSAGE(cs.Root() == good_root, "the live root is the checkpoint root, not the faulted apply");
    BOOST_CHECK_MESSAGE(cs.Contains(c1.data() + 5), "the checkpointed coin is present after reopen");
    BOOST_CHECK_MESSAGE(!cs.Contains(c100.data() + 5), "the coin whose checkpoint faulted is absent after reopen");
    BOOST_CHECK(cs.CheckConsistency(true) == specie::ledger::ICoinState::Consistency::Ok);
    std::vector<uint64_t> next;
    BOOST_CHECK_MESSAGE(cs.PeekCreates(1, next) && next.size() == 1 && next[0] == 1,
                        "the allocator is back at the checkpoint: the next create is slot 1");

    Word r4{};
    BOOST_REQUIRE_EQUAL(RC(ApplySeed(cs, OneInsert(50), r4)), RC(CoinStateStatus::OK));
    BOOST_REQUIRE_EQUAL(RC(cs.Checkpoint()), RC(CoinStateStatus::OK));
    final_root = r4;
    BOOST_CHECK(cs.PersistedRoot() == final_root);
  }

  {
    CoinState cs2(dir, depth);
    BOOST_REQUIRE(!cs2.FailedOpen());
    BOOST_CHECK(cs2.CheckConsistency(true) == specie::ledger::ICoinState::Consistency::Ok);
    BOOST_CHECK_MESSAGE(cs2.PersistedRoot() == final_root, "a fresh handle reports the last checkpoint as persisted");
    BOOST_CHECK(cs2.Root() == final_root);
    BOOST_CHECK(cs2.Contains(c1.data() + 5));
    BOOST_CHECK(cs2.Contains(c50.data() + 5));
    BOOST_CHECK(!cs2.Contains(c100.data() + 5));
    specie::ledger::MembershipProof mp;
    BOOST_CHECK(cs2.Prove(c50.data() + 5, mp) && mp.present && mp.index == 1u);
  }
  cfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(constructor_open_fault_fails_safely_then_retry_recovers) {
  const cfs::path dir = FreshDir("specie-cs-openfault");
  const int depth = static_cast<int>(specie::consensus::TREE_DEPTH);
  FaultEnv env;
  env.ArmOpenFault(true);

  CoinState cs(dir, depth, &env);
  BOOST_CHECK(cs.FailedOpen());
  BOOST_CHECK_MESSAGE(cs.CheckConsistency(false) == specie::ledger::ICoinState::Consistency::MissingHighWater,
                      "a failed open reports MissingHighWater, so startup refuses to serve");

  Word r{};
  std::vector<uint8_t> rec;
  const auto st = cs.ApplyPlaced(FaultProbeBlock(1), r, rec);
  BOOST_CHECK_MESSAGE(st == CoinStateStatus::IO_ERROR || st == CoinStateStatus::CORRUPT,
                      "op on a NotOpened engine must fault, not crash; got " << RC(st));
  BOOST_CHECK_EQUAL(RC(cs.Checkpoint()), RC(CoinStateStatus::IO_ERROR));

  env.ArmOpenFault(false);
  BOOST_REQUIRE_MESSAGE(cs.Reopen(), "cleared fault → the same object must reopen successfully");
  BOOST_CHECK(!cs.FailedOpen());
  Word r2{};
  BOOST_REQUIRE_EQUAL(RC(ApplySeed(cs, OneInsert(7), r2)), RC(CoinStateStatus::OK));
  BOOST_REQUIRE_EQUAL(RC(cs.Checkpoint()), RC(CoinStateStatus::OK));
  cfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(reopen_open_fault_fails_safely_then_retry_recovers) {
  const cfs::path dir = FreshDir("specie-cs-reopenfault");
  const int depth = static_cast<int>(specie::consensus::TREE_DEPTH);
  FaultEnv env;

  CoinState cs(dir, depth, &env);
  BOOST_REQUIRE(!cs.FailedOpen());
  Word r{};
  BOOST_REQUIRE_EQUAL(RC(ApplySeed(cs, OneInsert(3), r)), RC(CoinStateStatus::OK));
  BOOST_REQUIRE_EQUAL(RC(cs.Checkpoint()), RC(CoinStateStatus::OK));
  const Word good = cs.PersistedRoot();

  env.ArmOpenFault(true);
  BOOST_CHECK(!cs.Reopen());
  BOOST_CHECK(cs.FailedOpen());
  Word r2{};
  std::vector<uint8_t> rec;
  const auto st = cs.ApplyPlaced(FaultProbeBlock(4), r2, rec);
  BOOST_CHECK_MESSAGE(st == CoinStateStatus::IO_ERROR || st == CoinStateStatus::CORRUPT,
                      "op after a failed reopen must fault, not crash; got " << RC(st));

  env.ArmOpenFault(false);
  BOOST_REQUIRE_MESSAGE(cs.Reopen(), "cleared fault → the same object must reopen and recover");
  BOOST_CHECK(!cs.FailedOpen());
  BOOST_CHECK(cs.PersistedRoot() == good);
  BOOST_CHECK(cs.Root() == good);
  BOOST_CHECK(cs.Contains(OneInsert(3).data() + 5));
  BOOST_CHECK(cs.CheckConsistency(true) == specie::ledger::ICoinState::Consistency::Ok);
  Word r3{};
  BOOST_REQUIRE_EQUAL(RC(ApplySeed(cs, OneInsert(9), r3)), RC(CoinStateStatus::OK));
  BOOST_REQUIRE_EQUAL(RC(cs.Checkpoint()), RC(CoinStateStatus::OK));
  cfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(read_paths_refuse_on_a_poisoned_engine) {
  const cfs::path dir = FreshDir("specie-cs-readpoison");
  const int depth = static_cast<int>(specie::consensus::TREE_DEPTH);
  FaultEnv env;
  env.ArmOpenFault(true);

  CoinState cs(dir, depth, &env);
  BOOST_REQUIRE(cs.FailedOpen());

  specie::ledger::MembershipProof mp;
  BOOST_CHECK_THROW(cs.ProveIndex(0, mp), std::exception);
  std::vector<uint64_t> slots;
  BOOST_CHECK_THROW(cs.PeekCreates(1, slots), std::exception);
  specie::ledger::ICoinState::AllocatorSnapshot snap;
  BOOST_CHECK_THROW(cs.TestAllocatorSnapshot(snap), std::exception);

  env.ArmOpenFault(false);
  BOOST_REQUIRE_MESSAGE(cs.Reopen(), "cleared fault → the same object must reopen");
  BOOST_REQUIRE(!cs.FailedOpen());
  BOOST_CHECK_NO_THROW(cs.ProveIndex(0, mp));
  BOOST_CHECK(!mp.present);
  BOOST_CHECK(cs.PeekCreates(1, slots) && slots.size() == 1 && slots[0] == 0);
  BOOST_CHECK(cs.TestAllocatorSnapshot(snap));
  cfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(noncanonical_node_hash_in_leveldb_reports_corrupt) {
  const cfs::path dir = FreshDir("specie-cs-noncanon-hash");
  const int depth = static_cast<int>(specie::consensus::TREE_DEPTH);

  const auto c1 = OneInsert(11), c2 = OneInsert(22);
  {
    CoinState cs(dir, depth);
    BOOST_REQUIRE(!cs.FailedOpen());
    Word r{};
    BOOST_REQUIRE_EQUAL(RC(ApplySeed(cs, c1, r)), RC(CoinStateStatus::OK));
    BOOST_REQUIRE_EQUAL(RC(ApplySeed(cs, c2, r)), RC(CoinStateStatus::OK));
    BOOST_REQUIRE_EQUAL(RC(cs.Checkpoint()), RC(CoinStateStatus::OK));
  }

  // Corrupt limb 0 of the stored hash in every leaf node record ('n' key, leaf flag 1, 99 bytes)
  // to the field modulus P = 0x7F000001. Layout: flag(1) + height(2) + key(48) + hash(48).
  {
    leveldb::Options opts;
    leveldb::DB* raw_db = nullptr;
    BOOST_REQUIRE(leveldb::DB::Open(opts, dir.string(), &raw_db).ok());
    std::unique_ptr<leveldb::DB> db(raw_db);
    std::unique_ptr<leveldb::Iterator> it(db->NewIterator(leveldb::ReadOptions()));
    size_t mutated = 0;
    for (it->Seek("n"); it->Valid(); it->Next()) {
      const leveldb::Slice k = it->key();
      if (k.empty() || k[0] != 'n')
        break;
      std::string v = it->value().ToString();
      if (v.size() == 3 + 96 && (static_cast<uint8_t>(v[0]) & 1u) != 0) {
        constexpr uint32_t kP = 0x7F000001u;
        for (size_t i = 0; i < 4; ++i)
          v[3 + 48 + i] = static_cast<char>((kP >> (8 * i)) & 0xffu);
        BOOST_REQUIRE(db->Put(leveldb::WriteOptions(), k, v).ok());
        ++mutated;
      }
    }
    BOOST_REQUIRE_EQUAL(mutated, 2u);
  }

  {
    CoinState cs(dir, depth);
    BOOST_REQUIRE(!cs.FailedOpen());
    specie::ledger::PlacedBlock spend;
    Word w1{};
    std::memcpy(w1.data(), c1.data() + 5, 48);
    spend.txs.push_back({{{w1, 0}}, {}});
    Word out_root{};
    std::vector<uint8_t> rec;
    BOOST_CHECK_EQUAL(RC(cs.ApplyPlaced(spend, out_root, rec)), RC(CoinStateStatus::CORRUPT));
  }
  cfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
