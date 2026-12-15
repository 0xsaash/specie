// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for RecoverCoinState, which reconciles a per-instance coin state with the committed-tip
// pointer. The cases run over the real block database and cover each reachable state:
// in sync, behind by one block (roll forward from the tip's journal), ahead by one block
// (revert the surplus pending connect), and the last-resort path when neither repair applies,
// including a pending marker that is not exactly one above the tip. After a repair the root, the
// coin set, the allocator and the persisted root all match the tip, and the marker is cleared.
// They also cover torn parents, undecodable index keys, body-store repair refusals, read faults,
// crash windows during sparse connects, and uncertain commits after sync faults.
// Each case uses its own absolute temporary directories.

#include <chainstate/state_recovery.hpp>
#include <chainstate/recovery.hpp>
#include <ledger/coin_state.hpp>
#include <ledger/ledger_journal.hpp>
#include "util/placed_record.hpp"
#include <consensus/genesis_roots.h>

#include <chain.h>
#include <chainstate/disk_index_codec.hpp>
#include <chainstate/blake3_pow.hpp>
#include <uint256.h>

#include <leveldb/env.h>
#include <leveldb/status.h>
#include <leveldb/slice.h>

#include <fcntl.h>
#include <sys/wait.h>
#include <unistd.h>
#include <csignal>

#include <boost/test/unit_test.hpp>

#include <array>
#include <atomic>
#include <cstdint>
#include <cstring>
#include <deque>
#include <filesystem>
#include <memory>
#include <span>
#include <stdexcept>
#include <string>
#include <vector>

namespace srfs = std::filesystem;
using specie::ledger::CoinState;
using specie::ledger::Word;
using specie::chainstate::RecoveryResult;
using specie::storage::BlockDB;
using specie::storage::TipPointer;

namespace {
std::vector<uint8_t> Fx(uint32_t salt) {
  std::vector<uint8_t> b{1, 0, 0, 0, 0x00};
  std::array<uint8_t, 48> key{};
  for (int i = 0; i < 4; ++i)
    key[i] = (uint8_t)((salt >> (8 * i)) & 0xff);
  b.insert(b.end(), key.begin(), key.end());
  return b;
}
std::span<const uint8_t> Sp(const uint256& h) {
  return std::span<const uint8_t>(h.data(), 32);
}

Word Cw(uint8_t seed) {
  Word w{};
  w[0] = seed;
  return w;
}

CBlockHeader MkHeader(const uint256& prev, uint32_t t, const std::array<uint8_t, 48>& sroot) {
  CBlockHeader h;
  h.nVersion = 1;
  h.hashPrevBlock = prev;
  h.payloadRoot.SetNull();
  h.nTime = t;
  h.nBits = 0x207fffff;
  h.nNonce = 0;
  std::memcpy(h.stateRoot.data(), sroot.data(), 48);
  h.rulesVersion = 1;
  h.extraNonce = 0;
  h.ringRoot.SetNull();
  h.executionRoot.SetNull();
  // spec: def:hdrid
  return h;
}

struct Chain {
  CoinState& eng;
  BlockDB& db;
  std::deque<CBlockIndex> spine;
  std::deque<uint256> hashes;
  std::array<uint8_t, 48> rgen = specie::consensus::RGenesisStateRootBytes();

  CBlockIndex* Push(const CBlockHeader& h) {
    hashes.push_back(h.GetHash());
    spine.emplace_back(h);
    CBlockIndex* n = &spine.back();
    n->phashBlock = &hashes.back();
    return n;
  }
  void Genesis() {
    CBlockIndex* g = Push(MkHeader(uint256(), 1000, rgen));
    g->pprev = nullptr;
    g->nHeight = 0;
    g->nStatus = BLOCK_VALID_TRANSACTIONS;
    const auto e = EncodeDiskIndex(*g);
    TipPointer tip;
    tip.height = 0;
    std::memcpy(tip.hash.data(), g->GetBlockHash().data(), 32);
    std::memcpy(tip.root.data(), rgen.data(), 48);
    db.CommitConnect(Sp(g->GetBlockHash()), std::span<const uint8_t>(e.data(), e.size()), tip);
  }
  std::array<uint8_t, 48> ConnectNext(uint32_t salt) {
    CBlockIndex* parent = &spine.back();
    const uint64_t h = (uint64_t)parent->nHeight + 1;
    const auto fx = Fx(salt);
    Word r{};
    std::vector<uint8_t> record;
    BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(eng, fx, r, record));
    eng.Checkpoint();
    std::array<uint8_t, 48> root{};
    std::memcpy(root.data(), r.data(), 48);
    CBlockIndex* n = Push(MkHeader(parent->GetBlockHash(), (uint32_t)(1000 + h), root));
    n->pprev = parent;
    n->nHeight = (int)h;
    n->nStatus = BLOCK_VALID_TRANSACTIONS;
    const auto e = EncodeDiskIndex(*n);
    db.WriteJournal(h, Sp(n->GetBlockHash()), record);
    TipPointer tip;
    tip.height = h;
    std::memcpy(tip.hash.data(), n->GetBlockHash().data(), 32);
    std::memcpy(tip.root.data(), root.data(), 48);
    db.CommitConnect(Sp(n->GetBlockHash()), std::span<const uint8_t>(e.data(), e.size()), tip);
    return root;
  }
  std::array<uint8_t, 48> ConnectNextPlaced(const specie::ledger::PlacedBlock& pb) {
    CBlockIndex* parent = &spine.back();
    const uint64_t h = (uint64_t)parent->nHeight + 1;
    Word r{};
    std::vector<uint8_t> record;
    BOOST_REQUIRE(eng.ApplyPlaced(pb, r, record) == specie::ledger::CoinStateStatus::OK);
    eng.Checkpoint();
    std::array<uint8_t, 48> root{};
    std::memcpy(root.data(), r.data(), 48);
    CBlockIndex* n = Push(MkHeader(parent->GetBlockHash(), (uint32_t)(1000 + h), root));
    n->pprev = parent;
    n->nHeight = (int)h;
    n->nStatus = BLOCK_VALID_TRANSACTIONS;
    const auto e = EncodeDiskIndex(*n);
    db.WriteJournal(h, Sp(n->GetBlockHash()), record);
    TipPointer tip;
    tip.height = h;
    std::memcpy(tip.hash.data(), n->GetBlockHash().data(), 32);
    std::memcpy(tip.root.data(), root.data(), 48);
    db.CommitConnect(Sp(n->GetBlockHash()), std::span<const uint8_t>(e.data(), e.size()), tip);
    return root;
  }
};

inline specie::ledger::PlacedBlock SparseCreate(const Word& c, uint64_t slot) {
  specie::ledger::PlacedBlock pb;
  pb.txs.push_back({{}, {{c, slot}}});
  return pb;
}

void ExpectAlloc(const CoinState& eng,
                 uint64_t h,
                 const std::vector<uint64_t>& free,
                 const std::vector<std::pair<uint64_t, uint64_t>>& holes,
                 const std::vector<uint64_t>& pending,
                 const char* where) {
  specie::ledger::ICoinState::AllocatorSnapshot s;
  BOOST_REQUIRE_MESSAGE(eng.TestAllocatorSnapshot(s), where << ": allocator snapshot unavailable");
  BOOST_CHECK_MESSAGE(s.h == h, where << ": high-water " << s.h << " != expected " << h);
  BOOST_CHECK_MESSAGE(s.free == free, where << ": free-set mismatch (size " << s.free.size() << ")");
  BOOST_CHECK_MESSAGE(s.holes == holes, where << ": hole-range set mismatch (size " << s.holes.size() << ")");
  BOOST_CHECK_MESSAGE(s.pending == pending, where << ": pending-set mismatch (size " << s.pending.size() << ")");
}

enum class CrashAt { AfterJournalPending, AfterCheckpoint, AfterTip };

[[noreturn]] void ChildBuildSparseAndCrash(const srfs::path& edir,
                                           const srfs::path& ddir,
                                           const Word& sparse,
                                           CrashAt crash) {
  std::signal(SIGABRT, SIG_DFL);
  CoinState eng(edir);
  BlockDB db(ddir, false, true);
  Chain c{eng, db};
  c.Genesis();
  c.ConnectNext(1);
  c.ConnectNext(2);
  c.ConnectNext(3);

  CBlockIndex* parent = &c.spine.back();
  Word r4{};
  std::vector<uint8_t> rec4;
  if (eng.ApplyPlaced(SparseCreate(sparse, 45), r4, rec4) != specie::ledger::CoinStateStatus::OK)
    _exit(20);
  std::array<uint8_t, 48> root4{};
  std::memcpy(root4.data(), r4.data(), 48);
  CBlockIndex* n = c.Push(MkHeader(parent->GetBlockHash(), 1004, root4));
  n->pprev = parent;
  n->nHeight = 4;
  n->nStatus = BLOCK_VALID_TRANSACTIONS;
  const auto entry = EncodeDiskIndex(*n);
  const uint256 bhash = n->GetBlockHash();

  db.WriteJournal(4, Sp(bhash), rec4);
  db.WritePendingConnect(4, std::span<const uint8_t>(bhash.data(), 32));
  if (crash == CrashAt::AfterJournalPending)
    _exit(0);
  if (eng.Checkpoint() != specie::ledger::CoinStateStatus::OK)
    _exit(21);
  if (crash == CrashAt::AfterCheckpoint)
    _exit(0);
  TipPointer tip;
  tip.height = 4;
  std::memcpy(tip.hash.data(), bhash.data(), 32);
  std::memcpy(tip.root.data(), root4.data(), 48);
  db.CommitConnect(Sp(bhash), std::span<const uint8_t>(entry.data(), entry.size()), tip);
  _exit(0);
}

struct Dirs {
  srfs::path eng, db;
  explicit Dirs(const std::string& tag) {
    eng = srfs::temp_directory_path() / ("specie-srec-" + tag + "-eng");
    db = srfs::temp_directory_path() / ("specie-srec-" + tag + "-db");
    srfs::remove_all(eng);
    srfs::remove_all(db);
  }
  ~Dirs() {
    srfs::remove_all(eng);
    srfs::remove_all(db);
  }
};

bool RootIs(CoinState& e, const std::array<uint8_t, 48>& r) {
  return e.Root() == r;
}

class SyncFaultWritableFile : public leveldb::WritableFile {
  std::unique_ptr<leveldb::WritableFile> t_;
  std::atomic<bool>& fail_;

public:
  SyncFaultWritableFile(leveldb::WritableFile* t, std::atomic<bool>& f) : t_(t), fail_(f) {}
  leveldb::Status Append(const leveldb::Slice& d) override { return t_->Append(d); }
  leveldb::Status Flush() override { return t_->Flush(); }
  leveldb::Status Close() override { return t_->Close(); }
  leveldb::Status Sync() override {
    if (!fail_.load())
      return t_->Sync();
    (void)t_->Flush();
    return leveldb::Status::IOError("injected sync fault (fsync barrier failed)");
  }
  std::string GetName() const override { return t_->GetName(); }
};
class SyncFaultEnv : public leveldb::EnvWrapper {
  std::atomic<bool> fail_{false};

public:
  SyncFaultEnv() : leveldb::EnvWrapper(leveldb::Env::Default()) {}
  void ArmSyncFault(bool on) { fail_.store(on); }
  leveldb::Status NewWritableFile(const std::string& f, leveldb::WritableFile** r) override {
    leveldb::WritableFile* raw = nullptr;
    const auto s = target()->NewWritableFile(f, &raw);
    if (!s.ok())
      return s;
    *r = new SyncFaultWritableFile(raw, fail_);
    return s;
  }
  leveldb::Status NewAppendableFile(const std::string& f, leveldb::WritableFile** r) override {
    leveldb::WritableFile* raw = nullptr;
    const auto s = target()->NewAppendableFile(f, &raw);
    if (!s.ok())
      return s;
    *r = new SyncFaultWritableFile(raw, fail_);
    return s;
  }
};
int RC(specie::ledger::CoinStateStatus s) {
  return static_cast<int>(s);
}

struct TornParentState final : specie::ledger::ICoinState {
  using Status = specie::ledger::CoinStateStatus;
  Word root_now{};
  Word root_fwd{};
  bool deep_checked = false;
  bool throw_on_check = false;
  int forward_calls = 0, revert_calls = 0;
  Consistency CheckConsistency(bool deep) override {
    if (!deep)
      return Consistency::Ok;
    deep_checked = true;
    if (throw_on_check)
      throw std::runtime_error("scripted deep-fsck read fault");
    return Consistency::LiveSlotMarkedEmpty;
  }
  Status ApplyPlacedRecordForward(std::span<const uint8_t>, Word& out) override {
    ++forward_calls;
    out = root_fwd;
    return Status::OK;
  }
  Status RevertPlaced(std::span<const uint8_t>, Word& out) override {
    ++revert_calls;
    out = root_now;
    return Status::OK;
  }
  Status Checkpoint() override { return Status::OK; }
  Word PersistedRoot() const override { return root_now; }
  bool Contains(const uint8_t*) const override { return false; }
  Word Root() const override { return root_now; }
  bool Reopen() override { return true; }
};
}

BOOST_AUTO_TEST_SUITE(state_recovery)

BOOST_AUTO_TEST_CASE(in_sync) {
  Dirs d("insync");
  CoinState eng(d.eng);
  BlockDB db(d.db, false, true);
  Chain c{eng, db};
  c.Genesis();
  c.ConnectNext(1);
  const auto root2 = c.ConnectNext(2);
  BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::IN_SYNC, "in-sync -> IN_SYNC");
  BOOST_CHECK_MESSAGE(RootIs(eng, root2), "coin state unchanged at tip root");
}

BOOST_AUTO_TEST_CASE(behind_by_one) {
  Dirs d("behind");
  CoinState eng(d.eng);
  BlockDB db(d.db, false, true);
  Chain c{eng, db};
  c.Genesis();
  const auto root1 = c.ConnectNext(1);
  const auto root2 = c.ConnectNext(2);
  const auto fx1 = Fx(1);
  const auto fx2 = Fx(2);
  const uint8_t* coin1 = fx1.data() + 5;
  const uint8_t* coin2 = fx2.data() + 5;
  BOOST_CHECK_MESSAGE(eng.Contains(coin1) && eng.Contains(coin2), "both coins live at the tip (h2)");
  {
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(db.ReadJournal(2, Sp(c.spine.back().GetBlockHash()), rec));
    Word r{};
    BOOST_REQUIRE(eng.RevertPlaced(rec, r) == specie::ledger::CoinStateStatus::OK);
    eng.Checkpoint();
  }
  BOOST_CHECK_MESSAGE(RootIs(eng, root1), "planted: coin state behind-by-one (at parent root)");
  BOOST_CHECK_MESSAGE(eng.Contains(coin1) && !eng.Contains(coin2),
                      "index-exact revert: block-2's coin GONE, block-1's coin REMAINS (coin set == parent's)");
  BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::REPAIRED_BEHIND,
                      "behind -> REPAIRED_BEHIND");
  BOOST_CHECK_MESSAGE(RootIs(eng, root2), "coin state rolled FORWARD to the tip root");
  BOOST_CHECK_MESSAGE(eng.PersistedRoot() == root2, "the roll-forward was checkpointed");
  BOOST_CHECK_MESSAGE(eng.Contains(coin1) && eng.Contains(coin2), "both coins live again after the roll-forward");
  ExpectAlloc(eng, 2, {}, {}, {}, "rolled forward (h=2)");
  BOOST_CHECK(eng.CheckConsistency(true) == specie::ledger::ICoinState::Consistency::Ok);
  BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::IN_SYNC,
                      "idempotent: second pass IN_SYNC");
}

BOOST_AUTO_TEST_CASE(torn_parent_refuses_before_rollforward_replay) {
  Dirs d("pd4-torn-parent");
  std::array<uint8_t, 48> root1{}, root2{};
  {
    CoinState real(d.eng);
    BlockDB db(d.db, false, true);
    Chain c{real, db};
    c.Genesis();
    root1 = c.ConnectNext(1);
    root2 = c.ConnectNext(2);
  }

  BlockDB db(d.db, false, false);
  TornParentState eng;
  std::memcpy(eng.root_now.data(), root1.data(), 48);
  std::memcpy(eng.root_fwd.data(), root2.data(), 48);

  const auto rr = specie::chainstate::RecoverCoinState(eng, db);
  BOOST_CHECK_MESSAGE(
      rr == RecoveryResult::LAST_RESORT,
      "a torn (deep-fsck-only) recovered parent must refuse with LAST_RESORT, not attempt the aborting replay. Got "
          << static_cast<int>(rr));
  BOOST_CHECK_MESSAGE(
      eng.deep_checked,
      "the gate must run the DEEP fsck — a cheap check returns Ok here and would miss the LiveSlotMarkedEmpty tear");
  BOOST_CHECK_MESSAGE(
      eng.forward_calls == 0 && eng.revert_calls == 0,
      "controlled refusal: NO replay mutation ran (roll-forward place_at / roll-back RevertPlaced) — that is what "
      "would SIGABRT on the desynced allocator. forward="
          << eng.forward_calls << " revert=" << eng.revert_calls);
}

BOOST_AUTO_TEST_CASE(torn_parent_deep_fsck_read_fault_refuses) {
  Dirs d("pd4-fsck-throw");
  std::array<uint8_t, 48> root1{}, root2{};
  {
    CoinState real(d.eng);
    BlockDB db(d.db, false, true);
    Chain c{real, db};
    c.Genesis();
    root1 = c.ConnectNext(1);
    root2 = c.ConnectNext(2);
  }

  BlockDB db(d.db, false, false);
  TornParentState eng;
  eng.throw_on_check = true;
  std::memcpy(eng.root_now.data(), root1.data(), 48);
  std::memcpy(eng.root_fwd.data(), root2.data(), 48);

  RecoveryResult rr = RecoveryResult::IN_SYNC;
  BOOST_CHECK_NO_THROW(rr = specie::chainstate::RecoverCoinState(eng, db));
  BOOST_CHECK_MESSAGE(rr == RecoveryResult::LAST_RESORT,
                      "a deep-fsck read fault during recovery must be caught and refused as LAST_RESORT. Got "
                          << static_cast<int>(rr));
  BOOST_CHECK_MESSAGE(eng.deep_checked, "the deep fsck ran (and threw)");
  BOOST_CHECK_MESSAGE(eng.forward_calls == 0 && eng.revert_calls == 0,
                      "no replay mutation ran after the faulting check");
}

BOOST_AUTO_TEST_CASE(ahead_by_one) {
  Dirs d("ahead");
  CoinState eng(d.eng);
  BlockDB db(d.db, false, true);
  Chain c{eng, db};
  c.Genesis();
  c.ConnectNext(1);
  const auto root2 = c.ConnectNext(2);
  const auto fx3 = Fx(3);
  std::vector<uint8_t> rec3;
  Word r3{};
  BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(eng, fx3, r3, rec3));
  eng.Checkpoint();
  std::array<uint8_t, 48> root3{};
  std::memcpy(root3.data(), r3.data(), 48);
  uint256 h2hash;
  std::memcpy(h2hash.data(), c.spine.back().GetBlockHash().data(), 32);
  const uint256 h3hash = MkHeader(h2hash, 1003, root3).GetHash();
  db.WriteJournal(3, Sp(h3hash), rec3);
  db.WritePendingConnect(3, std::span<const uint8_t>(h3hash.data(), 32));
  BOOST_CHECK_MESSAGE(!RootIs(eng, root2), "planted: coin state ahead-by-one (surplus checkpoint)");
  BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::REPAIRED_AHEAD,
                      "ahead -> REPAIRED_AHEAD");
  BOOST_CHECK_MESSAGE(RootIs(eng, root2), "coin state rolled BACK to the committed tip root");
  BOOST_CHECK_MESSAGE(eng.PersistedRoot() == root2, "the roll-back was checkpointed");
  BOOST_CHECK_MESSAGE(!eng.Contains(fx3.data() + 5), "the surplus block's coin is gone");
  BOOST_CHECK_MESSAGE(eng.Contains(Fx(2).data() + 5), "the tip block's coin remains");
  ExpectAlloc(eng, 2, {}, {}, {}, "rolled back (h=2)");
  BOOST_CHECK(eng.CheckConsistency(true) == specie::ledger::ICoinState::Consistency::Ok);
}

BOOST_AUTO_TEST_CASE(a_pending_marker_not_exactly_one_above_the_tip_is_not_replayed) {
  Dirs d("ahead-wrong-height");
  CoinState eng(d.eng);
  BlockDB db(d.db, false, true);
  Chain c{eng, db};
  c.Genesis();
  c.ConnectNext(1);
  c.ConnectNext(2);
  const auto fx3 = Fx(3);
  std::vector<uint8_t> rec3;
  Word r3{};
  BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(eng, fx3, r3, rec3));
  BOOST_REQUIRE(eng.Checkpoint() == specie::ledger::CoinStateStatus::OK);
  uint256 h2hash;
  std::memcpy(h2hash.data(), c.spine.back().GetBlockHash().data(), 32);
  std::array<uint8_t, 48> root3{};
  std::memcpy(root3.data(), r3.data(), 48);
  const uint256 h3hash = MkHeader(h2hash, 1003, root3).GetHash();
  db.WriteJournal(4, Sp(h3hash), rec3);
  db.WritePendingConnect(4, std::span<const uint8_t>(h3hash.data(), 32));

  BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::LAST_RESORT,
                      "a marker at tip+2 is not a one-block gap and is not replayed");
  BOOST_CHECK_MESSAGE(RootIs(eng, root3), "no revert ran: the coin state is untouched");
  BOOST_CHECK(eng.Contains(fx3.data() + 5));
  uint64_t mh = 0;
  std::array<uint8_t, 32> mhash{};
  BOOST_CHECK_MESSAGE(!db.ReadPendingConnect(mh, mhash), "the untrusted marker is cleared");
}

BOOST_AUTO_TEST_CASE(a_cleared_marker_makes_the_next_clean_recovery_in_sync) {
  Dirs d("marker_cleared");
  CoinState eng(d.eng);
  BlockDB db(d.db, false, true);
  Chain c{eng, db};
  c.Genesis();
  c.ConnectNext(1);
  const auto root2 = c.ConnectNext(2);
  const auto fx3 = Fx(3);
  std::vector<uint8_t> rec3;
  Word r3{};
  BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(eng, fx3, r3, rec3));
  eng.Checkpoint();
  std::array<uint8_t, 48> root3{};
  std::memcpy(root3.data(), r3.data(), 48);
  uint256 h2hash;
  std::memcpy(h2hash.data(), c.spine.back().GetBlockHash().data(), 32);
  const uint256 h3hash = MkHeader(h2hash, 1003, root3).GetHash();
  db.WriteJournal(3, Sp(h3hash), rec3);
  db.WritePendingConnect(3, std::span<const uint8_t>(h3hash.data(), 32));

  uint64_t mh = 0;
  std::array<uint8_t, 32> mhash{};
  BOOST_REQUIRE_MESSAGE(db.ReadPendingConnect(mh, mhash),
                        "fixture: the pending-connect marker must be planted, or the clearing checks are vacuous");
  BOOST_CHECK_EQUAL(mh, 3u);

  BOOST_REQUIRE_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::REPAIRED_AHEAD,
                        "the planted surplus connect must be repaired (ahead-by-one -> REPAIRED_AHEAD)");
  BOOST_CHECK_MESSAGE(RootIs(eng, root2), "coin state rolled BACK to the committed tip root");

  BOOST_CHECK_MESSAGE(
      !db.ReadPendingConnect(mh, mhash),
      "the pending-connect marker MUST be cleared once recovery reaches a quiescent state (the recovery)");

  BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::IN_SYNC,
                      "a clean recovery after a completed repair must be IN_SYNC, never a second REPAIRED_AHEAD");
  BOOST_CHECK_MESSAGE(RootIs(eng, root2), "and the second pass leaves the coin state where the first put it");
}

const std::vector<uint64_t> kNoFree{};
const std::vector<uint64_t> kNoPending{};
const std::vector<std::pair<uint64_t, uint64_t>> kNoHoles{};
const std::vector<std::pair<uint64_t, uint64_t>> kHole3to45{{3, 45}};

BOOST_AUTO_TEST_CASE(behind_by_one_non_policy_sparse_restores_the_exact_allocator) {
  Dirs d("behind-sparse");
  {
    CoinState eng(d.eng);
    BlockDB db(d.db, false, true);
    Chain c{eng, db};
    c.Genesis();
    c.ConnectNext(1);
    c.ConnectNext(2);
    const auto root3 = c.ConnectNext(3);
    ExpectAlloc(eng, 3, kNoFree, kNoHoles, kNoPending, "after block3");
    const Word sparse = Cw(0xC5);
    const auto root4 = c.ConnectNextPlaced(SparseCreate(sparse, 45));
    ExpectAlloc(eng, 46, kNoFree, kHole3to45, kNoPending, "after sparse@45");
    BOOST_CHECK(eng.Contains(sparse.data()));

    {
      std::vector<uint8_t> rec;
      BOOST_REQUIRE(db.ReadJournal(4, Sp(c.spine.back().GetBlockHash()), rec));
      Word r{};
      BOOST_REQUIRE(eng.RevertPlaced(rec, r) == specie::ledger::CoinStateStatus::OK);
      eng.Checkpoint();
    }
    BOOST_CHECK_MESSAGE(RootIs(eng, root3), "planted behind-by-one (coin state at block-3 root)");
    ExpectAlloc(eng, 3, kNoFree, kNoHoles, kNoPending, "planted behind (parent allocator)");

    BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::REPAIRED_BEHIND,
                        "behind -> REPAIRED_BEHIND");
    BOOST_CHECK_MESSAGE(RootIs(eng, root4), "rolled forward to the sparse tip root");
    BOOST_CHECK_MESSAGE(eng.Contains(sparse.data()), "the sparse coin@45 is live again");
    ExpectAlloc(eng, 46, kNoFree, kHole3to45, kNoPending, "rolled forward (exact allocator)");
    BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::IN_SYNC,
                        "idempotent: second pass IN_SYNC");
  }
  {
    CoinState eng(d.eng);
    ExpectAlloc(eng, 46, kNoFree, kHole3to45, kNoPending, "after reopen");
    BOOST_CHECK(eng.Contains(Cw(0xC5).data()));
  }
}

BOOST_AUTO_TEST_CASE(ahead_by_one_non_policy_sparse_rolls_back_the_exact_allocator) {
  Dirs d("ahead-sparse");
  {
    CoinState eng(d.eng);
    BlockDB db(d.db, false, true);
    Chain c{eng, db};
    c.Genesis();
    c.ConnectNext(1);
    c.ConnectNext(2);
    const auto root3 = c.ConnectNext(3);
    const Word sparse = Cw(0xC6);

    Word r4{};
    std::vector<uint8_t> rec4;
    BOOST_REQUIRE(eng.ApplyPlaced(SparseCreate(sparse, 45), r4, rec4) == specie::ledger::CoinStateStatus::OK);
    eng.Checkpoint();
    ExpectAlloc(eng, 46, kNoFree, kHole3to45, kNoPending, "surplus sparse applied");
    std::array<uint8_t, 48> root4{};
    std::memcpy(root4.data(), r4.data(), 48);
    uint256 h3hash;
    std::memcpy(h3hash.data(), c.spine.back().GetBlockHash().data(), 32);
    const uint256 h4hash = MkHeader(h3hash, 1004, root4).GetHash();
    db.WriteJournal(4, Sp(h4hash), rec4);
    db.WritePendingConnect(4, std::span<const uint8_t>(h4hash.data(), 32));

    BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::REPAIRED_AHEAD,
                        "ahead -> REPAIRED_AHEAD");
    BOOST_CHECK_MESSAGE(RootIs(eng, root3), "rolled back to the committed tip root");
    BOOST_CHECK_MESSAGE(!eng.Contains(sparse.data()), "the rolled-back sparse coin is gone");
    ExpectAlloc(eng, 3, kNoFree, kNoHoles, kNoPending, "rolled back (exact allocator — NOT the sparse {h=46,hole})");
  }
  {
    CoinState eng(d.eng);
    ExpectAlloc(eng, 3, kNoFree, kNoHoles, kNoPending, "after reopen");
  }
}

BOOST_AUTO_TEST_CASE(process_crash_in_the_sparse_connect_windows_recovers_the_exact_allocator) {
  struct Row {
    CrashAt crash;
    const char* tag;
    RecoveryResult rr;
    bool sparse_live;
    uint64_t h;
    const std::vector<std::pair<uint64_t, uint64_t>>* holes;
  };
  const Row rows[] = {
      {CrashAt::AfterJournalPending, "after-journal-pending", RecoveryResult::IN_SYNC, false, 3, &kNoHoles},
      {CrashAt::AfterCheckpoint, "after-checkpoint", RecoveryResult::REPAIRED_AHEAD, false, 3, &kNoHoles},
      {CrashAt::AfterTip, "after-tip", RecoveryResult::IN_SYNC, true, 46, &kHole3to45},
  };
  const Word sparse = Cw(0xC8);
  for (const Row& row : rows) {
    Dirs d(std::string("crash-") + row.tag);
    const pid_t pid = fork();
    BOOST_REQUIRE(pid >= 0);
    if (pid == 0)
      ChildBuildSparseAndCrash(d.eng, d.db, sparse, row.crash);
    int status = 0;
    BOOST_REQUIRE(waitpid(pid, &status, 0) == pid);
    BOOST_REQUIRE_MESSAGE(WIFEXITED(status) && WEXITSTATUS(status) == 0,
                          row.tag << ": child crashed cleanly at the window (exit "
                                  << (WIFEXITED(status) ? WEXITSTATUS(status) : -1) << ")");

    CoinState eng(d.eng);
    BlockDB db(d.db, false, false);
    BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == row.rr, row.tag << ": recovery result");
    BOOST_CHECK_MESSAGE(eng.Contains(sparse.data()) == row.sparse_live, row.tag << ": sparse-coin liveness");
    ExpectAlloc(eng, row.h, kNoFree, *row.holes, kNoPending, row.tag);
    TipPointer tp;
    BOOST_REQUIRE(db.ReadTip(tp));
    BOOST_CHECK_MESSAGE(eng.Root() == tp.root && eng.PersistedRoot() == tp.root,
                        row.tag << ": live and persisted roots equal the committed tip root");
    uint64_t mh = 0;
    std::array<uint8_t, 32> mhash{};
    BOOST_CHECK_MESSAGE(!db.ReadPendingConnect(mh, mhash), row.tag << ": the pending-connect marker is cleared");
    BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::IN_SYNC,
                        row.tag << ": idempotent IN_SYNC");
  }
}

BOOST_AUTO_TEST_CASE(last_resort) {
  Dirs d("lastresort");
  CoinState eng(d.eng);
  BlockDB db(d.db, false, true);
  Chain c{eng, db};
  c.Genesis();
  c.ConnectNext(1);
  c.ConnectNext(2);
  Word r{};
  std::vector<uint8_t> rec;
  BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(eng, Fx(99), r, rec));
  BOOST_REQUIRE(eng.Checkpoint() == specie::ledger::CoinStateStatus::OK);
  BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::LAST_RESORT,
                      "unreconcilable divergence -> LAST_RESORT (matrix keeps its teeth)");
  BOOST_CHECK_MESSAGE(eng.Root() == r && eng.PersistedRoot() == r, "LAST_RESORT runs no replay on the coin state");
  BOOST_CHECK(eng.Contains(Fx(99).data() + 5));
}

BOOST_AUTO_TEST_CASE(absent_tip_with_committed_index_is_not_fresh) {
  Dirs d("absent-tip-index");
  CoinState eng(d.eng);
  BlockDB db(d.db, false, true);
  const std::array<uint8_t, 48> rgen = specie::consensus::RGenesisStateRootBytes();
  const CBlockHeader ghdr = MkHeader(uint256(), 1000, rgen);
  uint256 gh = ghdr.GetHash();
  CBlockIndex g(ghdr);
  g.phashBlock = &gh;
  g.nHeight = 0;
  g.nStatus = BLOCK_VALID_TRANSACTIONS;
  const auto e = EncodeDiskIndex(g);
  db.WriteIndexSync(Sp(gh), std::span<const uint8_t>(e.data(), e.size()));

  TipPointer P;
  BOOST_REQUIRE_MESSAGE(!db.ReadTip(P), "no committed tip (lost)");
  BOOST_REQUIRE_MESSAGE(!db.HasTipKey(), "the tip key is genuinely ABSENT (not malformed)");
  BOOST_REQUIRE_MESSAGE(db.AnyIndexEntry(), "but a committed block index exists — this is a real chain");
  BOOST_CHECK_MESSAGE(
      specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::LAST_RESORT,
      "a real chain with a lost tip + R_GENESIS coinstate must be LAST_RESORT, NEVER FRESH (would re-genesis it)");
}

BOOST_AUTO_TEST_CASE(truly_empty_datadir_is_fresh) {
  Dirs d("empty-fresh");
  CoinState eng(d.eng);
  BlockDB db(d.db, false, true);
  TipPointer P;
  BOOST_REQUIRE(!db.ReadTip(P) && !db.HasTipKey() && !db.AnyIndexEntry());
  BOOST_CHECK_MESSAGE(specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::FRESH,
                      "a genuinely empty datadir is FRESH");
}

BOOST_AUTO_TEST_CASE(undecodable_index_key_is_not_fresh) {
  Dirs d("undecodable-index");
  CoinState eng(d.eng);
  BlockDB db(d.db, false, true);
  db.TestPlantMalformedIndexKey();

  TipPointer P;
  BOOST_REQUIRE_MESSAGE(!db.ReadTip(P) && !db.HasTipKey(), "no tip (lost), so FRESH hinges on AnyIndexEntry");
  const std::array<uint8_t, 48> rgen = specie::consensus::RGenesisStateRootBytes();
  BOOST_REQUIRE_MESSAGE(std::memcmp(eng.Root().data(), rgen.data(), 48) == 0,
                        "fresh coinstate sits at R_GENESIS (pre-maturity shape)");
  BOOST_REQUIRE_MESSAGE(db.AnyIndexEntry(),
                        "an undecodable index key must count as 'an entry may exist' (no fail-open)");
  BOOST_CHECK_MESSAGE(
      specie::chainstate::RecoverCoinState(eng, db) == RecoveryResult::LAST_RESORT,
      "a corrupt-but-present index + lost tip + R_GENESIS must be LAST_RESORT, NEVER FRESH (would re-genesis)");
}

BOOST_AUTO_TEST_CASE(body_repair_refuses_when_a_committed_index_entry_cannot_decode) {
  namespace srfs2 = std::filesystem;
  const srfs2::path root = srfs2::temp_directory_path() / "specie-srec-idxincomplete";
  srfs2::remove_all(root);
  const srfs2::path blocks = root / "blocks";
  const srfs2::path blockdb = root / "blockdb";
  const std::array<uint8_t, 48> rgen = specie::consensus::RGenesisStateRootBytes();

  FlatFilePos p0, p1, p2;
  {
    specie::chainstate::BodyStore bodies(blocks, 1u << 20, 4096);
    p0 = bodies.WriteBody(std::vector<uint8_t>(200, 0x11));
    p1 = bodies.WriteBody(std::vector<uint8_t>(200, 0x22));
    p2 = bodies.WriteBody(std::vector<uint8_t>(200, 0x33));
  }
  BOOST_REQUIRE(!p0.IsNull() && !p1.IsNull() && !p2.IsNull());
  const srfs2::path active = blocks / "blk00000.dat";
  const uint64_t size_before = srfs2::file_size(active);

  {
    BlockDB db(blockdb, false, true);
    auto write_valid = [&](const FlatFilePos& p, uint32_t t) {
      const CBlockHeader h = MkHeader(uint256(), 1000 + t, rgen);
      uint256 hh = h.GetHash();
      CBlockIndex ix(h);
      ix.phashBlock = &hh;
      ix.nHeight = (int)t;
      ix.nStatus = BLOCK_VALID_TRANSACTIONS | BLOCK_HAVE_DATA;
      ix.nFile = p.nFile;
      ix.nDataPos = p.nPos;
      const auto e = EncodeDiskIndex(ix);
      db.WriteIndexSync(Sp(hh), std::span<const uint8_t>(e.data(), e.size()));
    };
    write_valid(p0, 1);
    write_valid(p1, 2);
    uint256 h2;
    for (int i = 0; i < 32; ++i)
      h2.data()[i] = (uint8_t)(0x77 + i);
    const std::vector<uint8_t> garbage = {0xDE, 0xAD};
    db.WriteIndexSync(Sp(h2), std::span<const uint8_t>(garbage.data(), garbage.size()));
  }

  {
    int fd = ::open(active.c_str(), O_RDWR);
    BOOST_REQUIRE(fd >= 0);
    uint8_t x = 0;
    BOOST_REQUIRE(::pread(fd, &x, 1, (off_t)(p2.nPos + 8)) == 1);
    x ^= 0xff;
    ::pwrite(fd, &x, 1, (off_t)(p2.nPos + 8));
    ::fsync(fd);
    ::close(fd);
  }

  specie::chainstate::BodyStore bodies(blocks, 1u << 20, 4096);
  BlockDB db(blockdb, false, false);
  BOOST_CHECK_MESSAGE(
      !specie::chainstate::RepairBodyStore(bodies, db),
      "an undecodable committed index row ⇒ INCOMPLETE floor ⇒ RepairBodyStore must REFUSE (halt), never truncate");
  BOOST_CHECK_MESSAGE(
      srfs2::file_size(active) == size_before,
      "the corrupt last committed body was NOT truncated — its bytes are preserved despite the undecodable index row");
  srfs2::remove_all(root);
}

BOOST_AUTO_TEST_CASE(body_repair_refuses_on_iterator_read_failure) {
  namespace srfs2 = std::filesystem;
  const srfs2::path root = srfs2::temp_directory_path() / "specie-srec-iterfail";
  srfs2::remove_all(root);
  const srfs2::path blocks = root / "blocks";
  const srfs2::path blockdb = root / "blockdb";
  const std::array<uint8_t, 48> rgen = specie::consensus::RGenesisStateRootBytes();

  FlatFilePos p0, p1, p2;
  {
    specie::chainstate::BodyStore bodies(blocks, 1u << 20, 4096);
    p0 = bodies.WriteBody(std::vector<uint8_t>(200, 0x44));
    p1 = bodies.WriteBody(std::vector<uint8_t>(200, 0x55));
    p2 = bodies.WriteBody(std::vector<uint8_t>(200, 0x66));
  }
  BOOST_REQUIRE(!p0.IsNull() && !p1.IsNull() && !p2.IsNull());
  const srfs2::path active = blocks / "blk00000.dat";
  const uint64_t size_before = srfs2::file_size(active);

  {
    BlockDB db(blockdb, false, true);
    auto write_valid = [&](const FlatFilePos& p, uint32_t t) {
      const CBlockHeader h = MkHeader(uint256(), 5000 + t, rgen);
      uint256 hh = h.GetHash();
      CBlockIndex ix(h);
      ix.phashBlock = &hh;
      ix.nHeight = (int)t;
      ix.nStatus = BLOCK_VALID_TRANSACTIONS | BLOCK_HAVE_DATA;
      ix.nFile = p.nFile;
      ix.nDataPos = p.nPos;
      const auto e = EncodeDiskIndex(ix);
      db.WriteIndexSync(Sp(hh), std::span<const uint8_t>(e.data(), e.size()));
    };
    write_valid(p0, 1);
    write_valid(p1, 2);
  }
  {
    int fd = ::open(active.c_str(), O_RDWR);
    BOOST_REQUIRE(fd >= 0);
    uint8_t x = 0;
    BOOST_REQUIRE(::pread(fd, &x, 1, (off_t)(p2.nPos + 8)) == 1);
    x ^= 0xff;
    ::pwrite(fd, &x, 1, (off_t)(p2.nPos + 8));
    ::fsync(fd);
    ::close(fd);
  }

  specie::chainstate::BodyStore bodies(blocks, 1u << 20, 4096);
  BlockDB db(blockdb, false, false);
  db.TestSetIteratorReadFail(true);
  BOOST_CHECK_MESSAGE(
      !specie::chainstate::RepairBodyStore(bodies, db),
      "an iterator read failure ⇒ enumeration may have missed a committed row ⇒ RepairBodyStore must REFUSE");
  BOOST_CHECK_MESSAGE(srfs2::file_size(active) == size_before,
                      "no truncation — a committed body possibly missed by the errored iterator is preserved");
  srfs2::remove_all(root);
}

BOOST_AUTO_TEST_CASE(finality_floor_key_distinguishes_absent_from_present) {
  Dirs d("floorkey");
  BlockDB db(d.db, false, true);
  uint64_t f = 123;
  BOOST_CHECK_MESSAGE(!db.HasFinalityFloorKey() && !db.ReadFinalityFloor(f), "fresh: floor key ABSENT");
  BOOST_REQUIRE(db.WriteFinalityFloor(17));
  BOOST_CHECK_MESSAGE(db.HasFinalityFloorKey(), "after write: floor key PRESENT");
  BOOST_CHECK_MESSAGE(db.ReadFinalityFloor(f) && f == 17, "and reads back 17");
}

BOOST_AUTO_TEST_CASE(read_failed_marks_reports_incomplete_on_iterator_error) {
  Dirs d("failedmarks-iter");
  BlockDB db(d.db, false, true);
  db.AddFailedMark(std::span<const uint8_t>(std::array<uint8_t, 32>{{1}}.data(), 32));
  std::vector<std::array<uint8_t, 32>> marks;
  bool complete = true;
  db.ReadFailedMarks(marks, &complete);
  BOOST_CHECK_MESSAGE(complete && marks.size() == 1, "healthy scan: complete, one mark");
  db.TestSetIteratorReadFail(true);
  complete = true;
  db.ReadFailedMarks(marks, &complete);
  BOOST_CHECK_MESSAGE(!complete, "an iterator read failure must mark the failed-mark scan INCOMPLETE");
}

BOOST_AUTO_TEST_CASE(sync_fault_uncertain_commit_reconciles_via_block_index) {
  Dirs d("syncfault-uncertain");
  const int depth = static_cast<int>(specie::consensus::TREE_DEPTH);
  SyncFaultEnv env;

  std::array<uint8_t, 48> tip3_root{};
  {
    CoinState eng(d.eng, depth, &env);
    BlockDB db(d.db, false, true);
    BOOST_REQUIRE(!eng.FailedOpen());
    Chain c{eng, db};
    c.Genesis();
    c.ConnectNext(1);
    c.ConnectNext(2);
    tip3_root = c.ConnectNext(3);

    CBlockIndex* parent = &c.spine.back();
    Word r4{};
    std::vector<uint8_t> rec4;
    BOOST_REQUIRE(eng.ApplyPlaced(SparseCreate(Cw(0xB4), 45), r4, rec4) == specie::ledger::CoinStateStatus::OK);
    std::array<uint8_t, 48> root4{};
    std::memcpy(root4.data(), r4.data(), 48);
    CBlockIndex* n = c.Push(MkHeader(parent->GetBlockHash(), 1004, root4));
    n->pprev = parent;
    n->nHeight = 4;
    n->nStatus = BLOCK_VALID_TRANSACTIONS;
    const uint256 b4hash = n->GetBlockHash();
    db.WriteJournal(4, Sp(b4hash), rec4);
    db.WritePendingConnect(4, std::span<const uint8_t>(b4hash.data(), 32));
    env.ArmSyncFault(true);
    BOOST_CHECK_EQUAL(RC(eng.Checkpoint()), RC(specie::ledger::CoinStateStatus::IO_ERROR));
    env.ArmSyncFault(false);
  }

  {
    CoinState eng(d.eng);
    BlockDB db(d.db, false, false);
    BOOST_REQUIRE(!eng.FailedOpen());
    const auto rr = specie::chainstate::RecoverCoinState(eng, db);
    BOOST_CHECK_MESSAGE(rr == RecoveryResult::IN_SYNC || rr == RecoveryResult::REPAIRED_AHEAD,
                        "an uncertain commit must reconcile to the committed tip (IN_SYNC or REPAIRED_AHEAD); got "
                            << static_cast<int>(rr));
    BOOST_CHECK_MESSAGE(RootIs(eng, tip3_root),
                        "post-recovery root must be the committed block-3 tip, never the surplus block 4");
    ExpectAlloc(eng, 3, kNoFree, kNoHoles, kNoPending, "post-recovery allocator (block 3)");

    Word r{};
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(eng, Fx(99), r, rec));
    BOOST_CHECK_EQUAL(RC(eng.Checkpoint()), RC(specie::ledger::CoinStateStatus::OK));
  }
}

BOOST_AUTO_TEST_SUITE_END()
