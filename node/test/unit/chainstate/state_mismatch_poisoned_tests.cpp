// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// state_mismatch_poisoned_tests: CommitResult::STATE_MISMATCH_POISONED means the coin-state Apply
// succeeded, the computed root did not match the header stateRoot, and the in-memory Revert of the
// emitted journal then failed. A failed revert implies the engine itself is broken, so this is a
// local fault and not a verdict on the block.
// The sink must therefore map it to ENGINE_POISONED (recover and halt), never REJECT_INVALID, which
// would durably mark a possibly valid block and its subtree BLOCK_FAILED_VALID and condemn it again
// as CACHED_INVALID on every restart.
// The test scripts an ICoinState whose Apply succeeds with a non-matching root and whose Revert
// fails, and checks the sink returns ENGINE_POISONED.
#include <chainstate/coin_state_commit_sink_graft.hpp>
#include <ledger/coin_state.hpp>
#include <chainstate/block_commit.hpp>
#include <chainstate/body_store.hpp>
#include <storage/block_db.hpp>
#include <ledger/i_coin_state.hpp>
#include <ledger/ledger_journal.hpp>
#include <tx/transaction.hpp>
#include "util/mempool_fixture.hpp"
#include <fstream>
#include <consensus/genesis_roots.h>
#include <chain.h>
#include <sync.h>
#include <kernel/cs_main.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <span>
#include <stdexcept>
#include <vector>

namespace {
namespace sfs = std::filesystem;

bool LoadSigFixture(specie::tx::Word& owner, std::vector<std::vector<uint8_t>>& sigs) {
  std::ifstream fx("node/test/fixtures/mempool_keys.bin", std::ios::binary);
  if (!fx)
    return false;
  fx.read(reinterpret_cast<char*>(owner.data()), 48);
  if (fx.gcount() != 48)
    return false;
  for (int i = 0; i < specie::testfix::FIXTURE_NSIGS; ++i) {
    uint8_t lb[4];
    fx.read(reinterpret_cast<char*>(lb), 4);
    if (fx.gcount() != 4)
      return false;
    const uint32_t len = lb[0] | (lb[1] << 8) | (lb[2] << 16) | (uint32_t(lb[3]) << 24);
    std::vector<uint8_t> sg(len);
    fx.read(reinterpret_cast<char*>(sg.data()), len);
    if ((uint32_t)fx.gcount() != len)
      return false;
    sigs.push_back(std::move(sg));
  }
  return true;
}

uint256 PatU(uint8_t b) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(b + i);
  return w;
}
uint384 U384(const specie::ledger::Word& b) {
  uint384 w;
  std::memcpy(w.begin(), b.data(), 48);
  return w;
}

struct RevertFailState final : specie::ledger::ICoinState {
  using Word = specie::ledger::Word;
  using Status = specie::ledger::CoinStateStatus;
  bool reopened = false;
  Status Checkpoint() override { return Status::OK; }
  Word PersistedRoot() const override { return Word{}; }
  bool Contains(const uint8_t*) const override { return false; }
  Word Root() const override { return specie::consensus::RGenesisStateRootBytes(); }
  bool Reopen() override {
    reopened = true;
    return true;
  }
};

struct ThrowingContainsState final : specie::ledger::ICoinState {
  using Word = specie::ledger::Word;
  using Status = specie::ledger::CoinStateStatus;
  Status Checkpoint() override { return Status::OK; }
  Word PersistedRoot() const override { return Word{}; }
  bool Contains(const uint8_t*) const override { throw std::runtime_error("scripted Contains storage fault"); }
  Word Root() const override { return Word{}; }
  bool Reopen() override { return true; }
};

struct AccumulatingState final : specie::ledger::ICoinState {
  using Word = specie::ledger::Word;
  using Status = specie::ledger::CoinStateStatus;
  int committed = 0, working = 0, apply_count = 0, checkpoint_count = 0;
  bool fail_checkpoint_once = false, reopened = false;
  static Word RootFor(int level) {
    Word w{};
    w[0] = static_cast<uint8_t>(level);
    return w;
  }
  Status ApplyPlaced(const specie::ledger::PlacedBlock&, Word& out_root, std::vector<uint8_t>& rec) override {
    ++apply_count;
    ++working;
    out_root = RootFor(working);
    rec.assign(8, 0x01);
    return Status::OK;
  }
  Status RevertPlaced(std::span<const uint8_t>, Word& out_root) override {
    --working;
    out_root = RootFor(working);
    return Status::OK;
  }
  Status Checkpoint() override {
    ++checkpoint_count;
    if (fail_checkpoint_once) {
      fail_checkpoint_once = false;
      return Status::IO_ERROR;
    }
    committed = working;
    return Status::OK;
  }
  Word PersistedRoot() const override { return RootFor(committed); }
  bool Contains(const uint8_t*) const override { return false; }
  Word Root() const override { return RootFor(working); }
  bool Reopen() override {
    reopened = true;
    working = committed;
    return true;
  }
};
struct ValueGateState final : specie::ledger::ICoinState {
  using Word = specie::ledger::Word;
  using Status = specie::ledger::CoinStateStatus;
  Consistency consistency = Consistency::Ok;
  bool checked = false, reopened = false, throw_consistency = false;
  int check_count = 0;
  Status ApplyPlaced(const specie::ledger::PlacedBlock&, Word& r, std::vector<uint8_t>& rec) override {
    r = Word{};
    rec.clear();
    return Status::OK;
  }
  Status RevertPlaced(std::span<const uint8_t>, Word& r) override {
    r = Word{};
    return Status::OK;
  }
  Status Checkpoint() override { return Status::OK; }
  Word PersistedRoot() const override { return Word{}; }
  bool Contains(const uint8_t*) const override { return false; }
  Word Root() const override { return specie::consensus::RGenesisStateRootBytes(); }
  bool Reopen() override {
    reopened = true;
    return true;
  }
  Consistency CheckConsistency(bool) override {
    checked = true;
    ++check_count;
    if (throw_consistency)
      throw std::runtime_error("scripted consistency-check storage fault");
    return consistency;
  }
};

struct WrongRevertRootState final : specie::ledger::ICoinState {
  using Word = specie::ledger::Word;
  using Status = specie::ledger::CoinStateStatus;
  Word revert_root{};
  Status ApplyPlaced(const specie::ledger::PlacedBlock&, Word& r, std::vector<uint8_t>& rec) override {
    r = Word{};
    rec.clear();
    return Status::OK;
  }
  Status RevertPlaced(std::span<const uint8_t>, Word& r) override {
    r = revert_root;
    return Status::OK;
  }
  Status Checkpoint() override { return Status::OK; }
  Word PersistedRoot() const override { return Word{}; }
  bool Contains(const uint8_t*) const override { return false; }
  Word Root() const override { return Word{}; }
  bool Reopen() override { return true; }
};

struct DirtyRevertState final : specie::ledger::ICoinState {
  using Word = specie::ledger::Word;
  using Status = specie::ledger::CoinStateStatus;
  int committed = 1, working = 1;
  bool reopened = false;
  static Word RootFor(int level) {
    Word w{};
    w[0] = static_cast<uint8_t>(level);
    return w;
  }
  Status ApplyPlaced(const specie::ledger::PlacedBlock&, Word& r, std::vector<uint8_t>& rec) override {
    ++working;
    r = RootFor(working);
    rec.assign(8, 0x01);
    return Status::OK;
  }
  Status RevertPlaced(std::span<const uint8_t>, Word& r) override {
    --working;
    r = RootFor(0xEE);
    return Status::OK;
  }
  Status Checkpoint() override {
    committed = working;
    return Status::OK;
  }
  Word PersistedRoot() const override { return RootFor(committed); }
  bool Contains(const uint8_t*) const override { return false; }
  Word Root() const override { return RootFor(working); }
  bool Reopen() override {
    reopened = true;
    working = committed;
    return true;
  }
};

struct VfOutcome {
  specie::chainstate::IStateCommitSink::Result r;
  bool checked;
};
VfOutcome RunValueFailWithConsistency(specie::ledger::ICoinState::Consistency c, const char* tag) {
  const sfs::path tmp = sfs::temp_directory_path() / (std::string("specie-valuefail-") + tag);
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  ValueGateState eng;
  eng.consistency = c;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(rgen);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1) + 1000, specie::tx::Word{}});
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);
  std::vector<uint8_t> effects(4, 0x00);
  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = effects;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, body, effects);

  const auto r = sink.OnConnect(blk1);
  VfOutcome out{r, eng.checked};
  sfs::remove_all(tmp);
  return out;
}

VfOutcome RunStateMismatchWithConsistency(specie::ledger::ICoinState::Consistency c, const char* tag) {
  const sfs::path tmp = sfs::temp_directory_path() / (std::string("specie-statemismatch-") + tag);
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  ValueGateState eng;
  eng.consistency = c;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  specie::ledger::Word nonzero{};
  for (size_t i = 0; i < nonzero.size(); ++i)
    nonzero[i] = static_cast<uint8_t>(0x40 + i);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(nonzero);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);
  std::vector<uint8_t> effects(4, 0x00);
  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = effects;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, body, effects);

  const auto r = sink.OnConnect(blk1);
  VfOutcome out{r, eng.checked};
  sfs::remove_all(tmp);
  return out;
}

struct TwoAttempt {
  specie::chainstate::IStateCommitSink::Result r1{}, r2{};
  int checks = 0;
};
TwoAttempt RunTwoStateMismatchAttempts(bool throw1,
                                       specie::ledger::ICoinState::Consistency c1,
                                       bool throw2,
                                       specie::ledger::ICoinState::Consistency c2,
                                       const char* tag) {
  const sfs::path tmp = sfs::temp_directory_path() / (std::string("specie-twoattempt-") + tag);
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  ValueGateState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  specie::ledger::Word nonzero{};
  for (size_t i = 0; i < nonzero.size(); ++i)
    nonzero[i] = static_cast<uint8_t>(0x40 + i);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(nonzero);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);
  const std::vector<uint8_t> effects(4, 0x00);
  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = effects;
    return specie::chainstate::PayloadOutcome::Ok;
  });

  eng.throw_consistency = throw1;
  eng.consistency = c1;
  sink.SetPendingPayload(key, body, effects);
  const auto r1 = sink.OnConnect(blk1);

  eng.throw_consistency = throw2;
  eng.consistency = c2;
  sink.SetPendingPayload(key, body, effects);
  const auto r2 = sink.OnConnect(blk1);

  const int checks = eng.check_count;
  sfs::remove_all(tmp);
  return {r1, r2, checks};
}
}

BOOST_AUTO_TEST_SUITE(state_mismatch_poisoned)

BOOST_AUTO_TEST_CASE(revert_failure_is_engine_poisoned_not_reject_invalid) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-state-mismatch-poisoned";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  RevertFailState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  specie::ledger::Word nonzero{};
  for (size_t i = 0; i < nonzero.size(); ++i)
    nonzero[i] = static_cast<uint8_t>(0x40 + i);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(nonzero);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  std::vector<uint8_t> effects(4, 0x00);
  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = effects;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, cb_body, effects);

  const Result r = sink.OnConnect(blk1);
  BOOST_CHECK_MESSAGE(
      r == Result::ENGINE_POISONED,
      "a coin-state REVERT failure (STATE_MISMATCH_POISONED) is an ENGINE fault, not a block verdict — the "
      "sink must return ENGINE_POISONED (recover + FATAL halt), NEVER REJECT_INVALID (which durably condemns "
      "a possibly-valid block as BLOCK_FAILED_VALID / CACHED_INVALID). Got "
          << static_cast<int>(r));
  BOOST_CHECK_MESSAGE(
      eng.reopened,
      "the sink must still RecoverCoinState() (Reopen the undefined in-memory state to its last checkpoint)");
  {
    specie::storage::TipPointer tip{};
    BOOST_CHECK_MESSAGE(!db.ReadTip(tip), "the poisoned connect wrote no durable tip");
  }

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(null_parent_disconnect_is_engine_poisoned_not_reject_invalid) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-nullparent-disconnect";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  AccumulatingState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.pprev = nullptr;

  Result r;
  {
    LOCK(::cs_main);
    r = sink.OnDisconnect(genesis);
  }
  BOOST_CHECK_MESSAGE(
      r == Result::ENGINE_POISONED,
      "a null-parent (genesis) disconnect is an impossible internal state -> ENGINE_POISONED (our-fault halt), "
      "never REJECT_INVALID (which, with no peer to attribute, would condemn a block for our own bug). Got "
          << static_cast<int>(r));

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(same_process_retry_after_coinstate_err_does_not_double_apply) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-coinstate-err-retry";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  AccumulatingState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(AccumulatingState::RootFor(0));
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(AccumulatingState::RootFor(1));

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);
  std::vector<uint8_t> effects(4, 0x00);
  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = effects;
    return specie::chainstate::PayloadOutcome::Ok;
  });

  eng.fail_checkpoint_once = true;
  sink.SetPendingPayload(key, cb_body, effects);
  const Result r1 = sink.OnConnect(blk1);
  BOOST_CHECK_MESSAGE(r1 == Result::ENGINE_POISONED,
                      "a Checkpoint fault is OUR fault -> ENGINE_POISONED (recover + FATAL halt), got "
                          << static_cast<int>(r1));
  BOOST_CHECK_MESSAGE(eng.reopened,
                      "the sink must RecoverCoinState() — Reopen the in-memory state to its last checkpoint");
  BOOST_CHECK_MESSAGE(eng.working == eng.committed,
                      "the in-memory level rolled back to the committed level (0), not left ahead at 1");
  BOOST_CHECK_MESSAGE((blk1.nStatus & BLOCK_HAVE_DATA) != 0,
                      "make_entry stamped HAVE_DATA at C1 BEFORE the fault — and the poison path leaves it set");
  BOOST_CHECK_MESSAGE(
      !(blk1.nStatus & BLOCK_FAILED_VALID),
      "a COINSTATE_ERR must NOT condemn the block — it may be perfectly valid; we just could not persist it");
  {
    specie::storage::TipPointer tip{};
    BOOST_CHECK_MESSAGE(!db.ReadTip(tip), "a failed checkpoint leaves no durable tip ahead of the coin state");
  }

  eng.reopened = false;
  sink.SetPendingPayload(key, cb_body, effects);
  const Result r2 = sink.OnConnect(blk1);
  BOOST_CHECK_MESSAGE(
      r2 == Result::COMMITTED,
      "the retry connects: Apply ran once onto the RECOVERED (checkpoint) state, so the computed root is "
      "RootFor(1) and matches the stateRoot. A double-apply (retry on an un-rolled-back level) would compute "
      "RootFor(2) and be REJECT_INVALID, never COMMITTED. Got "
          << static_cast<int>(r2));
  BOOST_CHECK_MESSAGE(
      eng.committed == 1,
      "exactly ONE block's worth of state is committed (level 1) — a double-apply would have committed 2");
  BOOST_CHECK_MESSAGE(eng.apply_count == 2,
                      "Apply ran exactly once per attempt (2 total) — never twice within a single connect");
  {
    specie::storage::TipPointer tip{};
    BOOST_REQUIRE_MESSAGE(db.ReadTip(tip), "the successful retry wrote the durable tip");
    BOOST_CHECK_EQUAL(tip.height, 1u);
    BOOST_CHECK(std::memcmp(tip.hash.data(), h1.begin(), 32) == 0);
    const auto want = AccumulatingState::RootFor(1);
    BOOST_CHECK(std::memcmp(tip.root.data(), want.data(), 48) == 0);
  }

  sfs::remove_all(tmp);
}
BOOST_AUTO_TEST_CASE(pending_cap_evicts_and_the_guard_skips_the_bodyless_candidate) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-pending-overflow";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  AccumulatingState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  auto keyOf = [](uint8_t b) {
    std::array<uint8_t, 32> k{};
    for (int i = 0; i < 32; ++i)
      k[i] = static_cast<uint8_t>(b + i);
    return k;
  };
  const std::vector<uint8_t> staged_body(8, 0xBB), fx(4, 0x00);

  for (int b = 1; b <= 65; ++b)
    sink.SetPendingPayload(keyOf(static_cast<uint8_t>(b)), staged_body, fx);

  uint256 h_evicted = PatU(1), h_retained = PatU(2);
  ::CBlockIndex ev;
  ev.phashBlock = &h_evicted;
  ev.nHeight = 7;
  ev.nStatus = 0;
  ::CBlockIndex rt;
  rt.phashBlock = &h_retained;
  rt.nHeight = 7;
  rt.nStatus = 0;

  BOOST_CHECK_MESSAGE(
      !sink.HasConnectableBody(ev),
      "the body-evicted candidate must be NOT connectable (pending gone, HAVE_DATA=0) — FindMostWork skips it");
  BOOST_CHECK_MESSAGE(sink.HasConnectableBody(rt), "a retained candidate keeps its pending body and stays connectable");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(classify_body_names_the_four_states_and_hasconnectablebody_is_isconnectable_of_it) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-classify-body";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  AccumulatingState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  auto keyOf = [](uint8_t b) {
    std::array<uint8_t, 32> k{};
    for (int i = 0; i < 32; ++i)
      k[i] = static_cast<uint8_t>(b + i);
    return k;
  };
  const std::vector<uint8_t> staged(8, 0xBB), fx(4, 0x00);
  using BR = specie::chainstate::BodyResolution;

  sink.SetPendingPayload(keyOf(2), staged, fx);
  uint256 hp = PatU(2);
  ::CBlockIndex pend;
  pend.phashBlock = &hp;
  pend.nHeight = 7;
  pend.nStatus = 0;
  pend.m_chain_tx_count = 1;
  BOOST_CHECK(sink.ClassifyBody(pend) == BR::Pending);

  uint256 hd = PatU(9);
  ::CBlockIndex dur;
  dur.phashBlock = &hd;
  dur.nHeight = 7;
  dur.nStatus = BLOCK_HAVE_DATA;
  dur.m_chain_tx_count = 1;
  BOOST_CHECK(sink.ClassifyBody(dur) == BR::Durable);

  uint256 hc = PatU(20);
  ::CBlockIndex cbl;
  cbl.phashBlock = &hc;
  cbl.nHeight = 7;
  cbl.nStatus = 0;
  cbl.nTx = 1;
  cbl.m_chain_tx_count = 1;
  BOOST_CHECK(sink.ClassifyBody(cbl) == BR::CountedBodyless);

  uint256 ha = PatU(30);
  ::CBlockIndex ab;
  ab.phashBlock = &ha;
  ab.nHeight = 7;
  ab.nStatus = 0;
  BOOST_CHECK(sink.ClassifyBody(ab) == BR::Absent);

  for (const ::CBlockIndex* ix : {&pend, &dur, &cbl, &ab})
    BOOST_CHECK_EQUAL(sink.HasConnectableBody(*ix), specie::chainstate::IsConnectable(sink.ClassifyBody(*ix)));
  BOOST_CHECK(sink.HasConnectableBody(pend) && sink.HasConnectableBody(dur));
  BOOST_CHECK(!sink.HasConnectableBody(cbl) && !sink.HasConnectableBody(ab));

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(counted_bodyless_reaching_onconnect_parks_not_condemns) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-counted-bodyless-onconnect";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  AccumulatingState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);
  using Result = specie::chainstate::IStateCommitSink::Result;
  sink.SetPayloadReconstructor([](const ::CBlockIndex&, std::vector<uint8_t>&, std::vector<uint8_t>&) {
    return specie::chainstate::PayloadOutcome::Unavailable;
  });

  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.nStatus = 0;
  blk1.m_chain_tx_count = 1;
  specie::ledger::Word nonzero{};
  for (size_t i = 0; i < nonzero.size(); ++i)
    nonzero[i] = static_cast<uint8_t>(0x40 + i);
  blk1.stateRoot = U384(nonzero);

  const Result r = sink.OnConnect(blk1);
  BOOST_CHECK_MESSAGE(
      r == Result::BODY_MISMATCH,
      "a CountedBodyless block reaching OnConnect must PARK (BODY_MISMATCH), never commit the empty default "
      "and STATE_MISMATCH-condemn a PoW-valid block. Got "
          << static_cast<int>(r));

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(connect_time_signature_gate_rejects_a_corrupted_signature) {
  specie::tx::Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS,
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture); the loader opens it "
                        "RELATIVELY, so a wrong working directory fails here too -- this case cannot be skipped: "
                        "the connect-time signature gate is the independent check, and skipping it silently "
                        "reports success for a gate that never ran");

  auto bad = sigs[0];
  bad[bad.size() / 2] ^= 0xff;
  auto mech = specie::testfix::BuildMechanicsTxs(owner);
  mech.t1.inputs[0].sig = bad;
  specie::tx::BlockBody bb;
  bb.coinbase.push_back({5000, owner});
  bb.txs.push_back(mech.t1);
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);

  const sfs::path tmp = sfs::temp_directory_path() / "specie-connect-sig-gate";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  AccumulatingState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);

  const std::vector<uint8_t> hash32(32, 0x11), root48(48, 0x00), effects4(4, 0x00), sig_material;
  const specie::chainstate::BlockCommit::MakeIndexEntry noop = [](const FlatFilePos&) {
    return std::vector<uint8_t>{};
  };

  const auto r = commit.Connect(1, 0, hash32, root48, root48, root48, noop, body, effects4, sig_material, nullptr);
  BOOST_CHECK_MESSAGE(
      r == specie::chainstate::CommitResult::SIGNATURE_FAIL,
      "the connect-time signature gate must reject a block with a corrupted tx signature (SIGNATURE_FAIL) — "
      "it is the independent gate, not merely a backstop behind the receipt-time check. Got "
          << static_cast<int>(r));

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(value_fail_with_a_torn_coin_state_halts_instead_of_condemning) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const auto o = RunValueFailWithConsistency(specie::ledger::ICoinState::Consistency::MapCountMismatch, "torn");
  BOOST_CHECK_MESSAGE(o.checked, "the sink must run the deep self-check before condemning on VALUE_FAIL");
  BOOST_CHECK_MESSAGE(
      o.r == Result::ENGINE_POISONED,
      "VALUE_FAIL WITH a torn local coin state is OUR corruption, not the block's — the sink must HALT "
      "(ENGINE_POISONED), NEVER durably condemn a possibly-valid block + ban honest peers (REJECT_INVALID), "
      "symmetric to STATE_MISMATCH. Got "
          << static_cast<int>(o.r));
}

BOOST_AUTO_TEST_CASE(value_fail_with_a_sound_coin_state_still_condemns_the_block) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const auto o = RunValueFailWithConsistency(specie::ledger::ICoinState::Consistency::Ok, "sound");
  BOOST_CHECK_MESSAGE(o.checked, "the sink runs the self-check to disambiguate (state verifies sound here)");
  BOOST_CHECK_MESSAGE(
      o.r == Result::REJECT_INVALID,
      "VALUE_FAIL with a PROVEN-SOUND coin state is the block genuinely lying — the sink must still condemn "
      "(REJECT_INVALID); the guard must not over-correct into halting on every invalid block. Got "
          << static_cast<int>(o.r));
}

BOOST_AUTO_TEST_CASE(state_mismatch_with_a_torn_coin_state_halts_instead_of_condemning) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const auto o = RunStateMismatchWithConsistency(specie::ledger::ICoinState::Consistency::MapCountMismatch, "torn");
  BOOST_CHECK_MESSAGE(o.checked, "the sink must run the deep self-check before condemning on STATE_MISMATCH");
  BOOST_CHECK_MESSAGE(
      o.r == Result::ENGINE_POISONED,
      "STATE_MISMATCH WITH a torn local coin state is OUR corruption, not the block's — the sink must HALT "
      "(ENGINE_POISONED), NEVER durably condemn a possibly-valid block + ban honest peers (REJECT_INVALID). "
      "Got "
          << static_cast<int>(o.r));
}

// spec: rule:join
BOOST_AUTO_TEST_CASE(state_mismatch_with_a_sound_coin_state_still_condemns_the_block) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const auto o = RunStateMismatchWithConsistency(specie::ledger::ICoinState::Consistency::Ok, "sound");
  BOOST_CHECK_MESSAGE(o.checked, "the sink runs the self-check to disambiguate (state verifies sound here)");
  BOOST_CHECK_MESSAGE(
      o.r == Result::REJECT_INVALID,
      "STATE_MISMATCH with a PROVEN-SOUND coin state is the block genuinely lying — the sink must still condemn "
      "(REJECT_INVALID); the guard must not over-correct into halting on every mismatch. Got "
          << static_cast<int>(o.r));
}

BOOST_AUTO_TEST_CASE(disconnect_revert_to_a_wrong_root_is_state_mismatch) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-disconnect-wrongroot";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  WrongRevertRootState eng;
  for (auto& b : eng.revert_root)
    b = 0x55;
  specie::chainstate::BlockCommit commit(bodies, db, eng);

  std::array<uint8_t, 32> hash{};
  hash.fill(0x10);
  std::array<uint8_t, 32> parent_hash{};
  parent_hash.fill(0x01);
  std::array<uint8_t, 48> parent_root{};
  parent_root.fill(0xAA);
  const std::vector<uint8_t> effects(4, 0x00), journal(8, 0x01);
  db.WriteJournal(1, hash, specie::ledger::CombineJournalRecord(effects, journal));

  const auto r = commit.Disconnect(1, hash, parent_hash, parent_root);
  BOOST_CHECK_MESSAGE(r == specie::chainstate::CommitResult::STATE_MISMATCH,
                      "a disconnect whose coin-state revert SUCCEEDS but yields a root != parent.stateRoot must be "
                      "STATE_MISMATCH (the reorg-path integrity belt), never silently committed. Got "
                          << static_cast<int>(r));

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(disconnect_state_mismatch_recovers_coin_state_before_the_halt) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-disconnect-statemismatch-recover";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  DirtyRevertState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(DirtyRevertState::RootFor(1));
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;

  std::array<uint8_t, 32> hk{};
  std::memcpy(hk.data(), h1.begin(), 32);
  const std::vector<uint8_t> effects(4, 0x00), journal(8, 0x01);
  db.WriteJournal(1, hk, specie::ledger::CombineJournalRecord(effects, journal));

  BOOST_REQUIRE_MESSAGE(eng.working == 1 && eng.committed == 1, "precondition: volatile == committed == 1");
  Result res;
  {
    LOCK(::cs_main);
    res = sink.OnDisconnect(blk1);
  }

  BOOST_CHECK_MESSAGE(res == Result::ENGINE_POISONED,
                      "a STATE_MISMATCH on disconnect is OUR fault -> ENGINE_POISONED (fatal halt), got "
                          << static_cast<int>(res));
  BOOST_CHECK_MESSAGE(
      eng.reopened,
      "the sink must RecoverCoinState() after a post-mutation STATE_MISMATCH — the dirty volatile revert must "
      "be rolled back before the halt, exactly like COINSTATE_ERR (this was the missing recovery call)");
  BOOST_CHECK_MESSAGE(
      eng.working == eng.committed && eng.working == 1,
      "Reopen restored the volatile level to the committed checkpoint (1); RevertPlaced had left it dirty at 0");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(islive_read_fault_reports_unavailable_not_absent) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-islive-readfault";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  ThrowingContainsState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const std::array<uint8_t, 48> c{};
  int live = -999;
  BOOST_CHECK_NO_THROW(live = sink.IsLive(c.data()));
  BOOST_CHECK_MESSAGE(
      live == -1,
      "a faulting confirmed-membership read must report -1 (coin state unavailable), NEVER 0 (absent) or an "
      "escaped exception — so mempool/RPC tell local unavailability from a genuinely absent coin. Got "
          << live);

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(throwing_consistency_check_is_engine_poisoned_and_does_not_latch) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  TwoAttempt o{};
  BOOST_CHECK_NO_THROW(o = RunTwoStateMismatchAttempts(true,
                                                       specie::ledger::ICoinState::Consistency::Ok,
                                                       false,
                                                       specie::ledger::ICoinState::Consistency::Ok,
                                                       "throw-then-sound"));
  BOOST_CHECK_MESSAGE(
      o.r1 == Result::ENGINE_POISONED,
      "a THROWING consistency check must become ENGINE_POISONED (OUR corruption; no exception escape, no "
      "condemnation). Got "
          << static_cast<int>(o.r1));
  BOOST_CHECK_MESSAGE(
      o.checks == 2,
      "the second attempt must RE-run the consistency check (the throwing first check must latch nothing) — "
      "expected 2 check calls, got "
          << o.checks);
  BOOST_CHECK_MESSAGE(o.r2 == Result::REJECT_INVALID,
                      "and with the re-checked state now sound, the second attempt genuinely condemns the lying block "
                      "(REJECT_INVALID). Got "
                          << static_cast<int>(o.r2));
}

BOOST_AUTO_TEST_CASE(non_ok_consistency_check_does_not_latch_success_for_a_later_condemn) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const auto o = RunTwoStateMismatchAttempts(false,
                                             specie::ledger::ICoinState::Consistency::MapCountMismatch,
                                             false,
                                             specie::ledger::ICoinState::Consistency::MapCountMismatch,
                                             "torn-then-torn");
  BOOST_CHECK_MESSAGE(o.r1 == Result::ENGINE_POISONED,
                      "a torn first check halts (ENGINE_POISONED). Got " << static_cast<int>(o.r1));
  BOOST_CHECK_MESSAGE(
      o.r2 == Result::ENGINE_POISONED,
      "a torn SECOND check must ALSO halt — the first non-Ok result must not have cached success, or a still-torn "
      "state would wrongly condemn an honest block (REJECT_INVALID). Got "
          << static_cast<int>(o.r2));
  BOOST_CHECK_MESSAGE(
      o.checks == 2,
      "and the second halt came from actually RE-running the check (not a cached non-Ok) — expected 2 check "
      "calls, got "
          << o.checks);
}

BOOST_AUTO_TEST_CASE(on_connect_poisons_when_live_coin_state_diverges_from_parent_root) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-connect-parent-root-mismatch";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  ValueGateState eng;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  specie::ledger::Word wrong_parent{};
  wrong_parent.fill(0x55);
  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(wrong_parent);

  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(wrong_parent);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(cbb);
  const std::vector<uint8_t> effects(4, 0x00);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);
  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = effects;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, body, effects);

  const Result r = sink.OnConnect(blk1);
  BOOST_CHECK_MESSAGE(
      r == Result::ENGINE_POISONED,
      "live coin-state root diverging from pprev->stateRoot must halt (ENGINE_POISONED), never connect or condemn");
  BOOST_CHECK(!eng.checked);

  sfs::remove_all(tmp);
}

#ifdef SPECIE_TEST_SEAMS
BOOST_AUTO_TEST_CASE(apply_placed_bad_alloc_poisons_engine_and_returns_coinstate_err) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-coinstate-bad-alloc";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  const specie::ledger::Word root_before = eng.Root();
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x21);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(rgen);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  const std::vector<uint8_t> effects(4, 0x00);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = effects;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, cb_body, effects);

  eng.TestFailNextApplyWithBadAlloc(true);
  const Result r = sink.OnConnect(blk1);
  BOOST_CHECK_MESSAGE(r == Result::ENGINE_POISONED,
                      "std::bad_alloc inside CoinState::ApplyPlaced must poison and return ENGINE_POISONED (not "
                      "REJECT_INVALID or escaping exception); got "
                          << static_cast<int>(r));
  BOOST_CHECK_MESSAGE(eng.Root() == root_before,
                      "after sink RecoverCoinState() (Reopen), live coin state must match the prior checkpoint root");

  sfs::remove_all(tmp);
}
#endif

BOOST_AUTO_TEST_CASE(sound_check_is_not_memoized_across_later_tear_and_fires_torn_handler) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  // First condemn sees Ok; second condemn sees BadNodeHash (store tore later in the process
  // lifetime). Must re-run CheckConsistency(true) instead of relying on stale memoization.
  const auto o = RunTwoStateMismatchAttempts(false,
                                             specie::ledger::ICoinState::Consistency::Ok,
                                             false,
                                             specie::ledger::ICoinState::Consistency::BadNodeHash,
                                             "ok-then-torn");
  BOOST_CHECK_MESSAGE(o.r1 == Result::REJECT_INVALID,
                      "first attempt with sound state condemns lying block; got " << static_cast<int>(o.r1));
  BOOST_CHECK_MESSAGE(o.r2 == Result::ENGINE_POISONED,
                      "second attempt after a later tear must poison instead of trusting a memoized Ok; got "
                          << static_cast<int>(o.r2));
  BOOST_CHECK_EQUAL(o.checks, 2);

  // Verify SetTornHandler fires on a detected tear and persists the durable marker into BlockDB.
  const sfs::path tmp = sfs::temp_directory_path() / "specie-torn-handler-persist";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);
  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  ValueGateState eng;
  eng.consistency = specie::ledger::ICoinState::Consistency::BadNodeHash;
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);
  std::string recorded;
  sink.SetTornHandler([&](const std::string& reason) {
    recorded = reason;
    (void)db.WriteCoinStateTorn(reason);
  });

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  specie::ledger::Word nonzero{};
  nonzero.fill(0x41);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x11);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(nonzero);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(cbb);
  const std::vector<uint8_t> effects(4, 0x00);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);
  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = effects;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, body, effects);

  BOOST_CHECK(sink.OnConnect(blk1) == Result::ENGINE_POISONED);
  BOOST_CHECK(!recorded.empty());
  BOOST_CHECK(db.HasCoinStateTorn());
  std::string stored;
  BOOST_CHECK(db.ReadCoinStateTorn(stored));
  BOOST_CHECK_EQUAL(stored, recorded);
  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_SUITE_END()
