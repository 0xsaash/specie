// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the typed payload outcome (Ok, Unavailable, Mismatch, LocalIoFault) of body loading.
// Layer 1 checks CombinePayloadOutcome, the table that merges a pending outcome with the outcome of
// a later reconstruction. Only LocalIoFault is sticky; a successful reconstruction otherwise wins
// over a pending Mismatch or Unavailable.
// Layer 2 checks that GetPayload records the combined outcome alongside the legacy booleans without
// changing behavior: a pending Mismatch followed by a good fallback yields Ok, while a pending
// LocalIoFault stays LocalIoFault even when the fallback body is good.

#include <chainstate/payload_outcome.h>

#include <chainstate/coin_state_commit_sink_graft.hpp>
#include <chainstate/block_commit.hpp>
#include <chainstate/body_store.hpp>
#include <ledger/coin_state.hpp>
#include <storage/block_db.hpp>
#include <tx/transaction.hpp>
#include <consensus/genesis_roots.h>
#include <chain.h>
#include <sync.h>
#include <kernel/cs_main.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <vector>

using specie::chainstate::PayloadOutcome;
using specie::chainstate::CombinePayloadOutcome;

BOOST_AUTO_TEST_SUITE(payload_outcome)

BOOST_AUTO_TEST_CASE(combine_table_only_localiofault_is_sticky) {
  using PO = PayloadOutcome;
  for (PO other : {PO::Ok, PO::Unavailable, PO::Mismatch, PO::LocalIoFault}) {
    BOOST_CHECK(CombinePayloadOutcome(PO::LocalIoFault, other) == PO::LocalIoFault);
    BOOST_CHECK(CombinePayloadOutcome(other, PO::LocalIoFault) == PO::LocalIoFault);
  }
  BOOST_CHECK(CombinePayloadOutcome(PO::Mismatch, PO::Ok) == PO::Ok);
  BOOST_CHECK(CombinePayloadOutcome(PO::Unavailable, PO::Ok) == PO::Ok);
  BOOST_CHECK(CombinePayloadOutcome(PO::Mismatch, PO::Unavailable) == PO::Mismatch);
  BOOST_CHECK(CombinePayloadOutcome(PO::Unavailable, PO::Mismatch) == PO::Mismatch);
  BOOST_CHECK(CombinePayloadOutcome(PO::Mismatch, PO::Mismatch) == PO::Mismatch);
  BOOST_CHECK(CombinePayloadOutcome(PO::Unavailable, PO::Unavailable) == PO::Unavailable);
  BOOST_CHECK(CombinePayloadOutcome(PO::Ok, PO::Ok) == PO::Ok);
  BOOST_CHECK(CombinePayloadOutcome(PO::Ok, PO::Unavailable) == PO::Unavailable);
  BOOST_CHECK(CombinePayloadOutcome(PO::Ok, PO::Mismatch) == PO::Mismatch);
}

namespace {
namespace sfs = std::filesystem;
using Result = specie::chainstate::IStateCommitSink::Result;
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
std::vector<uint8_t> Unhex(const std::string& s) {
  auto v = [](char c) -> uint8_t {
    if (c >= '0' && c <= '9')
      return c - '0';
    if (c >= 'a' && c <= 'f')
      return c - 'a' + 10;
    return c - 'A' + 10;
  };
  std::vector<uint8_t> out;
  for (size_t i = 0; i + 1 < s.size(); i += 2)
    out.push_back((v(s[i]) << 4) | v(s[i + 1]));
  return out;
}

struct DriveResult {
  PayloadOutcome recorded;
  Result result;
  bool coin_state_unchanged;
  bool coin_checkpoint_unchanged;
  bool durable_tip_unchanged;
};

bool SameTip(const specie::storage::BlockDB& db, bool present_before, const specie::storage::TipPointer& before) {
  specie::storage::TipPointer after{};
  const bool present_after = db.ReadTip(after);
  if (present_before != present_after)
    return false;
  if (!present_before)
    return true;
  return before.height == after.height && before.hash == after.hash && before.root == after.root;
}

DriveResult Drive(PayloadOutcome pending_result,
                  bool stage_pending,
                  PayloadOutcome reconstruct_result,
                  bool wire_reconstruct) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-payload-outcome";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> fx1 = Unhex(
      "010000000096206f51aa263626a98a82597ea80b4ae3491355f8cc8a2f66253745feec4c38bd1e3e6025179b54374bbc4cb2baec7d");
  specie::ledger::Word root1{};
  {
    auto b = Unhex("c7013824a055233c67e0c95ceab63446ef98dc3b2b98f309489b0c6ae128ea17b45c4d60e9dd4e18294ef031e425457a");
    std::memcpy(root1.data(), b.data(), 48);
  }
  const std::vector<uint8_t> ok_effects = fx1;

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
  blk1.nStatus = 0;
  blk1.stateRoot = U384(root1);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  cbb.matured_slots = {0};
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);

  if (stage_pending) {
    std::array<uint8_t, 32> key{};
    std::memcpy(key.data(), h1.begin(), 32);
    sink.SetPendingPayload(key, cb_body, ok_effects);
    sink.SetPendingVerifier([pending_result, ok_effects](const ::CBlockIndex&,
                                                         const std::vector<uint8_t>&,
                                                         std::vector<uint8_t>& fx) -> PayloadOutcome {
      if (pending_result == PayloadOutcome::Ok)
        fx = ok_effects;
      return pending_result;
    });
  }
  if (wire_reconstruct) {
    sink.SetPayloadReconstructor([reconstruct_result, cb_body, ok_effects](const ::CBlockIndex&,
                                                                           std::vector<uint8_t>& b,
                                                                           std::vector<uint8_t>& fx) -> PayloadOutcome {
      if (reconstruct_result == PayloadOutcome::Ok) {
        b = cb_body;
        fx = ok_effects;
      }
      return reconstruct_result;
    });
  }

  const specie::ledger::Word root_before = eng.Root();
  const specie::ledger::Word checkpoint_before = eng.PersistedRoot();
  specie::storage::TipPointer tip_before{};
  const bool tip_present_before = db.ReadTip(tip_before);
  const Result r = sink.OnConnect(blk1);
  const DriveResult out{sink.LastPayloadOutcome(),
                        r,
                        eng.Root() == root_before,
                        eng.PersistedRoot() == checkpoint_before,
                        SameTip(db, tip_present_before, tip_before)};
  sfs::remove_all(tmp);
  return out;
}
}

BOOST_AUTO_TEST_CASE(pending_mismatch_then_successful_fallback_records_ok_and_commits) {
  const auto d = Drive(PayloadOutcome::Mismatch, true, PayloadOutcome::Ok, true);
  BOOST_CHECK(d.recorded == PayloadOutcome::Ok);
  BOOST_CHECK_MESSAGE(d.result == Result::COMMITTED, "a successful fallback COMMITs (legacy behavior, exact)");
}

BOOST_AUTO_TEST_CASE(pending_local_fault_then_successful_fallback_halts_engine_poisoned) {
  const auto d = Drive(PayloadOutcome::LocalIoFault, true, PayloadOutcome::Ok, true);
  BOOST_CHECK(d.recorded == PayloadOutcome::LocalIoFault);
  BOOST_CHECK_MESSAGE(
      d.result == Result::ENGINE_POISONED,
      "a LocalIoFault is OUR disk -> halt (ENGINE_POISONED), not commit; the successful fallback does not mask it");
  BOOST_CHECK_MESSAGE(d.coin_state_unchanged, "ENGINE_POISONED is returned BEFORE any in-memory coin-state apply");
  BOOST_CHECK_MESSAGE(d.coin_checkpoint_unchanged, "no coin-state checkpoint advance on the halt path");
  BOOST_CHECK_MESSAGE(d.durable_tip_unchanged, "BlockDB durable tip is untouched (stays absent in the fresh store)");
}

BOOST_AUTO_TEST_CASE(pending_ok_records_ok_and_commits) {
  const auto d = Drive(PayloadOutcome::Ok, true, PayloadOutcome::Mismatch, true);
  BOOST_CHECK(d.recorded == PayloadOutcome::Ok);
  BOOST_CHECK(d.result == Result::COMMITTED);
}

BOOST_AUTO_TEST_CASE(no_pending_reconstruct_mismatch_records_mismatch_and_parks) {
  const auto d = Drive(PayloadOutcome::Unavailable, false, PayloadOutcome::Mismatch, true);
  BOOST_CHECK(d.recorded == PayloadOutcome::Mismatch);
  BOOST_CHECK_MESSAGE(
      d.result == Result::BODY_MISMATCH,
      "a present reconstructor returning non-Ok parks (BODY_MISMATCH) — unchanged by the new classification");
}

BOOST_AUTO_TEST_CASE(no_pending_reconstruct_unavailable_records_unavailable_and_parks) {
  const auto d = Drive(PayloadOutcome::Unavailable, false, PayloadOutcome::Unavailable, true);
  BOOST_CHECK(d.recorded == PayloadOutcome::Unavailable);
  BOOST_CHECK_MESSAGE(
      d.result == Result::BODY_MISMATCH,
      "a present reconstructor reporting Unavailable parks (BODY_MISMATCH) — the CountedBodyless case, exact");
}

BOOST_AUTO_TEST_CASE(a_prior_localiofault_does_not_leak_into_the_next_call) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-payload-outcome-leak";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> fx1 = Unhex(
      "010000000096206f51aa263626a98a82597ea80b4ae3491355f8cc8a2f66253745feec4c38bd1e3e6025179b54374bbc4cb2baec7d");
  specie::ledger::Word root1{};
  {
    auto b = Unhex("057af7486122ab74f00e4c7c4d69382ff0f1af0bce8503479f803b1bba29fa48d88ae0005f8c5752865eba7aa3fe0c2f");
    std::memcpy(root1.data(), b.data(), 48);
  }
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
  blk1.nStatus = 0;
  blk1.stateRoot = U384(root1);
  ::CBlockIndex blk2;
  uint256 h2 = PatU(0x30);
  blk2.phashBlock = &h2;
  blk2.pprev = &genesis;
  blk2.nHeight = 1;
  blk2.nStatus = 0;
  blk2.stateRoot = U384(root1);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);

  sink.SetPendingVerifier(
      [&](const ::CBlockIndex& idx, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) -> PayloadOutcome {
        if (idx.GetBlockHash() == h1)
          return PayloadOutcome::LocalIoFault;
        fx = fx1;
        return PayloadOutcome::Ok;
      });
  sink.SetPayloadReconstructor(
      [&](const ::CBlockIndex&, std::vector<uint8_t>& b, std::vector<uint8_t>& fx) -> PayloadOutcome {
        b = cb_body;
        fx = fx1;
        return PayloadOutcome::Ok;
      });

  std::array<uint8_t, 32> key1{};
  std::memcpy(key1.data(), h1.begin(), 32);
  sink.SetPendingPayload(key1, cb_body, fx1);
  BOOST_REQUIRE(sink.OnConnect(blk1) == Result::ENGINE_POISONED);
  BOOST_REQUIRE(sink.LastPayloadOutcome() == PayloadOutcome::LocalIoFault);

  std::array<uint8_t, 32> key2{};
  std::memcpy(key2.data(), h2.begin(), 32);
  sink.SetPendingPayload(key2, cb_body, fx1);
  (void)sink.OnConnect(blk2);
  BOOST_CHECK_MESSAGE(sink.LastPayloadOutcome() == PayloadOutcome::Ok,
                      "the prior LocalIoFault must NOT leak — GetPayload resets the recorded outcome at every entry");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_SUITE_END()
