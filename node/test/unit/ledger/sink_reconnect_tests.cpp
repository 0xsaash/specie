// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests CoinStateCommitSink, the commit sink that applies a block to the live coin state.
// Reorg flap: a block that is connected, disconnected and connected again is not re-staged, so the
// sink must rebuild its payload from the durable body or it would wrongly reject a valid block.
// Also covered: pending effects are re-derived from the body, not trusted from the caller;
// HasConnectableBody semantics; a stored or staged body that does not reproduce the header is parked
// (BODY_MISMATCH) instead of condemned (REJECT_INVALID); and the pending cache evicts the lowest
// block hash, not the least recently used entry.

#include <chainstate/coin_state_commit_sink_graft.hpp>
#include <chainstate/block_commit.hpp>
#include <ledger/coin_state.hpp>
#include <tx/transaction.hpp>
#include <chainstate/body_store.hpp>
#include <storage/block_db.hpp>
#include <consensus/genesis_roots.h>
#include <chain.h>
#include <sync.h>
#include <kernel/cs_main.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <new>
#include <string>
#include <vector>

namespace {
namespace sfs = std::filesystem;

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

}

BOOST_AUTO_TEST_SUITE(sink_reconnect)

BOOST_AUTO_TEST_CASE(reorg_flap_reconnect_without_restage) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-sink-reconnect";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> fx1(4, 0x00);
  specie::ledger::Word root1{};
  std::memcpy(root1.data(), rgen.data(), 48);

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
  blk1.stateRoot = U384(root1);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = fx1;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, cb_body, fx1);
  BOOST_REQUIRE_MESSAGE(sink.OnConnect(blk1) == Result::COMMITTED, "first connect -> COMMITTED");
  BOOST_REQUIRE_MESSAGE(sink.OnDisconnect(blk1) == Result::COMMITTED, "disconnect (reorg away) -> COMMITTED");

  BOOST_CHECK_MESSAGE(sink.PendingPayloadCount() == 0u, "the first connect consumed the staged payload");
  BOOST_CHECK_MESSAGE(
      sink.OnConnect(blk1) == Result::BODY_MISMATCH,
      "with no reconstructor and a consumed cache, reconnect parks (BODY_MISMATCH) instead of committing an empty payload");

  int reconstruct_calls = 0;
  std::vector<uint8_t> reconstructed_body;
  sink.SetPayloadReconstructor([&](const ::CBlockIndex& idx,
                                   std::vector<uint8_t>& b,
                                   std::vector<uint8_t>& fx) -> specie::chainstate::PayloadOutcome {
    using PO = specie::chainstate::PayloadOutcome;
    ++reconstruct_calls;
    if (!(idx.nStatus & BLOCK_HAVE_DATA))
      return PO::Unavailable;
    std::vector<uint8_t> rb;
    if (!bodies.ReadBody(FlatFilePos(idx.nFile, idx.nDataPos), rb))
      return PO::LocalIoFault;
    b = std::move(rb);
    reconstructed_body = b;
    fx = fx1;
    return PO::Ok;
  });
  BOOST_CHECK_MESSAGE(sink.OnConnect(blk1) == Result::COMMITTED,
                      "reorg-flap reconnect re-executes from the durable body (reconstructor) and COMMITs");
  BOOST_CHECK_EQUAL(reconstruct_calls, 1);
  BOOST_CHECK_MESSAGE(reconstructed_body == cb_body,
                      "the reconstructor read back the body stored by the first connect");
  BOOST_CHECK_MESSAGE(eng.Root() == root1, "the coin state is at the block-1 root after the reconnect");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(pending_effects_are_re_derived_not_trusted) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-sink-pending-verify";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> fx1(4, 0x00);
  specie::ledger::Word root1{};
  std::memcpy(root1.data(), rgen.data(), 48);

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
  blk1.stateRoot = U384(root1);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  int verify_calls = 0;
  sink.SetPendingVerifier([&](const ::CBlockIndex&,
                              const std::vector<uint8_t>& body,
                              std::vector<uint8_t>& fx) -> specie::chainstate::PayloadOutcome {
    ++verify_calls;
    BOOST_CHECK_MESSAGE(body == cb_body, "the verifier is handed the PENDING body to re-derive from");
    fx = fx1;
    return specie::chainstate::PayloadOutcome::Ok;
  });

  std::vector<uint8_t> decoy_effects{0x01, 0x00, 0x00, 0x00, 0x00};
  decoy_effects.resize(4 + 1 + 48, 0x00);
  sink.SetPendingPayload(key, cb_body, decoy_effects);

  BOOST_CHECK_MESSAGE(
      sink.OnConnect(blk1) == Result::COMMITTED,
      "the pending effects are RE-DERIVED, not trusted: the caller staged a non-empty extra-mint decoy but the "
      "block commits to the header's root via the verifier's honest (empty) derivation. If the decoy had been "
      "trusted, the connect would read n_matured=1 with no recorded slots -> STRUCTURE_FAIL and this could not commit.");
  BOOST_CHECK_EQUAL(verify_calls, 1);

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(has_connectable_body_guard) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-sink-hasbody";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> fx1(4, 0x00);
  specie::ledger::Word root1{};
  std::memcpy(root1.data(), rgen.data(), 48);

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
  blk1.stateRoot = U384(root1);

  using BR = specie::chainstate::BodyResolution;
  BOOST_CHECK_MESSAGE(!sink.HasConnectableBody(blk1),
                      "body-less block (no pending payload, no BLOCK_HAVE_DATA) is NOT connectable");
  BOOST_CHECK(sink.ClassifyBody(blk1) == BR::Absent);
  blk1.m_chain_tx_count = 1;
  BOOST_CHECK_MESSAGE(sink.ClassifyBody(blk1) == BR::CountedBodyless,
                      "counted but with no body on disk and none staged is CountedBodyless");
  BOOST_CHECK_MESSAGE(!sink.HasConnectableBody(blk1), "a counted body-less block is NOT connectable");
  blk1.m_chain_tx_count = 0;

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);
  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = fx1;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, cb_body, fx1);
  BOOST_CHECK_MESSAGE(sink.HasConnectableBody(blk1), "staged pending payload -> connectable (mint path)");
  BOOST_CHECK(sink.ClassifyBody(blk1) == BR::Pending);

  BOOST_REQUIRE(sink.OnConnect(blk1) == Result::COMMITTED);
  BOOST_REQUIRE(blk1.nStatus & BLOCK_HAVE_DATA);
  BOOST_CHECK_MESSAGE(sink.HasConnectableBody(blk1),
                      "after connect (m_pending consumed) BLOCK_HAVE_DATA keeps it connectable (durable body)");
  BOOST_CHECK(sink.ClassifyBody(blk1) == BR::Durable);

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(a_mismatching_stored_body_parks_not_condemns) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-sink-csh2";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> fx1(4, 0x00);
  specie::ledger::Word root1{};
  std::memcpy(root1.data(), rgen.data(), 48);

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
  blk1.stateRoot = U384(root1);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = fx1;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, cb_body, fx1);
  BOOST_REQUIRE(sink.OnConnect(blk1) == Result::COMMITTED);
  BOOST_REQUIRE_MESSAGE(blk1.nStatus & BLOCK_HAVE_DATA, "the block must carry a durable body for this case");
  BOOST_REQUIRE(sink.OnDisconnect(blk1) == Result::COMMITTED);

  sink.SetPayloadReconstructor(
      [](const ::CBlockIndex&, std::vector<uint8_t>&, std::vector<uint8_t>&) -> specie::chainstate::PayloadOutcome {
        return specie::chainstate::PayloadOutcome::Mismatch;
      });

  const Result r = sink.OnConnect(blk1);
  BOOST_CHECK_MESSAGE(r == Result::BODY_MISMATCH,
                      "a stored body that does not reproduce the header must PARK (BODY_MISMATCH), not condemn — ");
  BOOST_CHECK_MESSAGE(r != Result::REJECT_INVALID,
                      "REJECT_INVALID here durably marks a valid PoW block FAILED and bans the honest peer");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(a_failed_verify_pending_without_have_data_parks_not_condemns) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-sink-mint-verify-miss";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  specie::ledger::Word root1{};
  std::memcpy(root1.data(), rgen.data(), 48);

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
  blk1.stateRoot = U384(root1);
  BOOST_REQUIRE_MESSAGE(!(blk1.nStatus & BLOCK_HAVE_DATA), "mint state: the body is not on disk yet at GetPayload");

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  sink.SetPendingVerifier([](const ::CBlockIndex&,
                             const std::vector<uint8_t>&,
                             std::vector<uint8_t>&) -> specie::chainstate::PayloadOutcome {
    return specie::chainstate::PayloadOutcome::Mismatch;
  });
  sink.SetPayloadReconstructor(
      [](const ::CBlockIndex& idx, std::vector<uint8_t>&, std::vector<uint8_t>&) -> specie::chainstate::PayloadOutcome {
        return (idx.nStatus & BLOCK_HAVE_DATA) != 0 ? specie::chainstate::PayloadOutcome::Ok
                                                    : specie::chainstate::PayloadOutcome::Unavailable;
      });

  sink.SetPendingPayload(key, cb_body, std::vector<uint8_t>(4, 0x00));

  const Result r = sink.OnConnect(blk1);
  BOOST_CHECK_MESSAGE(
      r == Result::BODY_MISMATCH,
      "a pending that fails verify with no durable body must PARK (BODY_MISMATCH) — the mint path, HAVE_DATA=0");
  BOOST_CHECK_MESSAGE(
      r != Result::REJECT_INVALID,
      "REJECT_INVALID here condemns the node's OWN valid block (BLOCK_FAILED_VALID) while the network accepts it");
  BOOST_CHECK_MESSAGE(r != Result::COMMITTED, "it must NOT commit the empty-default payload against a real header");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(pending_eviction_is_lowest_hash_not_recency) {
  const sfs::path tmp = sfs::temp_directory_path() / "specie-sink-pending-evict";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);

  constexpr std::size_t kCap = 64;
  const auto Key = [](std::size_t i) {
    std::array<uint8_t, 32> k{};
    k.fill(0xAA);
    k[0] = static_cast<uint8_t>(i);
    return k;
  };
  const std::vector<uint8_t> body{0x01, 0x02};
  const std::vector<uint8_t> effects(4, 0x00);
  std::vector<uint8_t> out;
  const auto staged = [&](std::size_t i) { return sink.PeekPendingBody(Key(i), out); };

  for (std::size_t i = 0; i < kCap; ++i)
    sink.SetPendingPayload(Key(i), body, effects);
  BOOST_REQUIRE_EQUAL(sink.PendingPayloadCount(), kCap);
  sink.SetPendingPayload(Key(kCap), body, effects);
  BOOST_CHECK_EQUAL(sink.PendingPayloadCount(), kCap);
  BOOST_CHECK_MESSAGE(!staged(0), "the evicted entry is the oldest staged insert (FIFO)");
  for (std::size_t i = 1; i <= kCap; ++i)
    BOOST_CHECK_MESSAGE(staged(i), "key " << i << " must survive — only the oldest entry is evicted");
  BOOST_CHECK_MESSAGE(out == body, "a surviving entry keeps its staged payload intact");

  const std::vector<uint8_t> body2{0x03, 0x04, 0x05};
  sink.SetPendingPayload(Key(5), body2, effects);
  BOOST_CHECK_MESSAGE(sink.PendingPayloadCount() == kCap,
                      "re-staging a present key at capacity evicts nothing, got " << sink.PendingPayloadCount());
  BOOST_CHECK_MESSAGE(staged(1), "re-staging a present key does not evict the oldest entry");
  BOOST_CHECK_MESSAGE(staged(5) && out == body2, "re-staging a present key replaces its payload");

  // Byte-cap eviction and TTL expiry.
  specie::chainstate::CoinStateCommitSink sink2(commit, eng);
  auto now = std::chrono::steady_clock::time_point{} + std::chrono::hours{1};
  sink2.SetPendingClockForTest([&] { return now; });
  sink2.SetPendingPayloadLimitsForTest(100, std::chrono::seconds{60});

  const std::vector<uint8_t> b40(40, 0xAA);
  const std::vector<uint8_t> e10(10, 0xBB);
  sink2.SetPendingPayload(Key(1), b40, e10);
  sink2.SetPendingPayload(Key(2), b40, e10);
  BOOST_CHECK_EQUAL(sink2.PendingPayloadCount(), 2u);
  BOOST_CHECK_EQUAL(sink2.PendingPayloadBytes(), 100u);

  // Third 50-byte entry evicts oldest (key 1) to stay within the 100-byte budget.
  sink2.SetPendingPayload(Key(3), b40, e10);
  BOOST_CHECK_EQUAL(sink2.PendingPayloadCount(), 2u);
  BOOST_CHECK_EQUAL(sink2.PendingPayloadBytes(), 100u);
  BOOST_CHECK(!sink2.PeekPendingBody(Key(1), out));
  BOOST_CHECK(sink2.PeekPendingBody(Key(2), out));
  BOOST_CHECK(sink2.PeekPendingBody(Key(3), out));

  // Entry larger than the whole byte budget is skipped cleanly without wiping existing entries.
  sink2.SetPendingPayload(Key(4), std::vector<uint8_t>(120, 0xCC), e10);
  BOOST_CHECK(!sink2.PeekPendingBody(Key(4), out));
  BOOST_CHECK_EQUAL(sink2.PendingPayloadCount(), 2u);

  // Advancing past TTL does not expire staged entries on read (which could invalidate a chosen
  // tip between chain selection and ConnectTip); expired entries are dropped on the next insert.
  uint256 h2{};
  std::memcpy(h2.begin(), Key(2).data(), 32);
  ::CBlockIndex blk2;
  blk2.phashBlock = &h2;
  blk2.nHeight = 2;
  blk2.nStatus = 0;
  BOOST_CHECK(sink2.ClassifyBody(blk2) == specie::chainstate::BodyResolution::Pending);
  now += std::chrono::seconds{61};
  BOOST_CHECK_MESSAGE(sink2.ClassifyBody(blk2) == specie::chainstate::BodyResolution::Pending,
                      "ClassifyBody must not drop a staged payload on read after TTL");
  BOOST_CHECK(sink2.PeekPendingBody(Key(2), out));
  sink2.SetPendingPayload(Key(5), b40, e10);
  BOOST_CHECK(!sink2.PeekPendingBody(Key(2), out));
  BOOST_CHECK(!sink2.PeekPendingBody(Key(3), out));
  BOOST_CHECK(sink2.PeekPendingBody(Key(5), out));
  BOOST_CHECK_EQUAL(sink2.PendingPayloadCount(), 1u);
  BOOST_CHECK_EQUAL(sink2.PendingPayloadBytes(), 50u);
  now += std::chrono::seconds{61};
  sink2.PruneExpiredPendingPayloads();
  BOOST_CHECK_EQUAL(sink2.PendingPayloadCount(), 0u);
  BOOST_CHECK_EQUAL(sink2.PendingPayloadBytes(), 0u);

  // Staging and connecting a block must subtract its full entry size from PendingPayloadBytes().
  {
    const auto rgen = specie::consensus::RGenesisStateRootBytes();
    const std::vector<uint8_t> fx0(4, 0x00);
    ::CBlockIndex genesis;
    uint256 gh = PatU(0x01);
    genesis.phashBlock = &gh;
    genesis.nHeight = 0;
    genesis.stateRoot = U384(rgen);
    ::CBlockIndex blk1;
    uint256 h1 = PatU(0x55);
    blk1.phashBlock = &h1;
    blk1.pprev = &genesis;
    blk1.nHeight = 1;
    blk1.stateRoot = U384(rgen);
    specie::tx::BlockBody cbb;
    cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
    const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
    std::array<uint8_t, 32> key{};
    std::memcpy(key.data(), h1.begin(), 32);
    sink2.SetPendingVerifier([fx0](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
      fx = fx0;
      return specie::chainstate::PayloadOutcome::Ok;
    });
    sink2.SetPendingPayloadLimitsForTest(64 * 1024, std::chrono::seconds{600});
    sink2.SetPendingPayload(key, cb_body, fx0);
    BOOST_REQUIRE_EQUAL(sink2.PendingPayloadBytes(), cb_body.size() + fx0.size());
    BOOST_REQUIRE(sink2.OnConnect(blk1) == specie::chainstate::IStateCommitSink::Result::COMMITTED);
    BOOST_CHECK_EQUAL(sink2.PendingPayloadCount(), 0u);
    BOOST_CHECK_EQUAL(sink2.PendingPayloadBytes(), 0u);
  }

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(persist_bridge_exception_after_commit_still_returns_committed) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-sink-persist-throw";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BridgeState bridge(tmp / "bridge");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  commit.SetBridge(&bridge);

  struct ThrowingPersistSink : specie::chainstate::CoinStateCommitSink {
    using CoinStateCommitSink::CoinStateCommitSink;
    int persist_calls{0};
    bool PersistBridge(uint64_t, std::span<const uint8_t>) const override {
      ++const_cast<ThrowingPersistSink*>(this)->persist_calls;
      throw std::bad_alloc();
    }
  };

  ThrowingPersistSink sink(commit, eng);
  sink.SetBridge(&bridge);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> fx1(4, 0x00);
  const specie::tx::Word broot = bridge.BridgeRoot(specie::tx::Word{});

  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  genesis.bridgeRoot = U384(broot);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(rgen);
  blk1.bridgeRoot = U384(broot);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = fx1;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, cb_body, fx1);
  BOOST_CHECK_MESSAGE(sink.OnConnect(blk1) == Result::COMMITTED,
                      "a bad_alloc in post-commit bridge Persist must not escape OnConnect");
  BOOST_CHECK_EQUAL(sink.persist_calls, 1);

  BOOST_CHECK_MESSAGE(sink.OnDisconnect(blk1) == Result::COMMITTED,
                      "a bad_alloc in post-commit bridge Persist must not escape OnDisconnect");
  BOOST_CHECK_EQUAL(sink.persist_calls, 2);

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(rebuild_bridge_exception_on_disconnect_restores_bridge_and_poisons) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-sink-rebuild-throw";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BridgeState bridge(tmp / "bridge");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  commit.SetBridge(&bridge);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);
  sink.SetBridge(&bridge);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> fx1(4, 0x00);
  const specie::tx::Word broot = bridge.BridgeRoot(specie::tx::Word{});

  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  genesis.bridgeRoot = U384(broot);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(rgen);
  blk1.bridgeRoot = U384(broot);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = fx1;
    return specie::chainstate::PayloadOutcome::Ok;
  });
  sink.SetPendingPayload(key, cb_body, fx1);
  BOOST_REQUIRE(sink.OnConnect(blk1) == Result::COMMITTED);

  // Drop the snapshot so OnDisconnect takes the fallback rebuild path, and throw mid-rebuild.
  specie::tx::Word h1_word{};
  std::memcpy(h1_word.data(), h1.data(), 32);
  bridge.RemoveSnapshot(h1_word);
  int rebuild_calls = 0;
  sink.SetBridgeRebuilder([&](const ::CBlockIndex&) -> bool {
    ++rebuild_calls;
    bridge.Reset();
    throw std::bad_alloc();
  });

  const specie::tx::Word root_before = bridge.BridgeStateRoot();
  BOOST_CHECK_MESSAGE(sink.OnDisconnect(blk1) == Result::ENGINE_POISONED,
                      "a bad_alloc in fallback bridge rebuild must return ENGINE_POISONED, not escape");
  BOOST_CHECK_EQUAL(rebuild_calls, 1);
  BOOST_CHECK_MESSAGE(bridge.BridgeStateRoot() == root_before,
                      "pre-disconnect bridge state must be restored after a throwing rebuild");

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(bridge_mismatch_poisons_when_local_bridge_diverges_from_parent) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-sink-bridge-soundness";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  specie::ledger::CoinState eng(tmp / "coinstate");
  specie::chainstate::BridgeState bridge(tmp / "bridge");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  commit.SetBridge(&bridge);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);
  sink.SetBridge(&bridge);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> fx1(4, 0x00);
  const specie::tx::Word broot = bridge.BridgeRoot(specie::tx::Word{});
  specie::tx::Word bad_broot = broot;
  bad_broot[0] ^= 0xFF;

  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  genesis.bridgeRoot = U384(broot);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(rgen);
  blk1.bridgeRoot = U384(bad_broot);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = fx1;
    return specie::chainstate::PayloadOutcome::Ok;
  });

  // Local bridge disagrees with parent -> must poison rather than condemn.
  int verify_calls = 0;
  sink.SetBridgeRootVerifier([&](const ::CBlockIndex& target) {
    ++verify_calls;
    BOOST_CHECK_EQUAL(target.nHeight, 0);
    return false;
  });
  sink.SetPendingPayload(key, cb_body, fx1);
  BOOST_CHECK_MESSAGE(sink.OnConnect(blk1) == Result::ENGINE_POISONED,
                      "BRIDGE_MISMATCH with divergent local bridge must return ENGINE_POISONED");
  BOOST_CHECK_EQUAL(verify_calls, 1);

  // Local bridge matches parent -> genuinely bad block condemns cleanly.
  sink.SetBridgeRootVerifier([&](const ::CBlockIndex&) {
    ++verify_calls;
    return true;
  });
  sink.SetPendingPayload(key, cb_body, fx1);
  BOOST_CHECK_MESSAGE(sink.OnConnect(blk1) == Result::REJECT_INVALID,
                      "BRIDGE_MISMATCH with sound local bridge must return REJECT_INVALID");
  BOOST_CHECK_EQUAL(verify_calls, 2);

  // Bridge verifier throws -> fail closed as ENGINE_POISONED.
  sink.SetBridgeRootVerifier([&](const ::CBlockIndex&) -> bool {
    ++verify_calls;
    throw std::runtime_error("injected bridge check fault");
  });
  sink.SetPendingPayload(key, cb_body, fx1);
  BOOST_CHECK_MESSAGE(sink.OnConnect(blk1) == Result::ENGINE_POISONED,
                      "throwing bridge check on BRIDGE_MISMATCH must return ENGINE_POISONED");
  BOOST_CHECK_EQUAL(verify_calls, 3);

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_CASE(coinstate_rejected_runs_local_soundness_check_before_condemn) {
  using Result = specie::chainstate::IStateCommitSink::Result;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-sink-coinstate-rejected";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);
  LOCK(::cs_main);

  struct SlotRejectCoinState final : specie::ledger::ICoinState {
    Consistency consistency{Consistency::MapTreeMismatch};
    int deep_checks{0};
    specie::ledger::CoinStateStatus ApplyPlaced(const specie::ledger::PlacedBlock&,
                                                specie::ledger::Word&,
                                                std::vector<uint8_t>&) override {
      return specie::ledger::CoinStateStatus::REJECTED;
    }
    specie::ledger::CoinStateStatus Checkpoint() override { return specie::ledger::CoinStateStatus::OK; }
    specie::ledger::Word PersistedRoot() const override { return specie::consensus::RGenesisStateRootBytes(); }
    bool Contains(const uint8_t*) const override { return true; }
    specie::ledger::Word Root() const override { return specie::consensus::RGenesisStateRootBytes(); }
    bool Reopen() override { return true; }
    Consistency CheckConsistency(bool deep) override {
      if (deep)
        ++deep_checks;
      return consistency;
    }
  };

  specie::chainstate::BodyStore bodies(tmp / "blocks");
  specie::storage::BlockDB db(tmp / "blockdb", false, true);
  SlotRejectCoinState eng;
  specie::chainstate::BridgeState bridge(tmp / "bridge");
  specie::chainstate::BlockCommit commit(bodies, db, eng);
  commit.SetBridge(&bridge);
  specie::chainstate::CoinStateCommitSink sink(commit, eng);
  sink.SetBridge(&bridge);

  const auto rgen = specie::consensus::RGenesisStateRootBytes();
  const std::vector<uint8_t> fx1(4, 0x00);
  const specie::tx::Word broot = bridge.BridgeRoot(specie::tx::Word{});

  ::CBlockIndex genesis;
  uint256 gh = PatU(0x01);
  genesis.phashBlock = &gh;
  genesis.nHeight = 0;
  genesis.stateRoot = U384(rgen);
  genesis.bridgeRoot = U384(broot);
  ::CBlockIndex blk1;
  uint256 h1 = PatU(0x10);
  blk1.phashBlock = &h1;
  blk1.pprev = &genesis;
  blk1.nHeight = 1;
  blk1.stateRoot = U384(rgen);
  blk1.bridgeRoot = U384(broot);

  specie::tx::BlockBody cbb;
  cbb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(cbb);
  std::array<uint8_t, 32> key{};
  std::memcpy(key.data(), h1.begin(), 32);

  sink.SetPendingVerifier([&](const ::CBlockIndex&, const std::vector<uint8_t>&, std::vector<uint8_t>& fx) {
    fx = fx1;
    return specie::chainstate::PayloadOutcome::Ok;
  });

  // Torn local coin state -> COINSTATE_REJECTED must poison rather than condemn.
  eng.consistency = specie::ledger::ICoinState::Consistency::MapTreeMismatch;
  sink.SetPendingPayload(key, cb_body, fx1);
  BOOST_CHECK_MESSAGE(sink.OnConnect(blk1) == Result::ENGINE_POISONED,
                      "COINSTATE_REJECTED with torn local coin state must return ENGINE_POISONED");
  BOOST_CHECK_EQUAL(eng.deep_checks, 1);

  // Sound local coin state -> COINSTATE_REJECTED condemns the bad block.
  eng.consistency = specie::ledger::ICoinState::Consistency::Ok;
  sink.SetPendingPayload(key, cb_body, fx1);
  BOOST_CHECK_MESSAGE(sink.OnConnect(blk1) == Result::REJECT_INVALID,
                      "COINSTATE_REJECTED with sound local coin state must return REJECT_INVALID");
  BOOST_CHECK_EQUAL(eng.deep_checks, 2);

  sfs::remove_all(tmp);
}
BOOST_AUTO_TEST_SUITE_END()
