// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that SubmitBlock classifies a future-timestamp block as non-punishable.
// A block whose time exceeds now + MAX_FUTURE_BLOCK_TIME (2h) reflects clock skew, not a
// consensus fault, so it yields BlockSubmitOutcome::TIME_FUTURE and not INVALID (which bans the
// peer), matching Bitcoin. A valid template block with only nTime patched into the future proves
// time was the sole cause. Also pins the outcomes for known-invalid, orphan, storage-failure,
// too-old and unreadable-ancestor blocks, and header-info reads.

#include <node/node_context.hpp>
#include <storage/block_db.hpp>
#include <chainstate/body_store.hpp>
#include <tx/transaction.hpp>
#include <chainstate/block.hpp>
#include <chainstate/blake3_pow.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/validation.hpp>
#include <util/time.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <chrono>
#include <cstdint>
#include <filesystem>
#include <vector>

using namespace specie::tx;
using O = specie::chainstate::BlockSubmitOutcome;
namespace sfs = std::filesystem;

static void GrindTemplate(std::vector<uint8_t>& blk) {
  auto p = specie::chainstate::ChainParams::CreateRegTest();
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
  uint256 s;
  bool found = false;
  for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
    h.nNonce = static_cast<uint32_t>(n);
    if (specie::consensus::CheckProofOfWork(h, h.nBits, *p, specie::crypto::POWVerifyMode::MINING, &s)) {
      found = true;
      break;
    }
  }
  BOOST_REQUIRE(found);
  const auto ser = h.Serialize();
  std::copy(ser.begin(), ser.end(), blk.begin());
}

BOOST_AUTO_TEST_SUITE(future_time_block)

// spec: rule:futuretime
BOOST_AUTO_TEST_CASE(future_time_block_is_time_future_not_invalid) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-future-time-block";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup(), "regtest node Startup (genesis @ 0)");

  Word owner{};
  owner[0] = 0x11;
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(1), owner}}) && node->Height() == 1, "h1 coinbase");
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2, "h2 coinbase");

  auto bytes = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE_MESSAGE(bytes && bytes->size() > CBlockHeader::HEADER_SIZE, "assembled h3 template (header‖body)");

  std::vector<uint8_t> future = *bytes;
  const uint32_t ft = static_cast<uint32_t>(GetTime<std::chrono::seconds>().count() + 7200 + 600);
  future[68] = ft & 0xff;
  future[69] = (ft >> 8) & 0xff;
  future[70] = (ft >> 16) & 0xff;
  future[71] = (ft >> 24) & 0xff;
  GrindTemplate(future);

  const std::size_t pending0 = node->PendingPayloadCount();
  const uint64_t reads0 = node->BodyReadCount();

  BOOST_CHECK_MESSAGE(node->SubmitBlock(future) == O::TIME_FUTURE,
                      "future-time block classified TIME_FUTURE, NOT INVALID (clock skew must not ban a peer)");
  BOOST_CHECK_MESSAGE(node->Height() == 2, "future-time block NOT connected (tip unchanged at 2)");
  BOOST_CHECK_MESSAGE(node->BodyReadCount() == reads0,
                      "a future-time block must cause ZERO body reads — the far-future check gates the "
                      "expensive pipeline, it does not sit behind it");
  BOOST_CHECK_MESSAGE(node->PendingPayloadCount() == pending0,
                      "a rejected (future-time) block must stage NOTHING — its body must not leak into m_pending");

  for (int i = 0; i < 5; ++i) {
    std::vector<uint8_t> f = *bytes;
    const uint32_t ftn = static_cast<uint32_t>(GetTime<std::chrono::seconds>().count() + 7200 + 600 + (i + 1) * 137);
    f[68] = ftn & 0xff;
    f[69] = (ftn >> 8) & 0xff;
    f[70] = (ftn >> 16) & 0xff;
    f[71] = (ftn >> 24) & 0xff;
    GrindTemplate(f);
    BOOST_REQUIRE(node->SubmitBlock(f) == O::TIME_FUTURE);
  }
  BOOST_CHECK_MESSAGE(node->PendingPayloadCount() == pending0,
                      "5 distinct future-time blocks must not grow the pending cache (no per-message leak)");

  std::vector<uint8_t> pristine = *bytes;
  GrindTemplate(pristine);
  BOOST_CHECK_MESSAGE(node->SubmitBlock(pristine) == O::CONNECTED, "pristine template connects (otherwise valid)");
  BOOST_CHECK_MESSAGE(node->Height() == 3, "pristine block advanced the tip to 3");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(reannounced_known_invalid_block_is_cached_invalid) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-cached-invalid-block";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup(), "regtest node Startup");

  Word owner{};
  owner[0] = 0x11;
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(1), owner}}) && node->Height() == 1, "h1");
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2, "h2");

  auto bytes = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE_MESSAGE(bytes && bytes->size() > CBlockHeader::HEADER_SIZE, "assembled h3 template");

  GrindTemplate(*bytes);

  BOOST_REQUIRE_MESSAGE(node->SubmitBlock(*bytes) == O::CONNECTED && node->Height() == 3, "h3 connects");
  const auto h3hex = node->BlockHashAtHeightHex(3);
  BOOST_REQUIRE_MESSAGE(h3hex, "got h3 hash");
  const auto h3 = uint256::FromHex(*h3hex);
  BOOST_REQUIRE(h3);
  BOOST_REQUIRE_MESSAGE(node->InvalidateBlock(*h3) && node->Height() == 2, "invalidate h3 -> tip back to 2");

  BOOST_CHECK_MESSAGE(node->SubmitBlock(*bytes) == O::CACHED_INVALID,
                      "re-announced known-invalid block -> CACHED_INVALID (inbound-sparing), NOT INVALID");
  BOOST_CHECK_MESSAGE(node->Height() == 2, "still at tip 2 (the cached-invalid block did not connect)");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(unknown_parent_block_is_orphan) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-unknown-parent-block";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup(), "regtest node Startup (genesis @ 0)");

  Word owner{};
  owner[0] = 0x11;
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(1), owner}}) && node->Height() == 1, "h1 coinbase");
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2, "h2 coinbase");

  auto bytes = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE_MESSAGE(bytes && bytes->size() > CBlockHeader::HEADER_SIZE, "assembled h3 template (header‖body)");

  std::vector<uint8_t> orphan = *bytes;
  for (int i = 0; i < 32; ++i)
    orphan[4 + i] = static_cast<uint8_t>(0xEE);
  GrindTemplate(orphan);

  const std::size_t pending0 = node->PendingPayloadCount();

  BOOST_CHECK_MESSAGE(node->SubmitBlock(orphan) == O::ORPHAN,
                      "a block with an unknown parent header is classified ORPHAN (parent not yet known), the "
                      "REAL classification — not an injected outcome");
  BOOST_CHECK_MESSAGE(node->Height() == 2, "orphan block NOT connected (tip unchanged at 2)");
  BOOST_CHECK_MESSAGE(node->PendingPayloadCount() == pending0,
                      "an unparented block must stage NOTHING — the unknown-parent check precedes any body "
                      "staging, so no body leaks into the pending cache (the OOM discipline)");

  std::vector<uint8_t> pristine = *bytes;
  GrindTemplate(pristine);
  BOOST_CHECK_MESSAGE(node->SubmitBlock(pristine) == O::CONNECTED, "pristine template connects (parent known)");
  BOOST_CHECK_MESSAGE(node->Height() == 3, "pristine block advanced the tip to 3");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(disk_write_failure_is_system_error_not_invalid) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodywrite-fail";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup(), "regtest node Startup");
  Word owner{};
  owner[0] = 0x11;
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(1), owner}}) && node->Height() == 1, "h1");
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2, "h2");

  auto bytes = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE_MESSAGE(bytes && bytes->size() > CBlockHeader::HEADER_SIZE, "assembled h3 template");
  GrindTemplate(*bytes);

  node->Bodies().TestSetFailWrites(true);
  BOOST_CHECK_MESSAGE(node->SubmitBlock(*bytes) == O::SYSTEM_ERROR,
                      "disk-write failure classified SYSTEM_ERROR (our fault), NOT INVALID (no punish)");
  BOOST_CHECK_MESSAGE(node->Height() == 2, "tip unchanged (the block could not be persisted, but is not condemned)");
  node->Bodies().TestSetFailWrites(false);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(db_write_failure_is_system_error_not_a_crash) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-dbwrite-fail";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup(), "regtest node Startup");
  Word owner{};
  owner[0] = 0x11;
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(1), owner}}) && node->Height() == 1, "h1");
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2, "h2");

  auto bytes = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE_MESSAGE(bytes && bytes->size() > CBlockHeader::HEADER_SIZE, "assembled h3 template");
  GrindTemplate(*bytes);

  node->Db().TestSetFailWrites(true);
  BOOST_CHECK_MESSAGE(node->SubmitBlock(*bytes) == O::SYSTEM_ERROR,
                      "a leveldb durable-write failure is classified SYSTEM_ERROR (our fault, no punish), "
                      "not an uncaught throw that aborts the process");
  BOOST_CHECK_MESSAGE(node->Height() == 2, "tip unchanged (not persisted, but not condemned either)");
  node->Db().TestSetFailWrites(false);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(unreadable_ancestor_body_in_ring_is_system_error_not_invalid) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-ring-readfail";
  sfs::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup(), "regtest node Startup");
  Word owner{};
  owner[0] = 0x11;
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(1), owner}}) && node->Height() == 1, "h1");
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2, "h2");
  BOOST_REQUIRE_MESSAGE(node->ConnectCoinbaseBlock({{Emission(3), owner}}) && node->Height() == 3, "h3");

  node.reset();
  node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(node->Startup() && node->Height() == 3, "restart -> recovered to tip 3");

  auto bytes = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE_MESSAGE(bytes && bytes->size() > CBlockHeader::HEADER_SIZE, "assembled h4 template");
  GrindTemplate(*bytes);

  node->Bodies().TestSetFailReads(true);
  BOOST_CHECK_MESSAGE(node->SubmitBlock(*bytes) == O::SYSTEM_ERROR,
                      "unreadable ancestor body classified SYSTEM_ERROR (our fault), NOT INVALID (no punish)");
  BOOST_CHECK_MESSAGE(node->Height() == 3, "tip unchanged");
  node->Bodies().TestSetFailReads(false);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(too_old_block_is_invalid_before_any_body_work) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-too-old-block";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());

  Word owner{};
  owner[0] = 0x11;
  BOOST_REQUIRE(node->ConnectCoinbaseBlock({{Emission(1), owner}}) && node->Height() == 1);
  BOOST_REQUIRE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2);

  auto bytes = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(bytes && bytes->size() > CBlockHeader::HEADER_SIZE);

  std::vector<uint8_t> old = *bytes;
  const uint32_t ot = static_cast<uint32_t>(GetTime<std::chrono::seconds>().count() - 100000);
  old[68] = ot & 0xff;
  old[69] = (ot >> 8) & 0xff;
  old[70] = (ot >> 16) & 0xff;
  old[71] = (ot >> 24) & 0xff;
  GrindTemplate(old);

  const std::size_t pending0 = node->PendingPayloadCount();
  const uint64_t reads0 = node->BodyReadCount();

  BOOST_CHECK_MESSAGE(node->SubmitBlock(old) == O::INVALID,
                      "time-too-old block classified INVALID (permanent), not TIME_FUTURE");
  BOOST_CHECK_MESSAGE(node->Height() == 2, "too-old block NOT connected (tip unchanged at 2)");
  BOOST_CHECK_MESSAGE(node->BodyReadCount() == reads0,
                      "a too-old block must cause ZERO body reads — the MTP check gates the pipeline");
  BOOST_CHECK_MESSAGE(node->PendingPayloadCount() == pending0, "a rejected (too-old) block must stage NOTHING");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(get_block_header_info_reads_no_body_and_takes_ntx_from_the_index) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-lightheader-noread";
  sfs::remove_all(dir);
  Word owner{};
  owner[0] = 1;
  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());
    BOOST_REQUIRE(node->ConnectCoinbaseBlock({{Emission(1), owner}}) && node->Height() == 1);
    BOOST_REQUIRE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2);
  }
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup() && node->Height() == 2);
  const auto h1 = node->BlockHashAtHeightHex(1);
  BOOST_REQUIRE(h1);

  const uint64_t reads0 = node->BodyReadCount();
  const auto info = node->GetBlockHeaderInfo(*h1);
  BOOST_REQUIRE_MESSAGE(info.found, "h1 header is found");
  BOOST_CHECK_MESSAGE(node->BodyReadCount() == reads0,
                      "GetBlockHeaderInfo must do ZERO body reads — ntx comes from idx->nTx, not a disk ReadBody (the "
                      "/light/header remote DoS)");
  BOOST_CHECK_MESSAGE(info.ntx == 1, "a coinbase-only block -> ntx == 1, read from the index");
  sfs::remove_all(dir);
}

namespace {
struct MockClock {
  explicit MockClock(int64_t t) { SetMockTime(std::chrono::seconds{t}); }
  ~MockClock() { SetMockTime(std::chrono::seconds{0}); }
};

void SetTime(std::vector<uint8_t>& blk, uint32_t t) {
  blk[68] = t & 0xff;
  blk[69] = (t >> 8) & 0xff;
  blk[70] = (t >> 16) & 0xff;
  blk[71] = (t >> 24) & 0xff;
}
}

// spec: rule:futuretime
BOOST_AUTO_TEST_CASE(future_time_bound_is_inclusive_at_exactly_two_hours) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-future-time-edge";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  Word owner{};
  owner[0] = 0x11;
  BOOST_REQUIRE(node->ConnectCoinbaseBlock({{Emission(1), owner}}) && node->Height() == 1);
  BOOST_REQUIRE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2);
  auto bytes = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(bytes && bytes->size() > CBlockHeader::HEADER_SIZE);

  BOOST_REQUIRE_EQUAL(specie::validation::MAX_FUTURE_BLOCK_TIME, 7200);
  const int64_t now = GetTime<std::chrono::seconds>().count();
  MockClock clock(now);

  std::vector<uint8_t> over = *bytes;
  SetTime(over, static_cast<uint32_t>(now + 7200 + 1));
  GrindTemplate(over);
  const uint64_t reads0 = node->BodyReadCount();
  BOOST_CHECK_MESSAGE(node->SubmitBlock(over) == O::TIME_FUTURE, "now + 2h + 1s is over the future bound");
  BOOST_CHECK_MESSAGE(node->BodyReadCount() == reads0, "the over-bound block is refused before any body read");
  BOOST_CHECK_EQUAL(node->Height(), 2);

  std::vector<uint8_t> edge = *bytes;
  SetTime(edge, static_cast<uint32_t>(now + 7200));
  GrindTemplate(edge);
  BOOST_CHECK_MESSAGE(node->SubmitBlock(edge) == O::CONNECTED, "now + 2h exactly is within the future bound");
  BOOST_CHECK_EQUAL(node->Height(), 3);

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
