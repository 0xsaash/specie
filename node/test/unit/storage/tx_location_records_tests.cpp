// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the durable txid-to-block location records, which let getrawtransaction resolve a
// confirmed transaction after a restart or after the session index has evicted its block.
// The records are written unsynced, one batch per connected block, as an auxiliary index over data
// that is durable elsewhere: losing one costs a lookup miss, never a wrong answer.
// The erase on disconnect is best-effort, so a stale record naming a block that left the active
// chain is an expected state. The reader's active-chain check is therefore load-bearing: it alone
// prevents reporting a reorged-out transaction as confirmed. These tests pin the record layer's
// half of that contract: round-trip, erase, erasing absent records, stale resolution, reopen,
// multiple inclusions, empty lists, and wrong-size stored values.

#include <storage/block_db.hpp>

#include <dbwrapper.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <vector>

namespace sfs = std::filesystem;

namespace {

std::array<uint8_t, 48> Txid(uint8_t seed) {
  std::array<uint8_t, 48> t{};
  for (size_t i = 0; i < t.size(); ++i)
    t[i] = static_cast<uint8_t>(seed + i);
  return t;
}

std::array<uint8_t, 32> Blk(uint8_t seed) {
  std::array<uint8_t, 32> b{};
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = static_cast<uint8_t>(seed + i);
  return b;
}

sfs::path Fresh(const char* name) {
  const sfs::path d = sfs::temp_directory_path() / name;
  sfs::remove_all(d);
  return d;
}

}

BOOST_AUTO_TEST_SUITE(tx_location_records)

BOOST_AUTO_TEST_CASE(a_written_location_reads_back) {
  const sfs::path dir = Fresh("specie-txloc-roundtrip");
  specie::storage::BlockDB db(dir, false, true);

  const auto blk = Blk(0xB0);
  const std::vector<std::array<uint8_t, 48>> ids{Txid(0x10), Txid(0x40), Txid(0x70)};
  db.WriteTxLocations(ids, blk);

  for (const auto& id : ids) {
    std::array<uint8_t, 32> got{};
    BOOST_REQUIRE_MESSAGE(db.ReadTxLocation(id, got), "every written txid must resolve");
    BOOST_CHECK_MESSAGE(got == blk, "and must name the block it was written under");
  }
}

BOOST_AUTO_TEST_CASE(an_unknown_txid_misses_cleanly) {
  const sfs::path dir = Fresh("specie-txloc-miss");
  specie::storage::BlockDB db(dir, false, true);

  db.WriteTxLocations({Txid(0x10)}, Blk(0xB0));

  std::array<uint8_t, 32> got{};
  got.fill(0xEE);
  std::array<uint8_t, 32> sentinel{};
  sentinel.fill(0xEE);
  BOOST_CHECK_MESSAGE(!db.ReadTxLocation(Txid(0x99), got), "an unknown txid must MISS");
  BOOST_CHECK_MESSAGE(
      got == sentinel,
      "and must leave the caller's buffer untouched — a partially-filled hash read as a block id is worse "
      "than a miss");
}

BOOST_AUTO_TEST_CASE(erase_removes_only_the_named_records) {
  const sfs::path dir = Fresh("specie-txloc-erase");
  specie::storage::BlockDB db(dir, false, true);

  const auto blk_a = Blk(0xA0), blk_b = Blk(0xB0);
  const std::vector<std::array<uint8_t, 48>> a_ids{Txid(0x10), Txid(0x20)};
  const std::vector<std::array<uint8_t, 48>> b_ids{Txid(0x50), Txid(0x60)};
  db.WriteTxLocations(a_ids, blk_a);
  db.WriteTxLocations(b_ids, blk_b);

  db.EraseTxLocations(a_ids, blk_a);

  std::array<uint8_t, 32> got{};
  for (const auto& id : a_ids)
    BOOST_CHECK_MESSAGE(!db.ReadTxLocation(id, got), "A's records must be gone after the erase");
  for (const auto& id : b_ids) {
    BOOST_REQUIRE_MESSAGE(db.ReadTxLocation(id, got), "B's records must SURVIVE A's erase");
    BOOST_CHECK(got == blk_b);
  }
}

BOOST_AUTO_TEST_CASE(erasing_absent_records_is_a_noop) {
  const sfs::path dir = Fresh("specie-txloc-erase-absent");
  specie::storage::BlockDB db(dir, false, true);

  db.WriteTxLocations({Txid(0x10)}, Blk(0xB0));
  db.EraseTxLocations({Txid(0x99), Txid(0xAA)}, Blk(0xB0));

  std::array<uint8_t, 32> got{};
  BOOST_CHECK_MESSAGE(db.ReadTxLocation(Txid(0x10), got), "the untouched record must survive");
}

BOOST_AUTO_TEST_CASE(a_stale_record_still_resolves_so_the_reader_must_filter) {
  const sfs::path dir = Fresh("specie-txloc-stale");
  specie::storage::BlockDB db(dir, false, true);

  const auto orphaned_block = Blk(0xC0);
  const auto id = Txid(0x30);
  db.WriteTxLocations({id}, orphaned_block);

  std::array<uint8_t, 32> got{};
  BOOST_CHECK_MESSAGE(db.ReadTxLocation(id, got) && got == orphaned_block,
                      "a stale record still resolves and still names the orphaned block. The record layer does no "
                      "active-chain filtering and must not be relied on for it — without the reader's check, a "
                      "reorged-out transaction reads back as CONFIRMED");
}

BOOST_AUTO_TEST_CASE(records_survive_a_reopen) {
  const sfs::path dir = Fresh("specie-txloc-reopen");
  const auto blk = Blk(0xD0);
  const auto id = Txid(0x11);
  const auto erased = Txid(0x22);
  {
    specie::storage::BlockDB db(dir, false, true);
    db.WriteTxLocations({id, erased}, blk);
    db.EraseTxLocations({erased}, blk);
  }
  {
    specie::storage::BlockDB db(dir, false, false);
    std::array<uint8_t, 32> got{};
    BOOST_REQUIRE_MESSAGE(db.ReadTxLocation(id, got),
                          "the record must survive a reopen — this is the restart path getrawtransaction depends on");
    BOOST_CHECK(got == blk);
    BOOST_CHECK_MESSAGE(!db.ReadTxLocation(erased, got), "an erased record stays erased across a reopen");
  }
}

BOOST_AUTO_TEST_CASE(later_inclusion_and_its_disconnect_preserve_the_first_location) {
  const sfs::path dir = Fresh("specie-txloc-first-inclusion");
  specie::storage::BlockDB db(dir, false, true);
  const auto first = Blk(0xA0), later = Blk(0xB0);
  const auto shared = Txid(0x31), later_only = Txid(0x51);
  db.WriteTxLocations({shared}, first);
  db.WriteTxLocations({shared, later_only}, later);

  std::array<uint8_t, 32> got{};
  BOOST_REQUIRE(db.ReadTxLocation(shared, got));
  BOOST_CHECK(got == first);
  BOOST_REQUIRE(db.ReadTxLocation(later_only, got));
  BOOST_CHECK(got == later);

  db.EraseTxLocations({shared, later_only}, later);
  BOOST_REQUIRE(db.ReadTxLocation(shared, got));
  BOOST_CHECK(got == first);
  BOOST_CHECK(!db.ReadTxLocation(later_only, got));

  db.WriteTxLocations({}, later);
  db.EraseTxLocations({}, first);
  BOOST_REQUIRE(db.ReadTxLocation(shared, got));
  BOOST_CHECK(got == first);

  db.EraseTxLocations({shared}, first);
  BOOST_CHECK(!db.ReadTxLocation(shared, got));
  db.WriteTxLocations({shared}, later);
  BOOST_REQUIRE(db.ReadTxLocation(shared, got));
  BOOST_CHECK(got == later);
}

// A stored value that is not exactly 32 bytes is a miss and leaves the caller's buffer untouched.
BOOST_AUTO_TEST_CASE(a_wrong_size_record_misses) {
  const sfs::path dir = Fresh("specie-txloc-wrongsize");
  const auto short_id = Txid(0x41), long_id = Txid(0x51);
  {
    DBParams p{.path = dir,
               .cache_bytes = size_t{1} << 20,
               .memory_only = false,
               .wipe_data = false,
               .obfuscate = false};
    CDBWrapper raw(p);
    const auto key = [](const std::array<uint8_t, 48>& t) {
      return std::string(1, 't') + std::string(reinterpret_cast<const char*>(t.data()), t.size());
    };
    raw.Write(key(short_id), std::vector<uint8_t>(31, 0x77), true);
    raw.Write(key(long_id), std::vector<uint8_t>(33, 0x77), true);
  }
  specie::storage::BlockDB db(dir, false, false);
  std::array<uint8_t, 32> got{};
  got.fill(0xEE);
  std::array<uint8_t, 32> sentinel{};
  sentinel.fill(0xEE);
  BOOST_CHECK_MESSAGE(!db.ReadTxLocation(short_id, got), "a 31-byte record misses");
  BOOST_CHECK_MESSAGE(!db.ReadTxLocation(long_id, got), "a 33-byte record misses");
  BOOST_CHECK(got == sentinel);
}

BOOST_AUTO_TEST_SUITE_END()
