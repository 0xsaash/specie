// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the BlockDB storage substrate: the committed-tip pointer and journal round-trip through
// the key-value wrapper, persistence across reopen, durable FAILED index entries that do not move the
// tip, and journal key ordering (big-endian height, so keys sort height-major).
// The block body store (framed bodies, torn tail) is covered by body_store_tests.

#include <storage/block_db.hpp>

#include <boost/test/unit_test.hpp>

#include <array>
#include <filesystem>
#include <string>
#include <vector>

namespace sfs = std::filesystem;

namespace {
std::array<uint8_t, 32> Pat(uint8_t b) {
  std::array<uint8_t, 32> a{};
  for (int i = 0; i < 32; ++i)
    a[i] = b + i;
  return a;
}
std::array<uint8_t, 48> Pat48(uint8_t b) {
  std::array<uint8_t, 48> a{};
  for (int i = 0; i < 48; ++i)
    a[i] = b + i;
  return a;
}
}

BOOST_AUTO_TEST_SUITE(storage)

BOOST_AUTO_TEST_CASE(blockdb_tip_journal_index_roundtrip) {
  using namespace specie::storage;
  const sfs::path tmp = sfs::temp_directory_path() / "specie-p5-storage";
  sfs::remove_all(tmp);
  sfs::create_directories(tmp);

  const auto h1 = Pat(0x10), j = Pat(0x70);
  const auto r1 = Pat48(0x40);
  const sfs::path dbdir = tmp / "blockdb";
  {
    BlockDB db(dbdir, false, true);
    TipPointer none;
    BOOST_CHECK_MESSAGE(!db.ReadTip(none), "fresh DB has no tip");
    db.WriteJournal(1, h1, j);
    std::vector<uint8_t> idx{0xDE, 0xAD, 0xBE, 0xEF};
    TipPointer tip;
    tip.height = 1;
    tip.hash = h1;
    tip.root = r1;
    db.CommitConnect(h1, idx, tip);
  }
  {
    BlockDB db(dbdir, false, false);
    TipPointer t;
    BOOST_CHECK_MESSAGE(db.ReadTip(t), "tip persisted across reopen");
    BOOST_CHECK_MESSAGE(t.height == 1 && t.hash == h1 && t.root == r1, "tip = (1, H, R) round-trips");
    std::vector<uint8_t> idx;
    BOOST_CHECK_MESSAGE(db.ReadIndex(h1, idx) && idx == std::vector<uint8_t>({0xDE, 0xAD, 0xBE, 0xEF}),
                        "index entry round-trips");
    std::vector<uint8_t> jb;
    BOOST_CHECK_MESSAGE(db.ReadJournal(1, h1, jb) && jb == std::vector<uint8_t>(j.begin(), j.end()),
                        "journal j/<h>/<hash> round-trips");
    std::vector<uint8_t> miss;
    BOOST_CHECK_MESSAGE(!db.ReadJournal(2, h1, miss), "the journal is keyed by height: another height misses");
    BOOST_CHECK_MESSAGE(!db.ReadJournal(1, Pat(0x11), miss), "the journal is keyed by hash: another hash misses");
  }
  const auto hz = Pat(0);
  BOOST_CHECK_MESSAGE(BlockDB::JournalKey(1, hz) < BlockDB::JournalKey(2, hz), "journal keys ordered by height");
  BOOST_CHECK_MESSAGE(BlockDB::JournalKey(255, hz) < BlockDB::JournalKey(256, hz),
                      "BE height ordering across byte boundary");
  {
    const std::string k = BlockDB::JournalKey(0x0102030405060708ull, h1);
    std::string want = "j";
    for (uint8_t b : {0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08})
      want.push_back(static_cast<char>(b));
    want.append(reinterpret_cast<const char*>(h1.data()), 32);
    BOOST_CHECK_MESSAGE(k == want, "journal key is 'j' + 8-byte big-endian height + 32-byte hash");
  }

  const auto hf = Pat(0x20);
  const std::vector<uint8_t> failed_entry{0xFA, 0x11, 0xED, 0x00};
  {
    BlockDB db(dbdir, false, false);
    db.WriteIndexSync(hf, failed_entry);
  }
  {
    BlockDB db(dbdir, false, false);
    std::vector<uint8_t> got;
    BOOST_CHECK_MESSAGE(db.ReadIndex(hf, got) && got == failed_entry,
                        "WriteIndexSync FAILED entry persists across reopen (durable rejection)");
    TipPointer t;
    BOOST_CHECK_MESSAGE(db.ReadTip(t) && t.height == 1 && t.hash == h1,
                        "WriteIndexSync did NOT move the tip (still at the prior commit)");
  }

  sfs::remove_all(tmp);
}

BOOST_AUTO_TEST_SUITE_END()
