// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the on-disk format-version gate, BlockDB::CheckFormatVersion.
// The storage policy is to reset incompatible databases, never to migrate them. A fresh database
// is stamped; a supported marker proceeds; an unversioned populated database, a malformed marker
// or an unsupported version is refused; a storage or iterator fault is refused and is never read
// as an empty database. Only BlockDB's own records are in scope.
// Incompatible databases are built with raw CDBWrapper fixtures that write the reserved marker
// key directly, so the gate is exercised against real on-disk bytes.

#include <storage/block_db.hpp>

#include <dbwrapper.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <filesystem>
#include <string>
#include <vector>

namespace sfs = std::filesystem;
using specie::storage::BlockDB;
using FS = specie::storage::BlockDB::FormatStatus;

namespace {

sfs::path Fresh(const char* name) {
  const sfs::path d = sfs::temp_directory_path() / name;
  sfs::remove_all(d);
  return d;
}

std::array<uint8_t, 32> Hash(uint8_t seed) {
  std::array<uint8_t, 32> h{};
  for (size_t i = 0; i < h.size(); ++i)
    h[i] = static_cast<uint8_t>(seed + i);
  return h;
}

void WriteRawMarker(const sfs::path& dir, const std::vector<uint8_t>& value) {
  DBParams p{
      .path = dir,
      .cache_bytes = size_t{1} << 20,
      .memory_only = false,
      .wipe_data = false,
      .obfuscate = false,
  };
  CDBWrapper raw(p);
  raw.Write(BlockDB::FormatVersionKey(), value, true);
}

std::vector<uint8_t> LeU32(uint32_t v) {
  return {uint8_t(v & 0xff), uint8_t((v >> 8) & 0xff), uint8_t((v >> 16) & 0xff), uint8_t((v >> 24) & 0xff)};
}

}

BOOST_AUTO_TEST_SUITE(block_db_format_version)

BOOST_AUTO_TEST_CASE(fresh_is_stamped_and_persists) {
  const sfs::path dir = Fresh("specie-blockdbfv-fresh");
  {
    BlockDB db(dir, false, false);
    BOOST_CHECK(db.CheckFormatVersion() == FS::Stamped);
    BOOST_CHECK(db.CheckFormatVersion() == FS::Ok);
  }
  {
    BlockDB db(dir, false, false);
    BOOST_CHECK(db.CheckFormatVersion() == FS::Ok);
  }
  {
    DBParams p{.path = dir,
               .cache_bytes = size_t{1} << 20,
               .memory_only = false,
               .wipe_data = false,
               .obfuscate = false};
    CDBWrapper raw(p);
    std::vector<uint8_t> v;
    BOOST_REQUIRE_MESSAGE(raw.Read(BlockDB::FormatVersionKey(), v), "the stamp is stored under the marker key");
    BOOST_CHECK_MESSAGE((v == std::vector<uint8_t>{0x01, 0x00, 0x00, 0x00}),
                        "the stamp is format version 1 as 4 little-endian bytes");
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(supported_marker_with_records_is_ok) {
  const sfs::path dir = Fresh("specie-blockdbfv-records");
  {
    BlockDB db(dir, false, false);
    BOOST_REQUIRE(db.CheckFormatVersion() == FS::Stamped);
    const auto h = Hash(0x10);
    db.WriteIndexSync(h, std::vector<uint8_t>{1, 2, 3, 4});
    db.CommitConnect(h, std::vector<uint8_t>{1, 2, 3, 4}, specie::storage::TipPointer{.height = 1, .hash = h});
    BOOST_CHECK(db.CheckFormatVersion() == FS::Ok);
  }
  {
    BlockDB db(dir, false, false);
    BOOST_CHECK(db.CheckFormatVersion() == FS::Ok);
    std::vector<uint8_t> got;
    BOOST_CHECK(db.ReadIndex(Hash(0x10), got) && (got == std::vector<uint8_t>{1, 2, 3, 4}));
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(unversioned_populated_is_refused) {
  {
    const sfs::path dir = Fresh("specie-blockdbfv-unver-idx");
    {
      BlockDB db(dir, false, false);
      db.WriteIndexSync(Hash(0x20), std::vector<uint8_t>{9, 9, 9});
    }
    {
      BlockDB db(dir, false, false);
      BOOST_CHECK(db.CheckFormatVersion() == FS::UnversionedData);
    }
    sfs::remove_all(dir);
  }
  {
    const sfs::path dir = Fresh("specie-blockdbfv-unver-tip");
    {
      BlockDB db(dir, false, false);
      db.CommitTip(specie::storage::TipPointer{.height = 7, .hash = Hash(0x30)});
    }
    {
      BlockDB db(dir, false, false);
      BOOST_CHECK(db.CheckFormatVersion() == FS::UnversionedData);
    }
    sfs::remove_all(dir);
  }
}

BOOST_AUTO_TEST_CASE(malformed_and_unsupported_markers_are_refused) {
  {
    const sfs::path dir = Fresh("specie-blockdbfv-malformed");
    WriteRawMarker(dir, std::vector<uint8_t>{0x01, 0x00, 0x00});
    BlockDB db(dir, false, false);
    BOOST_CHECK(db.CheckFormatVersion() == FS::MalformedMarker);
    sfs::remove_all(dir);
  }
  {
    const sfs::path dir = Fresh("specie-blockdbfv-older");
    WriteRawMarker(dir, LeU32(BlockDB::kFormatVersion - 1));
    BlockDB db(dir, false, false);
    BOOST_CHECK(db.CheckFormatVersion() == FS::UnsupportedVersion);
    sfs::remove_all(dir);
  }
  {
    const sfs::path dir = Fresh("specie-blockdbfv-newer");
    WriteRawMarker(dir, LeU32(BlockDB::kFormatVersion + 1));
    BlockDB db(dir, false, false);
    BOOST_CHECK(db.CheckFormatVersion() == FS::UnsupportedVersion);
    sfs::remove_all(dir);
  }
  {
    const sfs::path dir = Fresh("specie-blockdbfv-exact");
    WriteRawMarker(dir, LeU32(BlockDB::kFormatVersion));
    BlockDB db(dir, false, false);
    BOOST_CHECK(db.CheckFormatVersion() == FS::Ok);
    sfs::remove_all(dir);
  }
}

BOOST_AUTO_TEST_CASE(trailing_bytes_after_the_marker_value_are_rejected) {
  const sfs::path dir = Fresh("specie-blockdbfv-valtail");
  {
    DBParams p{.path = dir,
               .cache_bytes = size_t{1} << 20,
               .memory_only = false,
               .wipe_data = false,
               .obfuscate = false};
    CDBWrapper raw(p);
    const std::array<uint8_t, 9> physval{0x04, 0x01, 0x00, 0x00, 0x00, 0xDE, 0xAD, 0xBE, 0xEF};
    raw.Write(BlockDB::FormatVersionKey(), physval, true);
  }
  BlockDB db(dir, false, false);
  BOOST_CHECK(db.CheckFormatVersion() == FS::MalformedMarker);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(trailing_bytes_after_the_marker_key_are_rejected) {
  const sfs::path dir = Fresh("specie-blockdbfv-keytail");
  const std::string& m = BlockDB::FormatVersionKey();
  BOOST_REQUIRE_MESSAGE(m.size() == 22 && m.size() < 253,
                        "fixture assumes a 22-byte marker with a single-byte CompactSize; update if the key changes");
  {
    DBParams p{.path = dir,
               .cache_bytes = size_t{1} << 20,
               .memory_only = false,
               .wipe_data = false,
               .obfuscate = false};
    CDBWrapper raw(p);
    std::array<uint8_t, 27> rawkey{};
    rawkey[0] = static_cast<uint8_t>(m.size());
    std::memcpy(rawkey.data() + 1, m.data(), m.size());
    rawkey[23] = 0xAA;
    rawkey[24] = 0xBB;
    rawkey[25] = 0xCC;
    rawkey[26] = 0xDD;
    const std::array<uint8_t, 5> cleanval{0x04, 0x01, 0x00, 0x00, 0x00};
    raw.Write(rawkey, cleanval, true);
  }
  BlockDB db(dir, false, false);
  BOOST_CHECK(db.CheckFormatVersion() == FS::MalformedMarker);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(fault_seams_refuse_and_never_stamp) {
  {
    const sfs::path dir = Fresh("specie-blockdbfv-iterfail");
    {
      BlockDB db(dir, false, false);
      db.TestSetIteratorReadFail(true);
      BOOST_CHECK(db.CheckFormatVersion() == FS::StorageError);
    }
    {
      BlockDB db(dir, false, false);
      BOOST_CHECK(db.CheckFormatVersion() == FS::Stamped);
    }
    sfs::remove_all(dir);
  }
  {
    const sfs::path dir = Fresh("specie-blockdbfv-iterfail-pop");
    {
      BlockDB db(dir, false, false);
      db.WriteIndexSync(Hash(0x40), std::vector<uint8_t>{7});
    }
    BlockDB db(dir, false, false);
    db.TestSetIteratorReadFail(true);
    BOOST_CHECK(db.CheckFormatVersion() == FS::StorageError);
    sfs::remove_all(dir);
  }
  {
    const sfs::path dir = Fresh("specie-blockdbfv-stampfail");
    {
      BlockDB db(dir, false, false);
      db.TestSetFailWrites(true);
      BOOST_CHECK(db.CheckFormatVersion() == FS::StampFailed);
    }
    {
      BlockDB db(dir, false, false);
      BOOST_CHECK(db.CheckFormatVersion() == FS::Stamped);
    }
    sfs::remove_all(dir);
  }
}

BOOST_AUTO_TEST_CASE(rejected_open_leaves_records_unchanged) {
  const sfs::path dir = Fresh("specie-blockdbfv-intact");
  const auto h = Hash(0x55);
  {
    BlockDB db(dir, false, false);
    db.WriteIndexSync(h, std::vector<uint8_t>{0xAA, 0xBB});
  }
  {
    BlockDB db(dir, false, false);
    BOOST_REQUIRE(db.CheckFormatVersion() == FS::UnversionedData);
    BOOST_CHECK(db.CheckFormatVersion() == FS::UnversionedData);
    std::vector<uint8_t> got;
    BOOST_REQUIRE(db.ReadIndex(h, got));
    BOOST_CHECK((got == std::vector<uint8_t>{0xAA, 0xBB}));
  }
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
