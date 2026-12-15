// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the content-addressed rule:aggproof aggregate store (chainstate/aggregate_store.hpp).
// Covers write/read/has/erase round trips, independence of distinct ancestors and durability
// across reopen. Also checks the MAX_AGG_SIZE cap on both write and read: an over-cap aggregate is
// refused and never persisted, and an oversized planted file is refused on read.
// The store is keyed by ancestor block id and does not validate content; verification happens later.

#include "chainstate/aggregate_store.hpp"

#include <consensus/consensus_constants.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <fstream>
#include <filesystem>
#include <span>
#include <vector>

using specie::chainstate::AggregateStore;

namespace {
namespace fs = std::filesystem;

uint256 Id(uint8_t b) {
  std::array<uint8_t, 32> a{};
  a[0] = b;
  return uint256(std::span<const unsigned char>(a.data(), a.size()));
}

std::vector<uint8_t> Blob(size_t n, uint8_t seed) {
  std::vector<uint8_t> v(n);
  for (size_t i = 0; i < n; ++i)
    v[i] = static_cast<uint8_t>(seed + i);
  return v;
}
}

BOOST_AUTO_TEST_SUITE(aggregate_store)

BOOST_AUTO_TEST_CASE(write_read_has_erase_roundtrip) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggstore-rt";
  fs::remove_all(dir);
  AggregateStore store(dir);

  const uint256 a = Id(0x11);
  const auto blob = Blob(150 * 1024, 0x5a);

  BOOST_CHECK(!store.Has(a));
  std::vector<uint8_t> out;
  BOOST_CHECK(!store.Read(a, out));

  BOOST_REQUIRE(store.Write(a, blob));
  BOOST_CHECK(store.Has(a));
  BOOST_REQUIRE(store.Read(a, out));
  BOOST_CHECK(out == blob);

  const auto blob2 = Blob(64, 0x01);
  BOOST_REQUIRE(store.Write(a, blob2));
  BOOST_REQUIRE(store.Read(a, out));
  BOOST_CHECK(out == blob2);

  BOOST_CHECK(store.Erase(a));
  BOOST_CHECK(!store.Has(a));
  BOOST_CHECK(!store.Erase(a));

  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(over_cap_aggregate_is_refused_cn5) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggstore-cap";
  fs::remove_all(dir);
  AggregateStore store(dir);
  const uint256 a = Id(0x33);

  const auto at_cap = Blob(static_cast<size_t>(specie::consensus::MAX_AGG_SIZE), 0x5a);
  BOOST_CHECK(store.Write(a, at_cap));
  BOOST_CHECK(store.Has(a));
  BOOST_CHECK(store.Erase(a));

  const auto over_cap = Blob(static_cast<size_t>(specie::consensus::MAX_AGG_SIZE) + 1, 0x5a);
  BOOST_CHECK(!store.Write(a, over_cap));
  BOOST_CHECK(!store.Has(a));

  // A refused write leaves an aggregate already held under the same id unchanged.
  const auto held = Blob(512, 0x21);
  BOOST_REQUIRE(store.Write(a, held));
  BOOST_CHECK(!store.Write(a, over_cap));
  std::vector<uint8_t> out;
  BOOST_REQUIRE(store.Read(a, out));
  BOOST_CHECK(out == held);

  // Successful writes leave only the committed file behind, no temporary.
  size_t files = 0;
  for (const auto& e : fs::directory_iterator(dir)) {
    ++files;
    BOOST_CHECK_MESSAGE(e.path().extension() == ".agg", "unexpected file " << e.path().filename());
  }
  BOOST_CHECK_EQUAL(files, 1u);
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(distinct_ancestors_are_independent) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggstore-multi";
  fs::remove_all(dir);
  AggregateStore store(dir);

  const uint256 a = Id(0xaa), b = Id(0xbb);
  const auto ba = Blob(1000, 0x10), bb = Blob(2000, 0x20);
  BOOST_REQUIRE(store.Write(a, ba));
  BOOST_REQUIRE(store.Write(b, bb));

  std::vector<uint8_t> out;
  BOOST_REQUIRE(store.Read(a, out));
  BOOST_CHECK(out == ba);
  BOOST_REQUIRE(store.Read(b, out));
  BOOST_CHECK(out == bb);

  BOOST_CHECK(store.Erase(a));
  BOOST_CHECK(!store.Has(a));
  BOOST_CHECK(store.Has(b));

  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(reopen_is_durable) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggstore-reopen";
  fs::remove_all(dir);
  const uint256 a = Id(0x77);
  const auto blob = Blob(4096, 0x33);
  {
    AggregateStore s(dir);
    BOOST_REQUIRE(s.Write(a, blob));
  }
  {
    AggregateStore s(dir);
    std::vector<uint8_t> out;
    BOOST_REQUIRE(s.Read(a, out));
    BOOST_CHECK(out == blob);
  }
  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(read_refuses_over_cap_file) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggstore-overcap";
  fs::remove_all(dir);
  AggregateStore store(dir);

  auto plant = [&](const uint256& id, size_t n) {
    std::ofstream f(dir / (id.GetHex() + ".agg"), std::ios::binary | std::ios::trunc);
    const auto blob = Blob(n, 0x5a);
    f.write(reinterpret_cast<const char*>(blob.data()), static_cast<std::streamsize>(blob.size()));
  };
  const uint256 over = Id(0xC1), at = Id(0xC2);
  plant(over, static_cast<size_t>(specie::consensus::MAX_AGG_SIZE) + 1);
  plant(at, static_cast<size_t>(specie::consensus::MAX_AGG_SIZE));

  std::vector<uint8_t> out{1, 2, 3};
  BOOST_CHECK_MESSAGE(
      !store.Read(over, out),
      "Read must refuse an on-disk .agg larger than MAX_AGG_SIZE (no unbounded resize / hex-amplification)");
  BOOST_CHECK_MESSAGE(store.Read(at, out) && out.size() == static_cast<size_t>(specie::consensus::MAX_AGG_SIZE),
                      "a file exactly at the cap still reads (boundary is inclusive)");

  fs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(size_is_metadata_only_file_shape_and_cap) {
  const fs::path dir = fs::temp_directory_path() / "specie-aggstore-size";
  fs::remove_all(dir);
  AggregateStore store(dir);

  const uint256 a = Id(0x44);
  BOOST_CHECK(!store.Size(a));

  const auto blob = Blob(1234, 0x5a);
  BOOST_REQUIRE(store.Write(a, blob));
  const auto sz = store.Size(a);
  BOOST_REQUIRE(sz);
  BOOST_CHECK_EQUAL(*sz, 1234u);

  const uint256 d = Id(0x45);
  fs::create_directories(dir / (d.GetHex() + ".agg"));
  BOOST_CHECK(store.Has(d));
  BOOST_CHECK(!store.Size(d));

  const uint256 o = Id(0x46);
  {
    std::ofstream f(dir / (o.GetHex() + ".agg"), std::ios::binary | std::ios::trunc);
    const auto big = Blob(static_cast<size_t>(specie::consensus::MAX_AGG_SIZE) + 1, 0x5a);
    f.write(reinterpret_cast<const char*>(big.data()), static_cast<std::streamsize>(big.size()));
  }
  BOOST_CHECK(store.Has(o));
  BOOST_CHECK(!store.Size(o));
  std::vector<uint8_t> out;
  BOOST_CHECK(!store.Read(o, out));

  const uint256 c = Id(0x47);
  BOOST_REQUIRE(store.Write(c, Blob(static_cast<size_t>(specie::consensus::MAX_AGG_SIZE), 0x5a)));
  const auto csz = store.Size(c);
  BOOST_REQUIRE(csz);
  BOOST_CHECK_EQUAL(*csz, static_cast<uint64_t>(specie::consensus::MAX_AGG_SIZE));

  fs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
