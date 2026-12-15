// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Replays conformance/coinbase_kats.json for the coinbase salt, s =
// h2([height,0^11],[index,0^11]) (rule:cbsalt). The salt is not on the wire: block bodies omit
// it and every consumer recomputes it from (height, index), so independent implementations
// must agree. A drift would commit different coinbase leaves for the same block and surface as
// a state root mismatch far from the cause. Also pins that height and index are not
// interchangeable, and that the node's tx::CoinbaseSalt equals the vendored gate at every
// height, including heights at and beyond the field modulus p.
#include <consensus/poseidon2_w24.hpp>
#include <ledger/word_codec.h>
#include <tx/transaction.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>

namespace {

std::string HexLimbs(const uint32_t* w) {
  char buf[9];
  std::string s;
  for (int i = 0; i < 12; ++i) {
    std::snprintf(buf, sizeof buf, "%08x", w[i]);
    s += buf;
  }
  return s;
}

UniValue LoadKat() {
  std::ifstream f("conformance/coinbase_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/coinbase_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse coinbase_kats.json");
  return j;
}

std::string SaltHex(uint64_t height, uint64_t index) {
  uint32_t out[12];
  specie_core::coinbase_salt_12(height, index, out);
  return HexLimbs(out);
}

}

BOOST_AUTO_TEST_SUITE(coinbase_salt_kat)

// spec: rule:cbsalt
BOOST_AUTO_TEST_CASE(every_vector_reproduces) {
  const UniValue j = LoadKat();
  const UniValue& v = j["coinbase_salt"];
  BOOST_REQUIRE(v.isArray() && v.size() > 0);

  for (size_t i = 0; i < v.size(); ++i) {
    const uint64_t h = v[i]["height"].getInt<uint64_t>();
    const uint64_t idx = v[i]["index"].getInt<uint64_t>();
    BOOST_CHECK_MESSAGE(
        SaltHex(h, idx) == v[i]["salt"].get_str(),
        "vector " << i << " (height=" << h << ", index=" << idx
                  << "): the recomputed salt must match — "
                     "this value is never transmitted, so a drift here is an unreconcilable disagreement between "
                     "implementations rather than a bad field on the wire");
  }
}

BOOST_AUTO_TEST_CASE(height_and_index_are_not_interchangeable) {
  BOOST_CHECK_MESSAGE(
      SaltHex(1, 0) != SaltHex(0, 1),
      "h2([1,0^11],[0,0^11]) must differ from h2([0,0^11],[1,0^11]) — if the derivation were symmetric in "
      "its two arguments, a transposed (height,index) would be undetectable");

  BOOST_CHECK(SaltHex(7, 0) != SaltHex(7, 1));
  BOOST_CHECK(SaltHex(7, 0) != SaltHex(8, 0));
}

BOOST_AUTO_TEST_CASE(node_coinbase_salt_matches_the_vendored_gate_across_the_p_boundary) {
  constexpr uint64_t P = 0x7F000001ull;
  auto node_salt = [](uint64_t h, uint32_t idx) {
    const specie::tx::Word w = specie::tx::CoinbaseSalt(h, idx);
    uint32_t limbs[12];
    specie::ledger::WordFromBytes(w.data(), limbs);
    return HexLimbs(limbs);
  };
  const uint64_t heights[] = {
      0,
      1,
      7,
      128,
      1'000'000,
      P - 1,
      P,
      P + 5,
      3'000'000'000ull,
  };
  for (uint64_t h : heights) {
    for (uint32_t idx : {0u, 1u, 3u}) {
      BOOST_CHECK_MESSAGE(node_salt(h, idx) == SaltHex(h, idx),
                          "tx::CoinbaseSalt must equal the vendored coinbase_salt_12 at height="
                              << h << " index=" << idx
                              << " — a mismatch is CoinbaseBadSalt at that height, i.e. a chain halt");
    }
  }
}

BOOST_AUTO_TEST_SUITE_END()
