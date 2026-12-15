// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Pins specie_payload::payload_root (the RFC-6962 Merkle tree hash behind payloadRoot) against
// the tree-shape vectors in conformance/payload_kats.json.
// The expected roots are read from the file's `vectors` array, not copied into C++ constants, so a
// re-vendored KAT cannot leave this test green against a stale snapshot.
// Leaf i is 32 bytes, each equal to i+1, so the test pins the tree shape over opaque leaves
// (n=0,1,2,3,4,7; 3 and 7 exercise the odd largest-power-of-two split).
// The per-item body-leaf byte format is checked in payload_body_vector_tests.

#include <consensus/payload.hpp>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {
std::string ToHex(const specie_payload::Hash& h) {
  static const char* k = "0123456789abcdef";
  std::string s;
  for (uint8_t b : h) {
    s.push_back(k[b >> 4]);
    s.push_back(k[b & 0xf]);
  }
  return s;
}
std::vector<std::vector<uint8_t>> Leaves(int n) {
  std::vector<std::vector<uint8_t>> v;
  for (int i = 0; i < n; ++i)
    v.push_back(std::vector<uint8_t>(32, (uint8_t)(i + 1)));
  return v;
}
}

BOOST_AUTO_TEST_SUITE(payload_kat)

// spec: def:payload
BOOST_AUTO_TEST_CASE(payload_root_matches_conformance_kats) {
  std::ifstream f("conformance/payload_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/payload_kats.json (run from repo root)");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse payload_kats.json");

  const UniValue& vectors = j["vectors"];
  BOOST_REQUIRE_MESSAGE(vectors.isArray() && vectors.size() > 0, "payload_kats.json has a non-empty `vectors` array");
  BOOST_CHECK_MESSAGE(vectors.size() == 6, "payload_kats.json::vectors has exactly 6 tree-shape vectors");

  bool saw_odd_split = false;
  for (size_t i = 0; i < vectors.size(); ++i) {
    const UniValue& v = vectors[i];
    const int n = v["n_leaves"].getInt<int>();
    const std::string want = v["root"].get_str();
    const auto got = specie_payload::payload_root(Leaves(n));
    BOOST_CHECK_MESSAGE(ToHex(got) == want, "n_leaves=" << n << " got=" << ToHex(got) << " want=" << want);
    if (n == 3 || n == 7)
      saw_odd_split = true;
  }
  BOOST_CHECK_MESSAGE(
      saw_odd_split,
      "the corpus must retain an odd-split case (n=3 or n=7) — the largest-power-of-two promotion is the "
      "shape a naive Bitcoin-duplication MTH would get wrong");
}

BOOST_AUTO_TEST_SUITE_END()
