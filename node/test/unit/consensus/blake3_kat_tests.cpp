// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Known-answer test for the vendored portable BLAKE3 implementation.
// Every case in BLAKE3's official test_vectors.json is replayed (input[i] = i % 251) and the first
// 32 bytes of each extended-output hash must match. The empty-input digest is also pinned directly.
// This certifies the hash primitive alone; the consensus use of Blake3 over the Poseidon2 precommit
// is pinned separately by the header KAT tests.

#include <blake3.h>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {
std::string ToHex(const uint8_t* p, size_t n) {
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(n * 2);
  for (size_t i = 0; i < n; ++i) {
    s.push_back(k[p[i] >> 4]);
    s.push_back(k[p[i] & 0xf]);
  }
  return s;
}
std::vector<uint8_t> Blake3(const std::vector<uint8_t>& in) {
  blake3_hasher h;
  blake3_hasher_init(&h);
  blake3_hasher_update(&h, in.data(), in.size());
  std::vector<uint8_t> out(BLAKE3_OUT_LEN);
  blake3_hasher_finalize(&h, out.data(), out.size());
  return out;
}
}

BOOST_AUTO_TEST_SUITE(blake3_kat)

BOOST_AUTO_TEST_CASE(official_test_vectors) {
  UniValue j;
  {
    std::ifstream f("node/third_party/blake3/test_vectors.json");
    BOOST_REQUIRE_MESSAGE(bool(f), "open node/third_party/blake3/test_vectors.json");
    std::stringstream ss;
    ss << f.rdbuf();
    BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "parse test_vectors.json");
  }
  const UniValue& cases = j["cases"];
  BOOST_REQUIRE_MESSAGE(cases.isArray() && cases.size() > 0, "test_vectors.json has cases");
  for (size_t i = 0; i < cases.size(); ++i) {
    const int len = cases[i]["input_len"].getInt<int>();
    std::vector<uint8_t> in(static_cast<size_t>(len));
    for (int k = 0; k < len; ++k)
      in[static_cast<size_t>(k)] = static_cast<uint8_t>(k % 251);
    const std::string got = ToHex(Blake3(in).data(), BLAKE3_OUT_LEN);
    const std::string want = cases[i]["hash"].get_str().substr(0, 2 * BLAKE3_OUT_LEN);
    BOOST_CHECK_MESSAGE(got == want,
                        "BLAKE3(input_len=" << len << ") == official KAT (got " << got << " want " << want << ")");
  }
}

BOOST_AUTO_TEST_CASE(empty_input_digest) {
  BOOST_CHECK_EQUAL(ToHex(Blake3({}).data(), BLAKE3_OUT_LEN),
                    "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262");
}

BOOST_AUTO_TEST_SUITE_END()
