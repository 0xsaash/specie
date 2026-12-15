// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Runs the header known-answer vectors in conformance/header_kats.json against the node. For
// each 292-byte vector it checks: serialize round-trip, the Poseidon2 PoW precommit
// pow_digest, the block identifier (the Blake3 combiner over the header prefix and pow_digest,
// def:pow, not Blake3(pow_digest) alone), the sha256 of the PoW-committed prefix, and nBits to
// target decoding. A reject_noncanonical vector instead checks that the canonicality gate
// refuses the header: no PoW words, digest or hash, and a null block id.

#include "chainstate/block.hpp"
#include "chainstate/blake3_pow.hpp"

#include <uint256.h>
#include <arith_uint256.h>
#include <crypto/sha256.h>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <array>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {
std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> b(h.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = std::stoi(h.substr(2 * i, 2), nullptr, 16);
  return b;
}
std::string ToHex(const uint8_t* p, size_t n) {
  static const char* k = "0123456789abcdef";
  std::string s;
  for (size_t i = 0; i < n; ++i) {
    s.push_back(k[p[i] >> 4]);
    s.push_back(k[p[i] & 0xf]);
  }
  return s;
}
std::string DigestHex(const std::array<uint32_t, 12>& d) {
  uint8_t buf[48];
  for (int i = 0; i < 12; ++i) {
    uint32_t x = d[i];
    buf[4 * i] = x & 0xff;
    buf[4 * i + 1] = (x >> 8) & 0xff;
    buf[4 * i + 2] = (x >> 16) & 0xff;
    buf[4 * i + 3] = (x >> 24) & 0xff;
  }
  return ToHex(buf, 48);
}
}

BOOST_AUTO_TEST_SUITE(header_kat)

BOOST_AUTO_TEST_CASE(header_facets_match_conformance_kats) {
  std::ifstream f("conformance/header_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/header_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse header_kats.json");
  BOOST_CHECK_MESSAGE(j["header_bytes"].getInt<int>() == static_cast<int>(CBlockHeader::HEADER_SIZE),
                      "header_bytes == HEADER_SIZE (292)");

  const UniValue& vectors = j["vectors"];
  BOOST_REQUIRE_MESSAGE(vectors.size() == 5, "header_kats has exactly 5 vectors (4 ok + 1 reject)");
  int reject_vectors = 0, ok_vectors = 0, non_genesis_vectors = 0;
  for (size_t vi = 0; vi < vectors.size(); ++vi) {
    const UniValue& v = vectors[vi];
    const std::string name = v["name"].get_str();
    const std::string expect = v.exists("expect") ? v["expect"].get_str() : std::string("ok");
    const auto bytes = FromHex(v["header_hex"].get_str());
    BOOST_CHECK_MESSAGE(bytes.size() == CBlockHeader::HEADER_SIZE, name + ": header_hex is 292 bytes");

    CBlockHeader h;
    BOOST_REQUIRE_MESSAGE(h.Deserialize(bytes.data(), bytes.size()), name + ": Deserialize ok");

    const auto ser = h.Serialize();
    BOOST_CHECK_MESSAGE(ToHex(ser.data(), ser.size()) == v["header_hex"].get_str(),
                        name + ": Serialize round-trips header_hex");

    if (expect == "reject_noncanonical") {
      ++reject_vectors;
      BOOST_CHECK_MESSAGE(!specie::crypto::PowWords(h).has_value(), name + ": PowWords refuses (limb >= p)");
      BOOST_CHECK_MESSAGE(!specie::crypto::PowDigest(h).has_value(), name + ": PowDigest refuses");
      BOOST_CHECK_MESSAGE(!specie::crypto::PowHash(h).has_value(), name + ": PowHash refuses");
      BOOST_CHECK_MESSAGE(h.GetHash().IsNull(), name + ": GetHash() is the null id for a rejected header");
      continue;
    }
    BOOST_CHECK_MESSAGE(expect == "ok", name + ": unknown expect tag '" + expect + "'");
    ++ok_vectors;
    if (!h.hashPrevBlock.IsNull() && h.nNonce != 0)
      ++non_genesis_vectors;

    const auto pd = specie::crypto::PowDigest(h);
    BOOST_REQUIRE_MESSAGE(pd.has_value(), name + ": pow_digest computes (canonical header)");
    BOOST_CHECK_MESSAGE(DigestHex(*pd) == v["pow_digest"].get_str(), name + ": pow_digest matches conformance");

    // spec: def:pow
    const auto ph = specie::crypto::PowHash(h);
    BOOST_REQUIRE_MESSAGE(ph.has_value(), name + ": PowHash computes");
    BOOST_CHECK_MESSAGE(ToHex(ph->begin(), 32) == v["identifier"].get_str(),
                        name + ": identifier = Blake3 combiner matches");
    BOOST_CHECK_MESSAGE(ToHex(h.GetHash().begin(), 32) == v["identifier"].get_str(),
                        name + ": GetHash() (derived id) IS the identifier");

    const auto pre = h.SerializePrefix();
    uint8_t pre_hash[CSHA256::OUTPUT_SIZE];
    CSHA256().Write(pre.data(), pre.size()).Finalize(pre_hash);
    BOOST_CHECK_MESSAGE(pre.size() == CBlockHeader::PREFIX_SIZE, name + ": prefix is PREFIX_SIZE (292) bytes");
    BOOST_CHECK_MESSAGE(ToHex(pre_hash, 32) == v["prefix_sha256"].get_str(), name + ": prefix_sha256 matches");

    arith_uint256 target;
    bool neg = false, over = false;
    target.SetCompact(h.nBits, &neg, &over);
    std::string got = target.GetHex();
    got = std::string(64 - got.size(), '0') + got;
    BOOST_CHECK_MESSAGE(got == v["decoded_target"].get_str(), name + ": nBits decodes to expected target");
  }
  BOOST_CHECK_MESSAGE(ok_vectors == 4, "header_kats.json must carry exactly 4 expect:ok vectors");
  BOOST_CHECK_MESSAGE(reject_vectors >= 1,
                      "header_kats.json must carry >= 1 reject_noncanonical vector (negative canonicality coverage)");
  BOOST_CHECK_MESSAGE(non_genesis_vectors >= 1, "header_kats.json must carry a non-genesis PoW parity vector");
}

BOOST_AUTO_TEST_SUITE_END()
