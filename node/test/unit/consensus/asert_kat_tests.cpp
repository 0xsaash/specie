// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the ASERT difficulty algorithm byte for byte against
// conformance/difficulty_kats.json. Each vector gives a height and parent time with the
// expected nbits and 256-bit target; the target for block h is computed from its parent
// (height h-1) relative to the anchor. There is no offset term, so an on-schedule chain
// reproduces the anchor exactly. As the header validation wires it: time_diff = parent_time -
// anchor_time + spacing and height_diff = (h-1) - anchor_height. A second case checks that
// compact (nbits) decoding at the PoW-ceiling boundaries matches the KATs.

#include "chainstate/pow.hpp"
#include "chainstate/chainparams.hpp"
#include "chainstate/consensus_graft.hpp"
#include <arith_uint256.h>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>

namespace {
uint32_t ParseHex32(const std::string& s) {
  return (uint32_t)std::stoul(s, nullptr, 16);
}
}

BOOST_AUTO_TEST_SUITE(asert_kat)

BOOST_AUTO_TEST_CASE(calculate_asert_matches_conformance_kats) {
  std::ifstream f("conformance/difficulty_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/difficulty_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse difficulty_kats.json");

  const int64_t spacing = j["interval_seconds"].getInt<int64_t>();
  const int64_t halflife = j["halflife_seconds"].getInt<int64_t>();
  const UniValue& anchor = j["anchor"];
  const int64_t anchor_h = anchor["height"].getInt<int64_t>();
  const int64_t anchor_t = anchor["time"].getInt<int64_t>();
  const arith_uint256 refTarget = arith_uint256().SetCompact(ParseHex32(anchor["target_nbits"].get_str()));
  const arith_uint256 powLimit = arith_uint256(1) << 232;

  const UniValue& vectors = j["vectors"];
  BOOST_REQUIRE_MESSAGE(vectors.size() > 0, "difficulty_kats has vectors");
  for (size_t i = 0; i < vectors.size(); ++i) {
    const UniValue& v = vectors[i];
    const std::string name = v["name"].get_str();
    const int64_t h = v["height"].getInt<int64_t>();
    const int64_t parent_time = v["parent_time"].getInt<int64_t>();
    const uint32_t want_nbits = ParseHex32(v["nbits"].get_str());
    const std::string want_target = v["target"].get_str();

    const int64_t nTimeDiff = parent_time - anchor_t + spacing;
    const int64_t nHeightDiff = (h - 1) - anchor_h;

    const arith_uint256 got =
        specie::consensus::CalculateASERT(refTarget, spacing, nTimeDiff, nHeightDiff, powLimit, halflife);

    BOOST_CHECK_MESSAGE(got.GetCompact() == want_nbits && got.GetHex() == want_target,
                        name << " (nbits got=" << std::hex << got.GetCompact() << " want=" << want_nbits
                             << " / target got=" << got.GetHex() << " want=" << want_target << ")");
  }
}

BOOST_AUTO_TEST_CASE(compact_decode_boundaries_match_conformance_kats) {
  std::ifstream f("conformance/difficulty_kats.json");
  BOOST_REQUIRE(f.good());
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE(j.read(ss.str()));
  const UniValue& vectors = j["nbits_decode"]["vectors"];
  BOOST_REQUIRE(vectors.isArray() && !vectors.empty());

  const auto mainnet = specie::chainstate::ChainParams::CreateMainNet();
  const auto testnet = specie::chainstate::ChainParams::CreateTestNet();
  const arith_uint256 pow_limit = UintToArith256(mainnet->GetConsensus().powLimit);
  BOOST_REQUIRE_MESSAGE(pow_limit == arith_uint256(1) << 232,
                        "mainnet PoW ceiling changed: re-audit the exponent-33/34 decoder equivalence");
  BOOST_REQUIRE_MESSAGE(UintToArith256(testnet->GetConsensus().powLimit) == pow_limit,
                        "testnet PoW ceiling changed: re-audit the exponent-33/34 decoder equivalence");
  unsigned accepted = 0, rejected = 0;
  for (size_t i = 0; i < vectors.size(); ++i) {
    const UniValue& v = vectors[i];
    const std::string name = v["name"].get_str();
    const uint32_t bits = ParseHex32(v["nbits"].get_str());
    const arith_uint256 target = specie::consensus::GetTargetFromBits(bits);
    if (v["rejected"].isBool() && v["rejected"].get_bool()) {
      ++rejected;
      BOOST_CHECK_MESSAGE(target == 0 || target > pow_limit,
                          name << ": node accepts a target within the configured PoW ceiling");
    } else {
      ++accepted;
      BOOST_CHECK_MESSAGE(target.GetHex() == v["target"].get_str(),
                          name << ": compact decode differs from the exported target");
    }
  }
  BOOST_CHECK(accepted > 0 && rejected > 0);
}

// The production wiring (anchor lookup inputs, time and height offsets) must reproduce every KAT.
BOOST_AUTO_TEST_CASE(required_bits_for_header_matches_conformance_kats) {
  std::ifstream f("conformance/difficulty_kats.json");
  BOOST_REQUIRE(f.good());
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE(j.read(ss.str()));

  const auto mainnet = specie::chainstate::ChainParams::CreateMainNet();
  const auto& c = mainnet->GetConsensus();
  const UniValue& anchor = j["anchor"];
  const int64_t anchor_h = anchor["height"].getInt<int64_t>();
  const int64_t anchor_t = anchor["time"].getInt<int64_t>();
  const uint32_t anchor_nbits = ParseHex32(anchor["target_nbits"].get_str());
  BOOST_REQUIRE_EQUAL(c.nASERTAnchorHeight, anchor_h);
  BOOST_REQUIRE_EQUAL(c.nPowTargetSpacing, j["interval_seconds"].getInt<int64_t>());
  BOOST_REQUIRE_EQUAL(c.nASERTHalfLife, j["halflife_seconds"].getInt<int64_t>());
  // The anchor block's own nBits is the ceiling, since its parent is below the anchor height.
  BOOST_REQUIRE_EQUAL(UintToArith256(c.powLimit).GetCompact(), anchor_nbits);
  BOOST_REQUIRE_EQUAL(anchor_nbits, 0x1e010000u);

  const UniValue& vectors = j["vectors"];
  BOOST_REQUIRE(vectors.size() > 0);
  for (size_t i = 0; i < vectors.size(); ++i) {
    const UniValue& v = vectors[i];
    const int64_t h = v["height"].getInt<int64_t>();
    const int64_t parent_time = v["parent_time"].getInt<int64_t>();
    const uint32_t want = ParseHex32(v["nbits"].get_str());
    const uint32_t got =
        specie::chainstate::RequiredBitsForHeader(*mainnet, h - 1, parent_time, anchor_h, anchor_nbits, anchor_t);
    BOOST_CHECK_MESSAGE(got == want, v["name"].get_str() << ": got " << std::hex << got << " want " << want);
  }
}

BOOST_AUTO_TEST_SUITE_END()
