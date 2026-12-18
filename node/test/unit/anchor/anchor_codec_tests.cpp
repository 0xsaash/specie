// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unit tests for the Bitcoin-anchor OP_RETURN codec (anchor.h): round trip and strict rejection.
// A golden vector pins the byte-exact wire format: script = 6a 2d || "SPCA" || version 1 ||
// LE64(height) || 32-byte id, with a 45-byte payload (spec: def:btcanchor).
// Malformed payloads and scripts (wrong magic, version or length, extra ops, non-anchor pushes, and a
// non-minimal OP_PUSHDATA1 push) must all decode to nothing.
// A final case checks that what the publisher hands bitcoind decodes back to the same anchor.
// Pure and deterministic; needs no Bitcoin node.

#include "anchor/anchor.h"

#include <script/script.h>
#include <uint256.h>
#include <util/strencodings.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <string>
#include <vector>

using namespace specie::anchor;

namespace {
// Returns a 32-byte anchor id of consecutive byte values starting at fill.
AnchorId Id(uint8_t fill) {
  AnchorId r{};
  for (int i = 0; i < 32; ++i)
    r[i] = static_cast<uint8_t>(fill + i);
  return r;
}
}

BOOST_AUTO_TEST_SUITE(anchor_codec)

// spec: def:btcanchor
static constexpr const char* kGoldenPayloadHex = "5350434101"
                                                 "efcdab8967452301"
                                                 "404142434445464748494a4b4c4d4e4f"
                                                 "505152535455565758595a5b5c5d5e5f";
static constexpr const char* kGoldenScriptHex = "6a2d"
                                                "5350434101efcdab8967452301"
                                                "404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f";

BOOST_AUTO_TEST_CASE(golden_vector) {
  const uint64_t H = 0x0123456789abcdefull;
  const AnchorId id = Id(0x40);

  BOOST_CHECK_EQUAL(HexStr(EncodeAnchorPayload(H, id)), std::string(kGoldenPayloadHex));
  BOOST_CHECK_EQUAL(HexStr(EncodeAnchorScript(H, id)), std::string(kGoldenScriptHex));

  BOOST_CHECK_EQUAL(std::string(kGoldenPayloadHex).size(), 45u * 2);
  BOOST_CHECK_EQUAL(ANCHOR_PAYLOAD_SIZE, 45u);

  const auto raw = ParseHex(kGoldenScriptHex);
  const CScript s(raw.begin(), raw.end());
  const auto a = DecodeAnchorFromScript(s);
  BOOST_REQUIRE(a.has_value());
  BOOST_CHECK(a->height == H && a->id == id);
}

BOOST_AUTO_TEST_CASE(script_round_trip) {
  const uint64_t H = 0x0123456789abcdefull;
  const AnchorId R = Id(0x40);
  const CScript s = EncodeAnchorScript(H, R);

  BOOST_CHECK_MESSAGE(s.size() >= 2 && *s.begin() == OP_RETURN, "anchor script starts with OP_RETURN");
  BOOST_CHECK_MESSAGE(s.IsUnspendable(), "anchor script is unspendable (OP_RETURN)");

  const auto a = DecodeAnchorFromScript(s);
  BOOST_REQUIRE_MESSAGE(a.has_value(), "decode a well-formed anchor script");
  BOOST_CHECK_MESSAGE(a->height == H, "height survives the round-trip");
  BOOST_CHECK_MESSAGE(a->id == R, "id survives the round-trip");
}

BOOST_AUTO_TEST_CASE(payload_shape) {
  const auto p = EncodeAnchorPayload(1, Id(0x11));
  BOOST_REQUIRE_EQUAL(p.size(), ANCHOR_PAYLOAD_SIZE);
  BOOST_CHECK(p[0] == 'S' && p[1] == 'P' && p[2] == 'C' && p[3] == 'A');
  BOOST_CHECK_EQUAL(p[4], ANCHOR_VERSION);
  BOOST_CHECK_EQUAL(p[ANCHOR_HEIGHT_OFF], 1);
  const auto a = DecodeAnchorPayload(p);
  BOOST_REQUIRE(a.has_value());
  BOOST_CHECK_EQUAL(a->height, 1u);
  BOOST_CHECK(a->id == Id(0x11));
}

BOOST_AUTO_TEST_CASE(strict_rejects) {
  {
    auto p = EncodeAnchorPayload(5, Id(0x22));
    p[0] = 'X';
    BOOST_CHECK(!DecodeAnchorPayload(p).has_value());
  }
  {
    auto p = EncodeAnchorPayload(5, Id(0x22));
    p[4] = 0xFF;
    BOOST_CHECK(!DecodeAnchorPayload(p).has_value());
  }
  {
    auto p = EncodeAnchorPayload(5, Id(0x22));
    p.pop_back();
    BOOST_CHECK(!DecodeAnchorPayload(p).has_value());
  }
  {
    auto p = EncodeAnchorPayload(5, Id(0x22));
    p.push_back(0);
    BOOST_CHECK(!DecodeAnchorPayload(p).has_value());
  }

  {
    CScript s;
    s << OP_1;
    s << EncodeAnchorPayload(5, Id(0x22));
    BOOST_CHECK(!DecodeAnchorFromScript(s).has_value());
  }
  {
    CScript s;
    s << OP_RETURN;
    BOOST_CHECK(!DecodeAnchorFromScript(s).has_value());
  }
  {
    CScript s;
    s << OP_RETURN << EncodeAnchorPayload(5, Id(0x22)) << OP_1;
    BOOST_CHECK(!DecodeAnchorFromScript(s).has_value());
  }
  {
    CScript s;
    s << OP_RETURN << std::vector<uint8_t>{0xde, 0xad, 0xbe, 0xef};
    BOOST_CHECK(!DecodeAnchorFromScript(s).has_value());
  }
  // spec: def:btcanchor
  {
    auto p = EncodeAnchorPayload(5, Id(0x22));
    // A well-formed payload behind OP_PUSHDATA1 must be rejected: the format mandates the minimal
    // direct push (6a 2d), so the on-chain prefix differs.
    std::vector<uint8_t> raw{0x6a, 0x4c, static_cast<uint8_t>(ANCHOR_PAYLOAD_SIZE)};
    raw.insert(raw.end(), p.begin(), p.end());
    CScript s(raw.begin(), raw.end());
    BOOST_CHECK(!DecodeAnchorFromScript(s).has_value());
  }
}

BOOST_AUTO_TEST_CASE(producer_consumer_wire_binding) {
  const uint64_t H = 4242;
  const AnchorId R = Id(0x77);

  const std::vector<uint8_t> payload = EncodeAnchorPayload(H, R);
  const CScript from_bitcoind = CScript() << OP_RETURN << payload;

  BOOST_CHECK_MESSAGE(from_bitcoind == EncodeAnchorScript(H, R),
                      "bitcoind's OP_RETURN(data) == EncodeAnchorScript (producer wire is canonical)");

  const auto a = DecodeAnchorFromScript(from_bitcoind);
  BOOST_REQUIRE_MESSAGE(a.has_value(), "consumer decodes the producer's on-chain script");
  BOOST_CHECK(a->height == H && a->id == R);
}

BOOST_AUTO_TEST_CASE(per_network_magic_roundtrip_and_isolation) {
  const uint64_t H = 777;
  const AnchorId R = Id(0x55);

  BOOST_CHECK(AnchorMagicForNetwork("main") == ANCHOR_MAGIC_MAINNET);
  BOOST_CHECK(AnchorMagicForNetwork("mainnet") == ANCHOR_MAGIC_MAINNET);
  BOOST_CHECK(AnchorMagicForNetwork("test") == ANCHOR_MAGIC_TESTNET);
  BOOST_CHECK(AnchorMagicForNetwork("testnet") == ANCHOR_MAGIC_TESTNET);
  BOOST_CHECK(AnchorMagicForNetwork("testnet4") == ANCHOR_MAGIC_TESTNET);
  BOOST_CHECK(AnchorMagicForNetwork("regtest") == ANCHOR_MAGIC_REGTEST);
  BOOST_CHECK(!AnchorMagicForNetwork("").has_value());
  BOOST_CHECK(!AnchorMagicForNetwork("signet").has_value());

  const CScript s_main = EncodeAnchorScript(H, R, ANCHOR_MAGIC_MAINNET);
  const CScript s_test = EncodeAnchorScript(H, R, ANCHOR_MAGIC_TESTNET);
  const CScript s_reg = EncodeAnchorScript(H, R, ANCHOR_MAGIC_REGTEST);

  BOOST_CHECK(DecodeAnchorFromScript(s_main, ANCHOR_MAGIC_MAINNET).has_value());
  BOOST_CHECK(!DecodeAnchorFromScript(s_main, ANCHOR_MAGIC_TESTNET).has_value());
  BOOST_CHECK(!DecodeAnchorFromScript(s_main, ANCHOR_MAGIC_REGTEST).has_value());

  BOOST_CHECK(DecodeAnchorFromScript(s_test, ANCHOR_MAGIC_TESTNET).has_value());
  BOOST_CHECK(!DecodeAnchorFromScript(s_test, ANCHOR_MAGIC_MAINNET).has_value());

  BOOST_CHECK(DecodeAnchorFromScript(s_reg, ANCHOR_MAGIC_REGTEST).has_value());
  BOOST_CHECK(!DecodeAnchorFromScript(s_reg, ANCHOR_MAGIC_MAINNET).has_value());
}

BOOST_AUTO_TEST_SUITE_END()
