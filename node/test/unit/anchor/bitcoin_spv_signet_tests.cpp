// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the SPV primitives against real Bitcoin signet headers, hardcoded as an offline KAT.
// Anchoring runs against signet, which retargets exactly like mainnet, so the SPV header chain needs
// no special rule (testnet3's min-difficulty rule is not implemented in SpvHeaderChain::ExpectedBits).
// The vectors straddle a real retarget boundary at height 316512: blocks 314496 (first of the closing
// period), 316511 (its last) and 316512 (the boundary block, whose bits are the expected answer).
// Difficulty actually changes across the boundary, so returning the parent's bits would fail.
// At the signet pow limit itself, both 4x clamps give exact results: the limit times the longest
// clamped timespan still fits in 256 bits.

#include "anchor/bitcoin_spv.h"
#include "anchor/spv_chain.h"

#include <uint256.h>
#include <util/strencodings.h>

#include <boost/test/unit_test.hpp>

#include <span>

using namespace specie::spv;

namespace {
BtcHeader ParseHdr(const char* hex80) {
  const auto b = ParseHex(hex80);
  return BtcHeaderFromBytes(std::span<const uint8_t>(b.data(), b.size())).value();
}
uint256 U(const char* display_hex) {
  return uint256::FromHex(display_hex).value();
}

uint256 SignetPowLimit() {
  return U("00000377ae000000000000000000000000000000000000000000000000000000");
}

constexpr const char* kFirst =
    "00000020a43a70691012662f7448f8e9c8bcb8625bf3be3061407ec86a1343c7020000007a92cf055f0e101177a485fa4b"
    "9c9b87a43ec815475f51b5f8ad7072aff76e7f45b7626aead6141dd916df45";
constexpr const char* kLast =
    "00000020e47d64f2f9c2eb97cd32ea1efa3214282f55224745f79c13dcd036240c000000391fb6b3465f647d29090c478e"
    "6a293c2b6395ab862e83b38dcd89b286c25c475ccc746aead6141de8b4c415";
constexpr const char* kBoundary =
    "000000204afc53d2a74991e0dc5d56a94d22723b00e9d51bd90f37b4eddffee808000000adda1d6dd3ea20488eb8bf2182"
    "cb4c938dbc2b9127344bd5ddecf44ed0035050bad0746a9f6a141d6b8c620b";
}

BOOST_AUTO_TEST_SUITE(bitcoin_spv_signet)

BOOST_AUTO_TEST_CASE(real_signet_headers_hash_and_pass_pow) {
  const BtcHeader first = ParseHdr(kFirst), last = ParseHdr(kLast), boundary = ParseHdr(kBoundary);

  BOOST_CHECK(first.Hash() == U("00000011945267d5ab1dc59d046e7729eac2e0b1c297e2d9e9b999f072f8e10e"));
  BOOST_CHECK(last.Hash() == U("00000008e8fedfedb4370fd91bd5e9003b72224da9565ddce09149a7d253fc4a"));
  BOOST_CHECK(boundary.Hash() == U("0000000ec33142547e1bba30810e67795b0f0ad8c95fcba23d2908f331c1b9de"));

  BOOST_CHECK(boundary.hashPrev == last.Hash());

  for (const auto& h : {first, last, boundary})
    BOOST_CHECK_MESSAGE(CheckHeaderPoW(h, SignetPowLimit()), "real signet PoW must pass the signet bound");

  BOOST_CHECK_MESSAGE(
      !CheckHeaderPoW(last, MainnetPowLimit()),
      "a signet header must FAIL the mainnet bound — if it passed, the powLimit argument would be doing "
      "nothing and this whole KAT would be vacuous");
}

BOOST_AUTO_TEST_CASE(signet_retargets_exactly_like_mainnet) {
  const BtcHeader first = ParseHdr(kFirst), last = ParseHdr(kLast), boundary = ParseHdr(kBoundary);

  BOOST_CHECK_MESSAGE(first.bits == last.bits,
                      "bits are constant within a retarget period on signet, as ExpectedBits requires off-boundary");
  BOOST_REQUIRE_MESSAGE(
      boundary.bits != last.bits,
      "this vector must straddle a REAL difficulty change, else it cannot distinguish a correct retarget "
      "from simply echoing the parent's bits");

  const uint32_t got = CalcNextWorkRequired(last.bits, last.time, first.time, SignetPowLimit());
  BOOST_CHECK_MESSAGE(
      got == boundary.bits,
      "our retarget must reproduce the bits the real signet chain actually adopted at height 316512: got 0x"
          << std::hex << got << " want 0x" << boundary.bits);
}

BOOST_AUTO_TEST_CASE(retarget_at_the_signet_pow_limit_is_exact) {
  const int64_t t0 = 1'700'000'000;
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x1e0377ae, t0 + 1, t0, SignetPowLimit()), 0x1e00ddebu);
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x1e0377ae, t0 + 100'000'000, t0, SignetPowLimit()), 0x1e0377aeu);
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x1e00ddeb, t0 + 100'000'000, t0, SignetPowLimit()), 0x1e0377acu);
}

BOOST_AUTO_TEST_SUITE_END()
