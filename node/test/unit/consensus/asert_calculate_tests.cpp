// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for CalculateASERT, the ASERT difficulty kernel, across overflow, ramp and underflow.
// CalculateASERT follows the BCH aserti3-2d reference but does its intermediate math in 512
// bits, so it must handle the overflow regime that BCH's powLimit assumption excludes.
// calculate_asert_overflow_and_ramp covers steady, halving and doubling, the ramp up to
// powLimit, and a vector table of overflow, clamp and underflow-to-minimum-target cases (BCH's
// pow_tests vectors, run against BCH's powLimit since the expected values are pinned to it).
// arith_uint512_used_surface checks the 512-bit operations the kernel uses, including the
// overflow-detection identity (x<<s)>>s == x.

#include "chainstate/pow.hpp"
#include "chainstate/arith_uint512.hpp"
#include <arith_uint256.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <vector>

using specie::consensus::CalculateASERT;

namespace {
arith_uint256 A256(const char* hex) {
  return UintToArith256(uint256::FromHex(hex).value());
}

constexpr int64_t SPACING = 600;
constexpr int64_t HALFLIFE = 2 * 24 * 3600;
constexpr int64_t PARENT_TIME_DIFF = 600;
}

BOOST_AUTO_TEST_SUITE(asert_calculate)

BOOST_AUTO_TEST_CASE(calculate_asert_overflow_and_ramp) {
  const arith_uint256 powLimit = A256("00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff");
  const uint32_t powLimit_nBits = powLimit.GetCompact();
  arith_uint256 initialTarget = powLimit >> 4;
  int64_t height = 0;

  arith_uint256 nextTarget =
      CalculateASERT(initialTarget, SPACING, PARENT_TIME_DIFF + 600, ++height, powLimit, HALFLIFE);
  BOOST_CHECK(nextTarget == initialTarget);

  nextTarget = CalculateASERT(initialTarget, SPACING, PARENT_TIME_DIFF + 600 + 300, ++height, powLimit, HALFLIFE);
  BOOST_CHECK(nextTarget < initialTarget);

  arith_uint256 prevTarget = nextTarget;
  nextTarget = CalculateASERT(initialTarget, SPACING, PARENT_TIME_DIFF + 600 + 300 + 900, ++height, powLimit, HALFLIFE);
  BOOST_CHECK(nextTarget > prevTarget);
  BOOST_CHECK(nextTarget == initialTarget);

  prevTarget = nextTarget;
  nextTarget = CalculateASERT(prevTarget, SPACING, PARENT_TIME_DIFF + 288 * 1200, 288, powLimit, HALFLIFE);
  BOOST_CHECK(nextTarget == prevTarget * 2);

  prevTarget = nextTarget;
  nextTarget = CalculateASERT(prevTarget, SPACING, PARENT_TIME_DIFF + 288 * 0, 288, powLimit, HALFLIFE);
  BOOST_CHECK(nextTarget == prevTarget / 2);
  BOOST_CHECK(nextTarget == initialTarget);

  for (size_t k = 0; k < 3; k++) {
    prevTarget = nextTarget;
    nextTarget = CalculateASERT(prevTarget, SPACING, PARENT_TIME_DIFF + 288 * 1200, 288, powLimit, HALFLIFE);
    BOOST_CHECK(nextTarget == prevTarget * 2);
    BOOST_CHECK(nextTarget < powLimit);
    BOOST_CHECK(nextTarget.GetCompact() != powLimit_nBits);
  }
  prevTarget = nextTarget;
  nextTarget = CalculateASERT(prevTarget, SPACING, PARENT_TIME_DIFF + 288 * 1200, 288, powLimit, HALFLIFE);
  BOOST_CHECK(nextTarget == prevTarget * 2);
  BOOST_CHECK(nextTarget.GetCompact() == powLimit_nBits);

  nextTarget = CalculateASERT(prevTarget, SPACING, PARENT_TIME_DIFF + 512 * 144 * 600, 0, powLimit, HALFLIFE);
  BOOST_CHECK(nextTarget.GetCompact() == powLimit_nBits);

  nextTarget = CalculateASERT(powLimit, SPACING, 0, 2 * (256 - 33) * 144, powLimit, HALFLIFE);
  BOOST_CHECK_EQUAL(nextTarget.GetCompact(), arith_uint256(1).GetCompact());

  struct calc_params {
    arith_uint256 refTarget;
    int64_t timeDiff;
    int64_t heightDiff;
    arith_uint256 expectedTarget;
    uint32_t expectednBits;
  };
  const arith_uint256 SINGLE_300_TARGET = A256("00000000ffb1ffffffffffffffffffffffffffffffffffffffffffffffffffff");
  const arith_uint256 FUNNY_REF_TARGET = A256("000000008000000000000000000fffffffffffffffffffffffffffffffffffff");
  const std::vector<calc_params> calculate_args = {
      {powLimit, 0, 2 * 144, powLimit >> 1, 0x1c7fffff},
      {powLimit, 0, 4 * 144, powLimit >> 2, 0x1c3fffff},
      {powLimit >> 1, 0, 2 * 144, powLimit >> 2, 0x1c3fffff},
      {powLimit >> 2, 0, 2 * 144, powLimit >> 3, 0x1c1fffff},
      {powLimit >> 3, 0, 2 * 144, powLimit >> 4, 0x1c0fffff},
      {powLimit, 0, 2 * (256 - 34) * 144, arith_uint256(3), 0x01030000},
      {powLimit, 0, 2 * (256 - 34) * 144 + 119, arith_uint256(3), 0x01030000},
      {powLimit, 0, 2 * (256 - 34) * 144 + 120, arith_uint256(2), 0x01020000},
      {powLimit, 0, 2 * (256 - 33) * 144 - 1, arith_uint256(2), 0x01020000},
      {powLimit, 0, 2 * (256 - 33) * 144, arith_uint256(1), 0x01010000},
      {powLimit, 0, 2 * (256 - 32) * 144, arith_uint256(1), 0x01010000},
      {arith_uint256(1), 0, 2 * (256 - 32) * 144, arith_uint256(1), 0x01010000},
      {powLimit, 2 * (512 - 32) * 144, 0, powLimit, powLimit_nBits},
      {arith_uint256(1), (512 - 64) * 144 * 600, 0, powLimit, powLimit_nBits},
      {powLimit, 300, 1, SINGLE_300_TARGET, 0x1d00ffb1},
      {FUNNY_REF_TARGET, 600 * 2 * 33 * 144, 0, powLimit, powLimit_nBits},
      {arith_uint256(1), 600 * 2 * 256 * 144, 0, powLimit, powLimit_nBits},
  };
  for (const auto& v : calculate_args) {
    const arith_uint256 got =
        CalculateASERT(v.refTarget, SPACING, PARENT_TIME_DIFF + v.timeDiff, v.heightDiff, powLimit, HALFLIFE);
    BOOST_CHECK_MESSAGE(got == v.expectedTarget && got.GetCompact() == v.expectednBits,
                        "refTarget=" << v.refTarget.GetHex() << " timeDiff=" << v.timeDiff
                                     << " heightDiff=" << v.heightDiff << " -> got=" << got.GetHex() << " (nBits 0x"
                                     << std::hex << got.GetCompact() << ") want=" << v.expectedTarget.GetHex()
                                     << " (nBits 0x" << v.expectednBits << ")");
  }

  {
    const arith_uint256 got =
        CalculateASERT(powLimit, SPACING, PARENT_TIME_DIFF + (600 * 2 * 224 * 144 - 1), 0, powLimit, HALFLIFE);
    const arith_uint256 bch_256bit_artifact = arith_uint256(0xffff8) << 204;
    BOOST_CHECK_MESSAGE(got == powLimit && got != bch_256bit_artifact,
                        "Specie 512-bit ASERT clamps the 256-bit overflow-detection corner to powLimit (BCH artifact = "
                            << bch_256bit_artifact.GetHex() << "); got=" << got.GetHex());
  }
}

BOOST_AUTO_TEST_CASE(arith_uint512_used_surface) {
  const arith_uint256 zero = arith_uint256(0);
  const arith_uint256 one = arith_uint256(1);
  const arith_uint256 maxU256 = ~arith_uint256(0);
  const arith_uint256 powLimit = A256("00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff");
  const arith_uint256 mixed = A256("0123456789abcdeffedcba98765432100f1e2d3c4b5a69788796a5b4c3d2e1f0");

  for (const arith_uint256& x : {zero, one, maxU256, powLimit, mixed}) {
    BOOST_CHECK_MESSAGE(NarrowTo256(WidenTo512(x)) == x, "widen/narrow round-trip: " << x.GetHex());
  }

  arith_uint512 prod = WidenTo512(one << 255);
  prod *= 4u;
  BOOST_CHECK_MESSAGE(prod > WidenTo512(maxU256), "2^255*4 exceeds 2^256-1 (no 256-bit truncation)");
  BOOST_CHECK_MESSAGE(NarrowTo256(prod >> 2) == (one << 255), "shifting the product back recovers 2^255");

  const arith_uint512 hi = WidenTo512(one << 200) << 100;
  BOOST_CHECK_MESSAGE(NarrowTo256(hi) == zero, "2^300 has zero low-256 bits");
  BOOST_CHECK_MESSAGE((hi >> 100) == WidenTo512(one << 200), ">>100 undoes <<100 when no bits were lost");

  const arith_uint512 near_top = WidenTo512(one << 255) << 250;
  BOOST_CHECK_MESSAGE(((near_top << 6) >> 6) == near_top, "<<6 (→2^511) fits in 512 bits → identity holds");
  BOOST_CHECK_MESSAGE(((near_top << 7) >> 7) != near_top,
                      "<<7 (→2^512) overflows 512 bits → identity breaks (detected)");
}

BOOST_AUTO_TEST_SUITE_END()
