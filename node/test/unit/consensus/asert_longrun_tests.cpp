// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests ASERT difficulty adjustment over a long 1000-block synthetic chain in every timing
// regime. The kernel is pinned byte for byte by the KAT tests; this drives the same
// CalculateASERT and checks emergent behaviour: faster blocks raise difficulty monotonically,
// slower blocks lower it until it clamps at powLimit, on-target blocks hold it steady, and
// about one half-life of lead roughly doubles difficulty. It covers both adjustment
// directions, which a CPU miner that always beats the target cannot exercise.

#include "chainstate/pow.hpp"

#include <boost/test/unit_test.hpp>

#include <cstdint>

using specie::consensus::CalculateASERT;

namespace {
constexpr int64_t SPACING = 600;
constexpr int64_t HALFLIFE = 172800;
constexpr int N = 1000;

arith_uint256 target_at(const arith_uint256& anchor, const arith_uint256& powLimit, int h, int64_t actual_spacing) {
  const int64_t parent_time = static_cast<int64_t>(h - 1) * actual_spacing;
  return CalculateASERT(anchor, SPACING, parent_time, static_cast<int64_t>(h - 1), powLimit, HALFLIFE);
}
}

BOOST_AUTO_TEST_SUITE(asert_longrun)

BOOST_AUTO_TEST_CASE(fast_blocks_raise_difficulty_monotonically) {
  const arith_uint256 powLimit = arith_uint256(1) << 240;
  const arith_uint256 anchor = arith_uint256(1) << 224;
  arith_uint256 prev = anchor;
  bool strict = true;
  for (int h = 1; h <= N; ++h) {
    const arith_uint256 t = target_at(anchor, powLimit, h, 60);
    if (!(t < prev)) {
      strict = false;
      break;
    }
    prev = t;
  }
  BOOST_CHECK_MESSAGE(strict, "fast blocks -> target strictly decreases (difficulty rises) every block");
  BOOST_CHECK_MESSAGE(target_at(anchor, powLimit, N, 60) < anchor, "after 1000 fast blocks difficulty is far higher");
}

BOOST_AUTO_TEST_CASE(slow_blocks_lower_difficulty_and_clamp) {
  const arith_uint256 powLimit = arith_uint256(1) << 240;
  const arith_uint256 anchor = arith_uint256(1) << 224;
  arith_uint256 prev = target_at(anchor, powLimit, 1, 6000);
  bool nondecreasing = true, hit_cap = (prev == powLimit);
  for (int h = 2; h <= N; ++h) {
    const arith_uint256 t = target_at(anchor, powLimit, h, 6000);
    if (t < prev) {
      nondecreasing = false;
      break;
    }
    if (t == powLimit)
      hit_cap = true;
    prev = t;
  }
  BOOST_CHECK_MESSAGE(nondecreasing, "slow blocks -> target never decreases (difficulty falls)");
  BOOST_CHECK_MESSAGE(hit_cap, "difficulty falls to the powLimit floor and clamps");
  BOOST_CHECK_MESSAGE(target_at(anchor, powLimit, N, 6000) == powLimit, "pinned at powLimit by block 1000");
}

BOOST_AUTO_TEST_CASE(ontarget_blocks_hold_difficulty_steady) {
  const arith_uint256 powLimit = arith_uint256(1) << 240;
  const arith_uint256 anchor = arith_uint256(1) << 224;
  const arith_uint256 t1 = target_at(anchor, powLimit, 1, SPACING);
  bool steady = true;
  for (int h = 2; h <= N; ++h) {
    if (!(target_at(anchor, powLimit, h, SPACING) == t1)) {
      steady = false;
      break;
    }
  }
  BOOST_CHECK_MESSAGE(steady, "on-target blocks -> identical target for all 1000 blocks (steady difficulty)");
}

BOOST_AUTO_TEST_CASE(halflife_magnitude_doubles_difficulty) {
  const arith_uint256 powLimit = arith_uint256(1) << 240;
  const arith_uint256 anchor = arith_uint256(1) << 224;
  const int h_half = 320;
  const arith_uint256 t = target_at(anchor, powLimit, h_half, 60);
  const arith_uint256 half = anchor >> 1;
  const arith_uint256 lo = half - (half >> 4), hi = half + (half >> 4);
  BOOST_CHECK_MESSAGE(t > lo && t < hi, "~one half-life of lead doubles difficulty (target ~= anchor/2)");
}

BOOST_AUTO_TEST_SUITE_END()
