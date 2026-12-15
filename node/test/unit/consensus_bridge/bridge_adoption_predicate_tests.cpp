// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the native per-release cap on a bridge release amount (MAX_RELEASE_AMOUNT) and its
// ordering against the A_MAX range check. A release is accepted when its gross equals the cap and
// rejected one unit above it; the cap is applied to gross, not to net.
// Fee is release_fee(height, gross); at epoch 0 that is 8 bps.

#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>

using specie::consensus::CheckRelease;
using specie::consensus::ReleaseEffect;
using specie::consensus::ReleaseGateError;
using specie::tx::BlockRelease;

namespace {

BlockRelease ReleaseWithGross(uint64_t gross) {
  BlockRelease r{};
  r.gross = gross;
  r.dest = specie::tx::Word{};
  r.nf = specie::tx::Word{};
  return r;
}

constexpr uint64_t kFloor = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);
constexpr uint64_t kCap = static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS);
constexpr uint64_t kH0 = 100;

}

BOOST_AUTO_TEST_SUITE(bridge_release_amount_cap_tests)

BOOST_AUTO_TEST_CASE(release_at_cap_accepted) {
  ReleaseEffect eff{};
  BOOST_CHECK(CheckRelease(ReleaseWithGross(kCap), kH0, eff) == ReleaseGateError::Ok);
  BOOST_CHECK_EQUAL(eff.gross, kCap);
  BOOST_CHECK_EQUAL(eff.fee, 800000u);
  BOOST_CHECK_EQUAL(eff.net, kCap - 800000u);
}

BOOST_AUTO_TEST_CASE(release_at_cap_plus_one_rejected) {
  ReleaseEffect eff{};
  BOOST_CHECK(CheckRelease(ReleaseWithGross(kCap + 1), kH0, eff) == ReleaseGateError::AmountLimitExceeded);
}

BOOST_AUTO_TEST_CASE(cap_is_on_gross_not_net) {
  ReleaseEffect eff{};
  BOOST_CHECK(CheckRelease(ReleaseWithGross(kCap + 100), kH0, eff) == ReleaseGateError::AmountLimitExceeded);
}

BOOST_AUTO_TEST_CASE(minimum_release_still_accepted) {
  ReleaseEffect eff{};
  BOOST_CHECK(CheckRelease(ReleaseWithGross(21016), kH0, eff) == ReleaseGateError::Ok);
  BOOST_CHECK_EQUAL(eff.net, kFloor);
  ReleaseEffect eff2{};
  BOOST_CHECK(CheckRelease(ReleaseWithGross(21015), kH0, eff2) == ReleaseGateError::BelowFee);
}

BOOST_AUTO_TEST_CASE(cap_value_is_the_specified_one_thousand_coins) {
  BOOST_CHECK_EQUAL(kCap, static_cast<uint64_t>(1000000000));
  BOOST_CHECK_EQUAL(kCap, 1000u * static_cast<uint64_t>(specie::consensus::UNITS_PER_COIN));
  static_assert(specie::consensus::MAX_RELEASE_AMOUNT_UNITS == 1000000000,
                "launch cap is 1,000,000,000 units (1,000 coins)");
}

BOOST_AUTO_TEST_CASE(cap_tightens_the_old_amount_range_bound) {
  BOOST_REQUIRE(kCap < static_cast<uint64_t>(specie::tx::A_MAX));
  ReleaseEffect eff{};
  const uint64_t gross_between = kCap + 1000;
  BOOST_REQUIRE(gross_between <= static_cast<uint64_t>(specie::tx::A_MAX));
  BOOST_CHECK(CheckRelease(ReleaseWithGross(gross_between), kH0, eff) == ReleaseGateError::AmountLimitExceeded);
}

// A_MAX = 2^32 - 1 is above the cap, so gross == A_MAX passes the range check and fails the cap.
BOOST_AUTO_TEST_CASE(gross_at_a_max_is_cap_exceeded_not_range) {
  ReleaseEffect eff{};
  BOOST_CHECK(CheckRelease(ReleaseWithGross(4294967295ull), kH0, eff) == ReleaseGateError::AmountLimitExceeded);
}

BOOST_AUTO_TEST_CASE(gross_above_a_max_is_range_error) {
  ReleaseEffect eff{};
  BOOST_CHECK(CheckRelease(ReleaseWithGross(4294967296ull), kH0, eff) == ReleaseGateError::AmountRange);
}

BOOST_AUTO_TEST_SUITE_END()
