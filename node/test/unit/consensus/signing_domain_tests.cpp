// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the signing domain limbs and the fork schedule at production and activation
// boundaries: each network id maps to its designated value, the fork id is 0 at every probed
// height, and the test activation schedule switches to fork id 7 exactly at height 1000.

#include <consensus/signing_domain.hpp>
#include <boost/test/unit_test.hpp>
#include <cstdint>
#include <initializer_list>

using namespace specie_core;

BOOST_AUTO_TEST_SUITE(signing_domain)

BOOST_AUTO_TEST_CASE(domain_limbs_and_fork_schedule) {
  const uint32_t ids[] = {NET_MAINNET, NET_TESTNET, NET_REGTEST};
  const uint32_t designated[] = {1, 2, 3};
  for (size_t i = 0; i < 3; ++i) {
    BOOST_CHECK_EQUAL(ids[i], designated[i]);
    for (uint64_t height : {0ULL, 1ULL, 999ULL, 1000ULL, 1000000ULL}) {
      uint32_t limbs[4]{};
      domain_limbs(ids[i], height, limbs);
      BOOST_CHECK_EQUAL(fork_id_at(ids[i], height), 0u);
      BOOST_CHECK_EQUAL(limbs[0], designated[i]);
      BOOST_CHECK_EQUAL(limbs[1], 0u);
      BOOST_CHECK_EQUAL(limbs[2], 0u);
      BOOST_CHECK_EQUAL(limbs[3], 0u);
    }
  }
  const size_t n = sizeof(FORK_SCHEDULE_TEST_ACTIVATION) / sizeof(ForkEntry);
  BOOST_REQUIRE_EQUAL(n, 2u);
  BOOST_CHECK_EQUAL(FORK_SCHEDULE_TEST_ACTIVATION[0].height, 0u);
  BOOST_CHECK_EQUAL(FORK_SCHEDULE_TEST_ACTIVATION[0].fork_id, 0u);
  BOOST_CHECK_EQUAL(FORK_SCHEDULE_TEST_ACTIVATION[1].height, 1000u);
  BOOST_CHECK_EQUAL(FORK_SCHEDULE_TEST_ACTIVATION[1].fork_id, 7u);
  for (const auto& probe : {ForkEntry{0, 0}, {999, 0}, {1000, 7}, {1001, 7}})
    BOOST_CHECK_EQUAL(fork_id_at_in(FORK_SCHEDULE_TEST_ACTIVATION, n, probe.height), probe.fork_id);
}

BOOST_AUTO_TEST_SUITE_END()
