// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the coin emission schedule and cumulative supply through the ledger ABI. Pins the
// consensus constants (units per coin, initial emission, halving interval), the per-height
// emission at the halving boundaries, and the total issued after given heights. The total
// after 64 halvings is the fixed maximum supply, so any drift in the schedule fails here.
#include <ledger/ledger_abi.h>
#include <consensus/consensus_constants.h>
#include <tx/transaction.hpp>
#include <boost/test/unit_test.hpp>
#include <algorithm>
#include <cstdint>
struct Point {
  uint64_t height, units;
};
static constexpr Point emission_cases[] = {
    {0, 50000000},
    {1, 50000000},
    {209999, 50000000},
    {210000, 25000000},
    {210001, 25000000},
    {419999, 25000000},
    {420000, 12500000},
    {1260000, 781250},
    {5459999, 1},
    {5460000, 0},
    {13439999, 0},
    {13440000, 0},
    {13650000, 0},
    {UINT64_MAX, 0},
};
static constexpr Point issued_cases[] = {
    {1, 50000000},
    {2, 100000000},
    {210000, 10499975000000},
    {420000, 15749962500000},
    {840000, 19687453125000},
    {13440000, 20999947480000},
};
static uint64_t issued(uint64_t f) {
  uint64_t total = 0, h = 1;
  const uint64_t interval = specie::consensus::HALVING_INTERVAL_BLOCKS;
  while (h <= f) {
    const uint64_t end = std::min((h / interval + 1) * interval - 1, f);
    total += (end - h + 1) * specie_emission(h);
    h = end + 1;
  }
  return total;
}
BOOST_AUTO_TEST_SUITE(emission_supply)
BOOST_AUTO_TEST_CASE(constants_schedule_and_cumulative) {
  BOOST_CHECK_EQUAL(static_cast<uint64_t>(specie::consensus::UNITS_PER_COIN), 1000000u);
  BOOST_CHECK_EQUAL(static_cast<uint64_t>(specie::consensus::EMISSION_INITIAL_UNITS), 50000000u);
  BOOST_CHECK_EQUAL(static_cast<uint64_t>(specie::consensus::HALVING_INTERVAL_BLOCKS), 210000u);
  for (const auto& c : emission_cases) {
    BOOST_CHECK_EQUAL(specie_emission(c.height), c.units);
    BOOST_CHECK_EQUAL(specie::tx::Emission(c.height), c.units);
  }
  for (const auto& c : issued_cases)
    BOOST_CHECK_EQUAL(issued(c.height), c.units);
  BOOST_CHECK_EQUAL(issued(64 * specie::consensus::HALVING_INTERVAL_BLOCKS), 20999947480000ULL);
}
BOOST_AUTO_TEST_SUITE_END()
