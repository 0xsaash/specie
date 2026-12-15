// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// csm_chain_tests: Specie-specific addendum to the vendored Bitcoin chain tests.
// CChain itself is covered by chain_tests.cpp and skiplist_tests.cpp.
// This file only checks that the LocatorEntries free function returns an empty list for a null tip.

#include <chain.h>

#include <boost/test/unit_test.hpp>

BOOST_AUTO_TEST_SUITE(csm_chain)

BOOST_AUTO_TEST_CASE(locator_entries_null) {
  BOOST_CHECK(LocatorEntries(nullptr).empty());
}

BOOST_AUTO_TEST_SUITE_END()
