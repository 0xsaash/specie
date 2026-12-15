// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Smoke tests for the Boost test framework and the shared fixtures.
// Checks that the test binary runs, that the lightweight setup gives each case an empty datadir,
// and that the heavy regtest setups assemble the full node graph at genesis.
#include <boost/test/unit_test.hpp>

#include "unit/setup_common.h"
#include <test/util/setup_common.h>

#include <filesystem>

using specie::test::BasicSpecieSetup;
using specie::test::RegTestSpecieSetup;

BOOST_AUTO_TEST_SUITE(framework_smoke)

BOOST_AUTO_TEST_CASE(boost_runtime) {
  BOOST_CHECK_EQUAL(1 + 1, 2);
}

BOOST_FIXTURE_TEST_CASE(basic_setup_datadir, BasicSpecieSetup) {
  BOOST_CHECK(std::filesystem::exists(datadir));
  BOOST_CHECK(std::filesystem::is_empty(datadir));
}

BOOST_FIXTURE_TEST_CASE(regtest_node_graph_stands_up, RegTestSpecieSetup) {
  BOOST_REQUIRE(net.node != nullptr);
  BOOST_CHECK(net.peerman != nullptr);
  BOOST_CHECK(net.connman != nullptr);
  BOOST_CHECK_EQUAL(net.node->Height(), 0);
  BOOST_CHECK(!net.node->HadFatalError());
}

BOOST_AUTO_TEST_SUITE_END()

BOOST_AUTO_TEST_SUITE(node_graph_fixture_smoke)

BOOST_FIXTURE_TEST_CASE(m_node_fields_wired, RegTestingSetup) {
  BOOST_REQUIRE(m_node.connman != nullptr);
  BOOST_REQUIRE(m_node.peerman != nullptr);
  BOOST_REQUIRE(m_node.addrman != nullptr);
  BOOST_REQUIRE(m_node.mempool != nullptr);
  BOOST_REQUIRE(m_node.chainman != nullptr);
  BOOST_REQUIRE(m_node.validation_signals != nullptr);
  BOOST_REQUIRE(m_node.netgroupman != nullptr);
  BOOST_REQUIRE(m_node.warnings != nullptr);
  BOOST_REQUIRE(m_node.args != nullptr);
  BOOST_CHECK(m_node.args->GetIntArg("-checkaddrman", 100) == 100);
}

BOOST_AUTO_TEST_SUITE_END()
