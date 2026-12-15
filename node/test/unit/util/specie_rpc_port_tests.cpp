// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unit tests for the default RPC port of each Specie network.
// The anchor client speaks JSON-RPC to a Bitcoin node (default 127.0.0.1:8332), so a Specie node must
// not use a Bitcoin RPC port: it would collide on bind and could answer the anchor client with
// well-formed data about the wrong chain, since both expose getblockcount, getblockhash and
// getblockheader. The cases pin the three ports, their distinctness and their disjointness from
// Bitcoin's ports, check that unserved selectors resolve to the port the daemon uses, and check that
// only mainnet, testnet and regtest are accepted.
#include <util/specie_rpc_port.h>
#include <util/specie_networks.h>

#include <boost/test/unit_test.hpp>
#include <set>

using specie::SpecieDefaultRpcPort;

BOOST_AUTO_TEST_SUITE(specie_rpc_port)

BOOST_AUTO_TEST_CASE(each_network_has_its_own_specie_port) {
  BOOST_CHECK_EQUAL(SpecieDefaultRpcPort(ChainType::MAIN), 9591);
  BOOST_CHECK_EQUAL(SpecieDefaultRpcPort(ChainType::TESTNET), 19591);
  BOOST_CHECK_EQUAL(SpecieDefaultRpcPort(ChainType::REGTEST), 29591);

  const std::set<uint16_t> ports{SpecieDefaultRpcPort(ChainType::MAIN),
                                 SpecieDefaultRpcPort(ChainType::TESTNET),
                                 SpecieDefaultRpcPort(ChainType::REGTEST)};
  BOOST_CHECK_MESSAGE(ports.size() == 3, "the three networks must not share a default RPC port");
}

BOOST_AUTO_TEST_CASE(no_specie_default_collides_with_a_bitcoin_rpc_port) {
  const std::set<uint16_t> bitcoin_rpc{8332, 18332, 48332, 38332, 18443};
  for (const ChainType c : {ChainType::MAIN, ChainType::TESTNET, ChainType::REGTEST}) {
    const uint16_t p = SpecieDefaultRpcPort(c);
    BOOST_CHECK_MESSAGE(
        bitcoin_rpc.count(p) == 0,
        "Specie default RPC port "
            << p
            << " is a BITCOIN RPC port: the anchor path speaks JSON-RPC to "
               "a Bitcoin node on these, so sharing one collides on bind and can cross-wire the anchor client "
               "onto Specie's own chain (anchor/bitcoin_rpc.h defaults to 127.0.0.1:8332)");
  }
}

BOOST_AUTO_TEST_CASE(unserved_selectors_resolve_the_same_port_the_daemon_normalizes_to) {
  BOOST_CHECK_MESSAGE(SpecieDefaultRpcPort(ChainType::TESTNET4) == SpecieDefaultRpcPort(ChainType::TESTNET),
                      "specied runs -chain=testnet4 AS testnet (NetworkFor), so the CLI must dial the testnet port; "
                      "sending it to mainnet's is what made the daemon listen on 19591 while the CLI dialled 9591");
  BOOST_CHECK_MESSAGE(SpecieDefaultRpcPort(ChainType::SIGNET) == SpecieDefaultRpcPort(ChainType::MAIN),
                      "NetworkFor sends signet to MAIN, so this must too");
  for (const ChainType c : {ChainType::TESTNET4, ChainType::SIGNET}) {
    const std::set<uint16_t> bitcoin_rpc{8332, 18332, 48332, 38332, 18443};
    BOOST_CHECK(bitcoin_rpc.count(SpecieDefaultRpcPort(c)) == 0);
  }
}

BOOST_AUTO_TEST_CASE(only_the_three_specie_networks_are_served) {
  for (const ChainType c : {ChainType::MAIN, ChainType::TESTNET, ChainType::REGTEST})
    BOOST_CHECK_MESSAGE(specie::IsSpecieNetwork(c), "Specie serves mainnet, testnet and regtest");

  BOOST_CHECK_MESSAGE(
      !specie::IsSpecieNetwork(ChainType::SIGNET),
      "signet must be REFUSED, not mapped: it previously resolved to MAINNET, so an operator asking for "
      "an isolated test network started on production");
  BOOST_CHECK_MESSAGE(
      !specie::IsSpecieNetwork(ChainType::TESTNET4),
      "testnet4 is a Bitcoin network inherited from the vendored shell; refuse it rather than substitute");

  const std::string msg{specie::kUnsupportedNetworkError};
  for (const char* n : {"mainnet", "testnet", "regtest"})
    BOOST_CHECK_MESSAGE(msg.find(n) != std::string::npos,
                        "the refusal must name " << n << " so the operator can act on it: " << msg);
}

BOOST_AUTO_TEST_CASE(chain_selector_parse_accepts_only_the_three_names) {
  BOOST_CHECK(specie::SpecieChainTypeFromString("mainnet") == ChainType::MAIN);
  BOOST_CHECK(specie::SpecieChainTypeFromString("testnet") == ChainType::TESTNET);
  BOOST_CHECK(specie::SpecieChainTypeFromString("regtest") == ChainType::REGTEST);
  for (const char* n : {"signet", "testnet4", "main", "test", "", "Mainnet", "regtest ", "testnet3"})
    BOOST_CHECK_MESSAGE(!specie::SpecieChainTypeFromString(n).has_value(), "'" << n << "' must be refused");
}

BOOST_AUTO_TEST_SUITE_END()
