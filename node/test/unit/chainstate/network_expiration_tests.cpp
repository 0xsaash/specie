// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that the forced-update expiration (timebomb) is disabled on every network.
// An expiration height halts every node once the chain reaches it, and a halted node restarts into
// the same halt. Re-arming it is a one-integer edit that no other test would notice, so the tests pin
// the expiration interval and grace period to zero on mainnet, testnet and regtest.
#include <chainstate/chainparams.hpp>

#include <boost/test/unit_test.hpp>

using specie::chainstate::ChainParams;

BOOST_AUTO_TEST_SUITE(network_expiration)

BOOST_AUTO_TEST_CASE(timebomb_is_disabled_on_every_network) {
  const auto main = ChainParams::CreateMainNet();
  BOOST_CHECK_MESSAGE(main->GetConsensus().nNetworkExpirationInterval == 0,
                      "mainnet must not carry a timebomb — it would halt every node on the network simultaneously at a "
                      "height fixed years in advance");

  const auto test = ChainParams::CreateTestNet();
  BOOST_CHECK_MESSAGE(test->GetConsensus().nNetworkExpirationInterval == 0,
                      "testnet must not carry a timebomb — the 1000-block one cost ~15 hours of three-host CPU in a "
                      "restart loop that never served RPC");

  const auto reg = ChainParams::CreateRegTest();
  BOOST_CHECK_MESSAGE(reg->GetConsensus().nNetworkExpirationInterval == 0,
                      "regtest must not carry a timebomb — functional tests mine freely and would hit it");
}

BOOST_AUTO_TEST_CASE(grace_period_is_zero_wherever_expiration_is_disabled) {
  for (const auto& p : {ChainParams::CreateMainNet(), ChainParams::CreateTestNet(), ChainParams::CreateRegTest()}) {
    if (p->GetConsensus().nNetworkExpirationInterval == 0) {
      BOOST_CHECK_MESSAGE(p->GetConsensus().nNetworkExpirationGracePeriod == 0,
                          "a grace period without an expiration is a half-applied change — the countdown warns about "
                          "a halt that can never happen");
    }
  }
}

BOOST_AUTO_TEST_SUITE_END()
