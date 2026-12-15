// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// reseam_chainparams_tests: covers the chain-params boundary between the net layer and the shell.
// MakeSpecieChainParams builds the params in the net layer's CBlock layout, but SetGlobalChainParams
// stores and later destroys them in the shell, which uses a different CBlock layout. This only works
// because ~CChainParams is virtual; otherwise deletion frees members at the wrong offsets and crashes.
// The tests re-install the global params repeatedly so each install destroys the previous object
// through that path (ASan/UBSan flags a mismatched delete). They also pin network magic and ports,
// the ring-depth/maturity invariant (nCoinbaseMaturity == 1 << nRingDepth), and the per-network
// genesis ring root (regtest commits its own depth-3 empty ring, mainnet/testnet the depth-7 one).

#include <validation.h>
#include <chainparams.h>
#include <chainstate/chainparams.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <consensus/consensus_constants.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <memory>

BOOST_AUTO_TEST_SUITE(reseam_chainparams)

BOOST_AUTO_TEST_CASE(install_reinstall_lifecycle) {
  auto live = specie::chainstate::ChainParams::CreateRegTest();
  BOOST_REQUIRE(live);

  for (int i = 0; i < 5; ++i) {
    SetGlobalChainParams(MakeSpecieChainParams(*live));

    const CChainParams& p = Params();
    BOOST_CHECK(p.GetChainType() == ChainType::REGTEST);
    BOOST_CHECK_EQUAL(p.GetDefaultPort(), live->GetDefaultPort());

    const MessageStartChars& magic = p.MessageStart();
    BOOST_CHECK_MESSAGE(magic[0] || magic[1] || magic[2] || magic[3], "network magic is non-zero");
    const uint32_t be =
        (uint32_t(magic[0]) << 24) | (uint32_t(magic[1]) << 16) | (uint32_t(magic[2]) << 8) | uint32_t(magic[3]);
    BOOST_CHECK_EQUAL(be, live->GetNetworkMagic());
  }
}

BOOST_AUTO_TEST_CASE(network_magic_port_epoch_pins) {
  const auto main = specie::chainstate::ChainParams::CreateMainNet();
  const auto test = specie::chainstate::ChainParams::CreateTestNet();
  const auto reg = specie::chainstate::ChainParams::CreateRegTest();

  BOOST_CHECK_EQUAL(main->GetNetworkMagic(), 0x53504543u);
  BOOST_CHECK_EQUAL(test->GetNetworkMagic(), 0xA3F8D412u);
  BOOST_CHECK_EQUAL(reg->GetNetworkMagic(), 0x4B7C2E91u);
  BOOST_CHECK(main->GetNetworkMagic() != test->GetNetworkMagic());
  BOOST_CHECK(main->GetNetworkMagic() != reg->GetNetworkMagic());
  BOOST_CHECK(test->GetNetworkMagic() != reg->GetNetworkMagic());

  BOOST_CHECK_EQUAL(main->GetDefaultPort(), 9590);
  BOOST_CHECK_EQUAL(test->GetDefaultPort(), 19590);
  BOOST_CHECK_EQUAL(reg->GetDefaultPort(), 29590);
  BOOST_CHECK(main->GetDefaultPort() != test->GetDefaultPort());
  BOOST_CHECK(main->GetDefaultPort() != reg->GetDefaultPort());
  BOOST_CHECK(test->GetDefaultPort() != reg->GetDefaultPort());
}

BOOST_AUTO_TEST_CASE(network_payload_targets_match_the_block_proof) {
  using specie::chainstate::ChainParams;
  for (const auto& network : {ChainParams::CreateMainNet, ChainParams::CreateTestNet, ChainParams::CreateRegTest}) {
    const auto params = network();
    BOOST_TEST_CONTEXT(params->GetChainTypeString()) {
      BOOST_CHECK_EQUAL(params->GetConsensus().nBaseFeeTargetPayload, specie::consensus::TARGET_PAYLOAD_BYTES);
    }
  }
}

BOOST_AUTO_TEST_CASE(ring_depth_matches_maturity_invariant) {
  namespace sc = specie::chainstate;
  for (const auto* p : {sc::ChainParams::CreateMainNet().release(),
                        sc::ChainParams::CreateTestNet().release(),
                        sc::ChainParams::CreateRegTest().release()}) {
    BOOST_CHECK_MESSAGE(sc::ConsensusInvariantsHold(p->GetConsensus()),
                        p->GetChainTypeString() << " violates nCoinbaseMaturity == 1<<nRingDepth");
    delete p;
  }
  specie::chainstate::ConsensusParams bad = sc::ChainParams::CreateMainNet()->GetConsensus();
  bad.nCoinbaseMaturity = 64;
  BOOST_CHECK_MESSAGE(!sc::ConsensusInvariantsHold(bad), "64/7 (wrong power of two) must be refused");
  bad.nCoinbaseMaturity = 96;
  BOOST_CHECK_MESSAGE(!sc::ConsensusInvariantsHold(bad), "96/7 (non-power-of-two) must be refused");
  bad = sc::ChainParams::CreateMainNet()->GetConsensus();
  bad.nRingDepth = 0;
  bad.nCoinbaseMaturity = 1;
  BOOST_CHECK_MESSAGE(!sc::ConsensusInvariantsHold(bad),
                      "depth 0 (maturity 1 == 1<<0) must be refused by the range guard alone");
  bad.nRingDepth = 63;
  bad.nCoinbaseMaturity = 128;
  BOOST_CHECK_MESSAGE(!sc::ConsensusInvariantsHold(bad),
                      "depth 63 (result not positive) must be refused before the shift");
  bad.nRingDepth = 64;
  BOOST_CHECK_MESSAGE(!sc::ConsensusInvariantsHold(bad),
                      "depth 64 (out-of-range shift count) must be refused before the shift");
}

BOOST_AUTO_TEST_CASE(regtest_genesis_ringroot_is_its_networks_empty_ring) {
  namespace sc = specie::chainstate;
  const auto reg = sc::ChainParams::CreateRegTest();
  const auto main = sc::ChainParams::CreateMainNet();
  const auto test = sc::ChainParams::CreateTestNet();

  auto word_bytes = [](const sc::W12& w) {
    std::array<uint8_t, 48> b{};
    sc::W12ToWord(w, b.data());
    return b;
  };
  auto ring_bytes = [](const CBlockHeader& g) {
    std::array<uint8_t, 48> b{};
    std::copy_n(g.ringRoot.begin(), 48, b.begin());
    return b;
  };

  const auto depth3 = word_bytes(sc::RingGenesisRoot(8));
  const auto depth7 = word_bytes(sc::RingGenesisRoot(128));

  BOOST_CHECK(depth3 != depth7);

  BOOST_CHECK_EQUAL(static_cast<int>(reg->GetConsensus().nCoinbaseMaturity), 8);
  BOOST_CHECK(ring_bytes(reg->GenesisBlock()) == depth3);
  BOOST_CHECK(ring_bytes(reg->GenesisBlock()) ==
              word_bytes(sc::CoinbaseMaturityRing(static_cast<size_t>(reg->GetConsensus().nCoinbaseMaturity)).root()));
  BOOST_CHECK(ring_bytes(reg->GenesisBlock()) != depth7);

  BOOST_CHECK(ring_bytes(main->GenesisBlock()) == depth7);
  BOOST_CHECK(ring_bytes(test->GenesisBlock()) == depth7);
}

BOOST_AUTO_TEST_SUITE_END()
