// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Pins the mainnet genesis header field by field and its block id. The Word roots are the
// pinned display constants R_GENESIS_HEX and Q_GENESIS_HEX re-encoded by hand to the header's
// per-limb little-endian field bytes. The block interval (600 s) and halving interval
// (210000 blocks) are also checked against the spec values.

#include <chainstate/chainparams.hpp>
#include <consensus/consensus_constants.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <string>

BOOST_AUTO_TEST_SUITE(genesis)

namespace {
std::string Hex(const uint8_t* p, size_t n) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (size_t i = 0; i < n; ++i) {
    s.push_back(d[p[i] >> 4]);
    s.push_back(d[p[i] & 15]);
  }
  return s;
}
}

BOOST_AUTO_TEST_CASE(mainnet_genesis_pinned) {
  const auto main = specie::chainstate::ChainParams::CreateMainNet();
  const auto& g = main->GenesisBlock();

  BOOST_CHECK_EQUAL(main->GetChainTypeString(), "main");
  BOOST_CHECK_EQUAL(main->GetConsensus().nPowTargetSpacing, 600);
  BOOST_CHECK_EQUAL(specie::consensus::HALVING_INTERVAL_BLOCKS, 210000);

  BOOST_CHECK_EQUAL(g.nVersion, 1);
  BOOST_CHECK(g.hashPrevBlock.IsNull());
  BOOST_CHECK_EQUAL(Hex(g.payloadRoot.begin(), 32), "7e59e8609a21ac003b17948a467ef27ee2b49902616bc4b4ff0c9b8cebaf31b1");
  BOOST_CHECK_EQUAL(g.nTime, 1700000000u);
  BOOST_CHECK_EQUAL(g.nBits, 0x1e010000u);
  BOOST_CHECK_EQUAL(g.nNonce, 0u);
  // R_GENESIS 0b0d385d 50091c12 ... with each limb byte-reversed.
  BOOST_CHECK_EQUAL(Hex(g.stateRoot.begin(), 48),
                    "5d380d0b121c0950d1743c00a81da830328414164e8c2263e62ad4422fac08497b2ec35f4fb11a379ebd2a0c0d27b234");
  BOOST_CHECK_EQUAL(g.rulesVersion, 1u);
  BOOST_CHECK_EQUAL(g.extraNonce, 0u);
  // Q_GENESIS (depth-7 ring) 7d4c31d1 06a60a17 ... with each limb byte-reversed.
  BOOST_CHECK_EQUAL(Hex(g.ringRoot.begin(), 48),
                    "d1314c7d170aa6067e07fa31e08cb25d6dab252f68cf8b621847483516a381622fcc830b61fdf92da5804b3a5cd6e04b");
  BOOST_CHECK(g.executionRoot.IsNull());
  BOOST_CHECK_EQUAL(Hex(g.bridgeRoot.begin(), 48),
                    "6281a557ef46ea0d1877b577bb517c4472170b6eb642783729efc30ef06eb62c7f5cff08a8114a57e0042d6b0b1fb576");
  BOOST_CHECK_EQUAL(g.baseFee, 2u);

  BOOST_CHECK_EQUAL(g.GetHash().GetHex(), "45da97907e288d794cff6f8ed7020c6e841f67dd85219ff3cedb28d5f50e306c");
  BOOST_CHECK_EQUAL(main->GetConsensus().hashGenesisBlock.GetHex(),
                    "45da97907e288d794cff6f8ed7020c6e841f67dd85219ff3cedb28d5f50e306c");
}

BOOST_AUTO_TEST_SUITE_END()
