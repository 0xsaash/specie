// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that every block-producing path takes nBits from the same function the connect gate uses.
// The block templates, the local mint paths and header validation must all call GetNextWorkRequired,
// with no chain-specific conditional. ASERT retargets every block and header validation requires exact
// equality of nBits, so a template that serves the parent's bits is rejected on a retargeting chain.
// On regtest the next target always equals the parent's bits, which is what makes the unconditional
// call safe; this file pins that premise, checks that mainnet diverges once ASERT engages, and scans
// node_context.cpp so no bits assignment bypasses GetNextWorkRequired.

#include <chainstate/consensus_graft.hpp>
#include <chainstate/block_manager.hpp>
#include <chainstate/chainparams.hpp>
#include <chain.h>
#include <arith_uint256.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <fstream>
#include <string>

using specie::chainstate::BlockManager;
using specie::chainstate::GetNextWorkRequired;

namespace {
uint256 Fill(uint8_t s) {
  uint256 w;
  for (int i = 0; i < 32; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}
uint384 Fill384(uint8_t s) {
  uint384 w;
  for (int i = 0; i < 48; ++i)
    w.begin()[i] = static_cast<uint8_t>(s + i);
  return w;
}

CBlockHeader Hdr(const uint256& prev, uint32_t time, uint32_t bits, int k) {
  CBlockHeader h;
  h.nVersion = 1;
  h.hashPrevBlock = prev;
  h.payloadRoot = Fill(static_cast<uint8_t>(0x20 + k));
  h.nTime = time;
  h.nBits = bits;
  h.nNonce = static_cast<uint32_t>(k);
  h.stateRoot = Fill384(static_cast<uint8_t>(0x30 + k));
  h.rulesVersion = 1;
  h.extraNonce = k;
  return h;
}
}

BOOST_AUTO_TEST_SUITE(mint_bits_source)

BOOST_AUTO_TEST_CASE(regtest_parent_bits_equal_next_bits) {
  const auto reg = specie::chainstate::ChainParams::CreateRegTest();
  const uint32_t pow_bits = UintToArith256(reg->GetConsensus().powLimit).GetCompact();

  BlockManager bm;
  const uint32_t t0 = 1'700'000'000u;
  const CBlockHeader g = Hdr(uint256(), t0, pow_bits, 0);
  BOOST_REQUIRE(bm.Initialize(g));

  uint256 prev = g.GetHash();
  uint32_t t = t0;
  CBlockIndex* tip = bm.LookupBlockIndex(prev);
  BOOST_REQUIRE(tip != nullptr);

  for (int k = 1; k <= 6; ++k) {
    t += (k % 2) ? 1 : 600;
    const CBlockHeader h = Hdr(prev, t, pow_bits, k);
    tip = bm.AddToBlockIndex(h);
    BOOST_REQUIRE(tip != nullptr);
    bm.SetActiveTip(*tip);
    prev = h.GetHash();

    BOOST_CHECK_MESSAGE(
        GetNextWorkRequired(tip, *reg) == tip->nBits,
        "regtest: the next target must equal the parent's bits at height "
            << k
            << " — the mint paths "
               "rely on this to call GetNextWorkRequired unconditionally. If regtest gains retargeting, revisit "
               "GetBlockTemplate / AssembleTemplateBlockBytes / GenerateBlock / ConnectAssembledBlock together.");
  }
}

BOOST_AUTO_TEST_CASE(mainnet_next_bits_diverge_from_parent_bits) {
  const auto main = specie::chainstate::ChainParams::CreateMainNet();
  const auto& mc = main->GetConsensus();
  const uint32_t pow_bits = UintToArith256(mc.powLimit).GetCompact();

  BlockManager bm;
  const uint32_t t0 = 1'700'000'000u;
  const CBlockHeader g = Hdr(uint256(), t0, pow_bits, 0);
  BOOST_REQUIRE(bm.Initialize(g));

  uint256 prev = g.GetHash();
  uint32_t t = t0;
  CBlockIndex* tip = nullptr;
  bool diverged = false;

  for (int k = 1; k <= 8; ++k) {
    t += 1;
    const CBlockHeader h = Hdr(prev, t, pow_bits, k);
    tip = bm.AddToBlockIndex(h);
    BOOST_REQUIRE(tip != nullptr);
    bm.SetActiveTip(*tip);
    prev = h.GetHash();
    if (GetNextWorkRequired(tip, *main) != tip->nBits)
      diverged = true;
  }

  BOOST_CHECK_MESSAGE(diverged,
                      "mainnet: the next target must diverge from the parent's bits once ASERT engages — this is the "
                      "difference a template serving tip->nBits got wrong, and the one regtest can never show.");
}

BOOST_AUTO_TEST_CASE(no_mint_path_takes_bits_from_the_parent) {
  std::ifstream f("node/src/node/node_context.cpp");
  BOOST_REQUIRE_MESSAGE(f.good(), "open node/src/node/node_context.cpp (tests run from the source root)");
  std::string line;
  int assignments = 0, offenders = 0;
  for (int n = 1; std::getline(f, line); ++n) {
    const bool is_assign = line.find("h.nBits = ") != std::string::npos || line.find("t.bits = ") != std::string::npos;
    if (!is_assign)
      continue;
    ++assignments;
    if (line.find("GetNextWorkRequired") == std::string::npos) {
      ++offenders;
      BOOST_ERROR(
          "node_context.cpp:" << n << " assigns block bits WITHOUT GetNextWorkRequired: '" << line
                              << "'. Every block-producing path (GenerateBlock, ConnectAssembledBlock, "
                                 "GetBlockTemplate, AssembleTemplateBlockBytes) must take nBits from the same "
                                 "function ContextualCheckBlockHeader enforces, with no chain-conditional. Serving "
                                 "the parent's bits makes every template-mined block on a retargeting chain fail as "
                                 "bad-diffbits — and getblocktemplate is the only mainnet mining path.");
    }
  }
  BOOST_CHECK_MESSAGE(assignments >= 4,
                      "expected at least the 4 known bits-assignment sites, found "
                          << assignments
                          << " — if the mint paths were refactored, re-point this tripwire rather than deleting it");
  BOOST_CHECK_EQUAL(offenders, 0);
}

BOOST_AUTO_TEST_SUITE_END()
