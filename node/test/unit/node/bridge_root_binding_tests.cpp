// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks that header.bridgeRoot is bound by block validation, and that the check can fail.
// An honestly assembled block carries the empty-bridge root and connects. A block whose bridgeRoot
// is patched to any other value, including zero, is invalid. The block is re-ground after patching
// because bridgeRoot is part of the proof-of-work preimage; otherwise it would be refused for bad
// work and the test would pass without exercising the binding.
#include <node/node_context.hpp>
#include <chainstate/block.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/blake3_pow.hpp>
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <chainstate/block_submit_outcome.h>

#include <boost/test/unit_test.hpp>

#include <filesystem>
#include <memory>
#include <string>
#include <vector>

using specie::tx::Word;
using O = specie::chainstate::BlockSubmitOutcome;
namespace sfs = std::filesystem;

static uint64_t Emission(uint64_t h) {
  return specie_emission(h);
}

static void GrindTemplate(std::vector<uint8_t>& blk) {
  auto p = specie::chainstate::ChainParams::CreateRegTest();
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
  uint256 s;
  bool found = false;
  for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
    h.nNonce = static_cast<uint32_t>(n);
    if (specie::consensus::CheckProofOfWork(h, h.nBits, *p, specie::crypto::POWVerifyMode::MINING, &s)) {
      found = true;
      break;
    }
  }
  BOOST_REQUIRE(found);
  const auto ser = h.Serialize();
  std::copy(ser.begin(), ser.end(), blk.begin());
}

BOOST_AUTO_TEST_SUITE(bridge_root_binding)

namespace {
struct Fixture {
  std::unique_ptr<specie::node::NodeContext> node;
  std::vector<uint8_t> bytes;
};
Fixture MakeFixtureAtH2(const char* tag, const Word& owner) {
  const sfs::path dir = sfs::temp_directory_path() / (std::string("specie-bridge-root-binding-") + tag);
  sfs::remove_all(dir);
  Fixture f;
  f.node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE_MESSAGE(f.node->Startup(), "regtest node Startup (genesis @ 0)");
  BOOST_REQUIRE_MESSAGE(f.node->ConnectCoinbaseBlock({{Emission(1), owner}}) && f.node->Height() == 1, "h1 coinbase");
  BOOST_REQUIRE_MESSAGE(f.node->ConnectCoinbaseBlock({{Emission(2), owner}}) && f.node->Height() == 2, "h2 coinbase");
  auto bytes = f.node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE_MESSAGE(bytes && bytes->size() > CBlockHeader::HEADER_SIZE, "assembled h3 template");
  f.bytes = std::move(*bytes);
  return f;
}
}

BOOST_AUTO_TEST_CASE(assembled_block_carries_the_live_root_and_a_patched_root_is_refused) {
  Word owner{};
  owner[0] = 0x11;

  {
    Fixture f = MakeFixtureAtH2("positive", owner);
    const auto& params = specie::chainstate::ChainParams::CreateRegTest();
    CBlockHeader asm_h;
    BOOST_REQUIRE(asm_h.Deserialize(f.bytes.data(), CBlockHeader::HEADER_SIZE));
    BOOST_CHECK_MESSAGE(asm_h.bridgeRoot == params->GenesisBlock().bridgeRoot,
                        "an assembled block's bridgeRoot IS the empty-bridge constant while no bridge op advances it");
    BOOST_CHECK_MESSAGE(!asm_h.bridgeRoot.IsNull(),
                        "and that constant is NOT ZERO12 — a 0 here would fail the fold's bridgeRoot weld");

    std::vector<uint8_t> honest = f.bytes;
    GrindTemplate(honest);
    const O ok = f.node->SubmitBlock(honest);
    BOOST_CHECK_MESSAGE(ok == O::CONNECTED,
                        "the assembled block CONNECTS — the binding accepts the value the miner produces (outcome "
                            << static_cast<int>(ok) << ")");
  }

  {
    Fixture f = MakeFixtureAtH2("zeroed", owner);
    std::vector<uint8_t> zeroed = f.bytes;
    for (size_t i = 0; i < 48; ++i)
      zeroed[CBlockHeader::OFF_BRIDGE + i] = 0x00;
    GrindTemplate(zeroed);
    const O r = f.node->SubmitBlock(zeroed);
    BOOST_CHECK_MESSAGE(r == O::INVALID,
                        "a block whose bridgeRoot is ZERO12 must be INVALID (outcome " << static_cast<int>(r) << ")");
    BOOST_CHECK_MESSAGE(f.node->Height() == 2, "and the tip must not have moved");
  }

  {
    Fixture f = MakeFixtureAtH2("garbage", owner);
    std::vector<uint8_t> garbage = f.bytes;
    for (size_t i = 0; i < 48; ++i)
      garbage[CBlockHeader::OFF_BRIDGE + i] = static_cast<uint8_t>(0x11 + (i & 7));
    GrindTemplate(garbage);
    const O r = f.node->SubmitBlock(garbage);
    BOOST_CHECK_MESSAGE(r == O::INVALID,
                        "a block with an arbitrary forged bridgeRoot must be INVALID — the field is bound, not merely "
                        "non-zero (outcome "
                            << static_cast<int>(r) << ")");
    BOOST_CHECK_MESSAGE(f.node->Height() == 2, "and the tip must not have moved");
  }
}

BOOST_AUTO_TEST_SUITE_END()
