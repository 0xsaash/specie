// Copyright (c) 2025 The Specie developers
// Distributed under the MIT software license
// Chain parameters for mainnet, testnet and regtest: network magic and ports, proof-of-work
// limits, ring depth and coinbase maturity, and the pinned genesis block of each network.
// The genesis header is built from fixed roots (empty state, ring, execution and bridge roots,
// spec def:hdrid) and its hash is checked against a pinned value at construction.
// Regtest uses a depth-3 coinbase ring, so its ring root differs from mainnet and testnet.
// ConsensusInvariantsHold ties the coinbase maturity to the ring depth the fold is baked for.

#include "chainstate/chainparams.hpp"

#include <arith_uint256.h>

#include <consensus/genesis_roots.h>
#include "chainstate/blake3_pow.hpp"
#include "chainstate/coinbase_ring.hpp"  // spec: def:ring
#include <consensus/consensus_constants.h>

static_assert(16744448 == static_cast<long long>(specie::consensus::TARGET_PAYLOAD_BYTES),
              "chainparams.hpp nBaseFeeTargetPayload default must == TARGET_PAYLOAD_BYTES (= MAX_PAYLOAD/2)");

#include <algorithm>
#include <cassert>
#include <cstdio>
#include <stdexcept>

namespace specie {
namespace chainstate {

namespace specie_net {
constexpr uint32_t MAGIC_MAIN = 0x53504543, MAGIC_TEST = 0xA3F8D412, MAGIC_REGTEST = 0x4B7C2E91;
constexpr uint16_t PORT_MAIN = 9590, PORT_TEST = 19590, PORT_REGTEST = 29590;
}

static constexpr uint256 MAINNET_GENESIS_HASH{"45da97907e288d794cff6f8ed7020c6e841f67dd85219ff3cedb28d5f50e306c"};
static constexpr uint256 MAINNET_POW_LIMIT{"0000010000000000000000000000000000000000000000000000000000000000"};

static constexpr uint256 TESTNET_GENESIS_HASH{"acde583efea55db878b529af28c756c3b658cf9f825da4217c19872c9528d0b6"};
// spec: rule:aggproof
static constexpr uint256 TESTNET_POW_LIMIT{"0000010000000000000000000000000000000000000000000000000000000000"};

static constexpr uint256 REGTEST_GENESIS_HASH{
    "7768b290fe10a52cd7bdadf43d6a725c8f5c7b9573cb488dbb4dc4485fc3e46c"};  // spec: def:ring
static constexpr uint256 REGTEST_POW_LIMIT{"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"};

std::unique_ptr<ChainParams> GlobalChainParams::instance = nullptr;

CBlockHeader CreateGenesisBlock(uint32_t nTime,
                                uint32_t nNonce,
                                uint32_t nBits,
                                int32_t nVersion,
                                uint32_t ring_depth) {
  CBlockHeader genesis;
  genesis.nVersion = nVersion;
  genesis.hashPrevBlock.SetNull();
  genesis.payloadRoot.SetNull();
  genesis.nTime = nTime;
  genesis.nBits = nBits;
  genesis.nNonce = nNonce;
  {
    const auto rg = specie::consensus::RGenesisStateRootBytes();
    std::copy(rg.begin(), rg.end(), genesis.stateRoot.begin());
  }
  genesis.rulesVersion = static_cast<uint32_t>(specie::consensus::RULES_VERSION);
  genesis.extraNonce = 0;
  auto set_bytes = [](auto& blob, const char* hx) {
    for (int i = 0; i < static_cast<int>(blob.size()); ++i)
      blob.begin()[i] = static_cast<uint8_t>(std::stoi(std::string(hx + 2 * i, 2), nullptr, 16));
  };
  // spec: def:execroot
  set_bytes(genesis.payloadRoot, "7e59e8609a21ac003b17948a467ef27ee2b49902616bc4b4ff0c9b8cebaf31b1");
  // spec: def:ring
  specie::chainstate::W12ToWord(specie::chainstate::RingGenesisRoot(static_cast<size_t>(1) << ring_depth),
                                genesis.ringRoot.begin());
  set_bytes(genesis.executionRoot,
            "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
  // The empty-bridge root is not zero: both bridge trees are sentinel-seeded, so a header
  // carrying zero here fails the fold's bridge root weld.
  set_bytes(genesis.bridgeRoot,
            "6281a557ef46ea0d1877b577bb517c4472170b6eb642783729efc30ef06eb62c7f5cff08a8114a57e0042d6b0b1fb576");
  genesis.baseFee = 2;
  // spec: def:hdrid
  return genesis;
}

std::string ChainParams::GetChainTypeString() const {
  switch (chainType) {
  case ChainType::MAIN:
    return "main";
  case ChainType::TESTNET:
    return "test";
  case ChainType::REGTEST:
    return "regtest";
  }
  assert(false && "Unknown ChainType");
  return "unknown";
}

uint32_t ChainParams::GetNetworkMagic() const {
  switch (chainType) {
  case ChainType::MAIN:
    return specie_net::MAGIC_MAIN;
  case ChainType::TESTNET:
    return specie_net::MAGIC_TEST;
  case ChainType::REGTEST:
    return specie_net::MAGIC_REGTEST;
  }
  assert(false && "Unknown ChainType");
  return 0;
}

bool ConsensusInvariantsHold(const ConsensusParams& c) {
  if (c.nRingDepth < 1 || c.nRingDepth >= 63) {
    std::fprintf(stderr, "chainparams invariant violated: nRingDepth (%u) out of range [1, 63)\n", c.nRingDepth);
    return false;
  }
  // A mismatch builds cleanly but fails at the first ring weld, leaving blocks unprovable.
  if (static_cast<int64_t>(c.nCoinbaseMaturity) != (int64_t{1} << c.nRingDepth)) {
    std::fprintf(stderr,
                 "chainparams invariant violated: nCoinbaseMaturity (%d) != (1 << nRingDepth (%u)) — the "
                 "coinbase-maturity ring slot count must equal the fold's baked ring depth\n",
                 c.nCoinbaseMaturity,
                 c.nRingDepth);
    return false;
  }
  return true;
}

std::unique_ptr<ChainParams> ChainParams::CreateMainNet() {
  return std::make_unique<CMainParams>();
}

std::unique_ptr<ChainParams> ChainParams::CreateTestNet() {
  return std::make_unique<CTestNetParams>();
}

std::unique_ptr<ChainParams> ChainParams::CreateRegTest() {
  return std::make_unique<CRegTestParams>();
}

CMainParams::CMainParams() {
  chainType = ChainType::MAIN;

  consensus.powLimit = MAINNET_POW_LIMIT;
  consensus.nPowTargetSpacing = specie::consensus::BLOCK_INTERVAL_SECONDS;
  consensus.nASERTHalfLife = specie::consensus::ASERT_HALFLIFE_SECONDS;

  consensus.nASERTAnchorHeight = 1;

  consensus.nMinimumChainWork = uint256::ZERO;

  nDefaultPort = specie_net::PORT_MAIN;

  btcAnchorCheckpointHex = "0040bf31bfddb3ed4ce890a6cd46f25dfc6c8b324096898e894c01000000000000000000"
                           "a65c6dc9d964e093e833374e7905849eef42f34000bc039f960f9e2d8c4d5edc6012096ba3f00117c42a2697";
  btcAnchorCheckpointHeight = 977760;

  genesis = CreateGenesisBlock(1700000000, 0, 0x1e010000, 1);

  consensus.hashGenesisBlock = genesis.GetHash();
  if (consensus.hashGenesisBlock != MAINNET_GENESIS_HASH) {
    std::fprintf(stderr,
                 "mainnet genesis hash mismatch: got %s pinned %s\n",
                 consensus.hashGenesisBlock.GetHex().c_str(),
                 MAINNET_GENESIS_HASH.GetHex().c_str());
    assert(false && "genesis hash mismatch");
  }
  assert(ConsensusInvariantsHold(consensus) && "chainparams consensus invariant violated (see stderr)");

  consensus.nNetworkExpirationInterval = 0;
  consensus.nNetworkExpirationGracePeriod = 0;
}

CTestNetParams::CTestNetParams() {
  chainType = ChainType::TESTNET;

  consensus.powLimit = TESTNET_POW_LIMIT;
  consensus.nPowTargetSpacing = specie::consensus::BLOCK_INTERVAL_SECONDS;
  consensus.nASERTHalfLife = specie::consensus::ASERT_HALFLIFE_SECONDS;

  consensus.nASERTAnchorHeight = 1;

  consensus.nMinimumChainWork = uint256::ZERO;

  consensus.nNetworkExpirationInterval = 0;
  consensus.nNetworkExpirationGracePeriod = 0;

  nDefaultPort = specie_net::PORT_TEST;

  genesis = CreateGenesisBlock(1760549555, 253, 0x1e010000, 1);

  consensus.hashGenesisBlock = genesis.GetHash();
  if (consensus.hashGenesisBlock != TESTNET_GENESIS_HASH) {
    std::fprintf(stderr,
                 "testnet genesis hash mismatch: got %s pinned %s\n",
                 consensus.hashGenesisBlock.GetHex().c_str(),
                 TESTNET_GENESIS_HASH.GetHex().c_str());
    assert(false && "genesis hash mismatch");
  }
  assert(ConsensusInvariantsHold(consensus) && "chainparams consensus invariant violated (see stderr)");
}

CRegTestParams::CRegTestParams() {
  chainType = ChainType::REGTEST;

  consensus.powLimit = REGTEST_POW_LIMIT;
  consensus.nPowTargetSpacing = specie::consensus::BLOCK_INTERVAL_SECONDS;

  consensus.nMinimumChainWork = uint256::ZERO;

  consensus.nNetworkExpirationInterval = 0;
  consensus.nNetworkExpirationGracePeriod = 0;

  consensus.nCoinbaseMaturity = 8;
  consensus.nRingDepth = 3;

  consensus.nBaseFeeTargetPayload = specie::consensus::TARGET_PAYLOAD_BYTES;

  nDefaultPort = specie_net::PORT_REGTEST;

  genesis = CreateGenesisBlock(1760549555, 2, 0x207fffff, 1,
                               3);  // spec: def:ring

  consensus.hashGenesisBlock = genesis.GetHash();
  if (consensus.hashGenesisBlock != REGTEST_GENESIS_HASH) {
    std::fprintf(stderr,
                 "regtest genesis hash mismatch: got %s pinned %s\n",
                 consensus.hashGenesisBlock.GetHex().c_str(),
                 REGTEST_GENESIS_HASH.GetHex().c_str());
    assert(false && "genesis hash mismatch");
  }
  assert(ConsensusInvariantsHold(consensus) && "chainparams consensus invariant violated (see stderr)");

  vFixedSeeds.clear();
}

void GlobalChainParams::Select(ChainType chain) {
  switch (chain) {
  case ChainType::MAIN:
    instance = ChainParams::CreateMainNet();
    break;
  case ChainType::TESTNET:
    instance = ChainParams::CreateTestNet();
    break;
  case ChainType::REGTEST:
    instance = ChainParams::CreateRegTest();
    break;
  }
}

const ChainParams& GlobalChainParams::Get() {
  if (!instance) {
    throw std::runtime_error("GlobalChainParams not initialized - call Select() first");
  }
  return *instance;
}

bool GlobalChainParams::IsInitialized() {
  return instance != nullptr;
}

}
}
