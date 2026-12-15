// Copyright (c) 2025 The Specie developers
// Distributed under the MIT software license
// Per-network chain parameters: chain type, consensus constants, genesis header, and defaults.
//
// ConsensusParams holds the values that every node on a network must agree on (proof-of-work limit,
// ASERT difficulty settings, coinbase maturity ring depth, base-fee target, and the Specie and
// Bitcoin anchoring checkpoints). ChainParams adds non-consensus defaults such as the port and seeds.
// Mainnet, testnet and regtest each derive from it, and GlobalChainParams selects the active one.

#pragma once

#include "chainstate/block.hpp"
#include <arith_uint256.h>
#include <uint256.h>

#include <array>
#include <cassert>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace specie {
namespace chainstate {

// The network a node runs on: mainnet, public testnet, or local regtest.
enum class ChainType { MAIN, TESTNET, REGTEST };

// Returns the signing-domain network id (mainnet 1, testnet 2, regtest 3) for a chain type.
inline uint32_t SigningNetworkId(ChainType t) {
  switch (t) {
  case ChainType::MAIN:
    return 1u;
  case ChainType::TESTNET:
    return 2u;
  default:
    return 3u;
  }
}

// Consensus-critical constants that all nodes of one network must share.
struct ConsensusParams {
  uint256 powLimit;
  int64_t nPowTargetSpacing;

  int64_t nASERTHalfLife;
  int32_t nASERTAnchorHeight;

  uint256 hashGenesisBlock;

  uint256 nMinimumChainWork;

  int32_t nNetworkExpirationInterval;
  int32_t nNetworkExpirationGracePeriod;

  int32_t nCoinbaseMaturity{128};

  uint32_t nRingDepth{7};

  int64_t nBaseFeeTargetPayload{16744448};

  uint64_t nAnchorFloorHeight{0};
  std::array<uint8_t, 48> anchorFloorRoot{};
};

// True iff ring depth is in [1, 63) and coinbase maturity equals 1 << ring depth.
[[nodiscard]] bool ConsensusInvariantsHold(const ConsensusParams& c);

// Parameters of one network: consensus values, port, genesis header, seeds, anchor checkpoint.
class ChainParams {
public:
  ChainParams() = default;
  virtual ~ChainParams() = default;

  const ConsensusParams& GetConsensus() const { return consensus; }
  uint32_t GetNetworkMagic() const;
  uint16_t GetDefaultPort() const { return nDefaultPort; }
  const CBlockHeader& GenesisBlock() const { return genesis; }
  ChainType GetChainType() const { return chainType; }
  std::string GetChainTypeString() const;
  const std::vector<std::string>& FixedSeeds() const { return vFixedSeeds; }

  // Default Bitcoin header used as the trust root of the SPV anchor chain; empty if none ships.
  const std::string& BtcAnchorCheckpointHex() const { return btcAnchorCheckpointHex; }
  int64_t BtcAnchorCheckpointHeight() const { return btcAnchorCheckpointHeight; }

  static std::unique_ptr<ChainParams> CreateMainNet();
  static std::unique_ptr<ChainParams> CreateTestNet();
  static std::unique_ptr<ChainParams> CreateRegTest();

protected:
  ConsensusParams consensus{};
  uint16_t nDefaultPort{};
  ChainType chainType{ChainType::MAIN};
  CBlockHeader genesis;
  std::vector<std::string> vFixedSeeds;
  std::string btcAnchorCheckpointHex;
  int64_t btcAnchorCheckpointHeight{0};
};

class CMainParams : public ChainParams {
public:
  CMainParams();
};

class CTestNetParams : public ChainParams {
public:
  CTestNetParams();
};

class CRegTestParams : public ChainParams {
public:
  CRegTestParams();
};

class GlobalChainParams {
public:
  static void Select(ChainType chain);
  static const ChainParams& Get();
  static bool IsInitialized();

private:
  static std::unique_ptr<ChainParams> instance;
};

CBlockHeader CreateGenesisBlock(uint32_t nTime,
                                uint32_t nNonce,
                                uint32_t nBits,
                                int32_t nVersion = 1,
                                uint32_t ring_depth = 7);

}
}
