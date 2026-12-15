// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Which network selectors Specie serves, and the error for the ones it refuses.
// The vendored shell's ChainType includes SIGNET and TESTNET4, but Specie has only mainnet, testnet
// and regtest. A selector for a network Specie does not serve must be refused with an error, never
// mapped to another network: mapping signet to mainnet would start an operator who asked for an
// isolated test network on production, with real peers, chain and funds.
#ifndef SPECIE_UTIL_SPECIE_NETWORKS_H
#define SPECIE_UTIL_SPECIE_NETWORKS_H

#include <util/chaintype.h>

#include <optional>
#include <string_view>

namespace specie {

// True iff the shell ChainType names a network Specie serves (main, testnet, regtest).
inline constexpr bool IsSpecieNetwork(ChainType chain) {
  switch (chain) {
  case ChainType::MAIN:
  case ChainType::TESTNET:
  case ChainType::REGTEST:
    return true;
  case ChainType::SIGNET:
  case ChainType::TESTNET4:
    return false;
  }
  return false;
}

// Error text for a selector naming a network Specie does not serve.
inline const char* kUnsupportedNetworkError =
    "that network is not served by Specie. Specie has three: mainnet, testnet and regtest. "
    "`signet` and `testnet4` are Bitcoin networks inherited from the vendored shell and are refused here "
    "rather than silently run as another network (signet previously started MAINNET)";

// Parses mainnet, testnet or regtest to a ChainType; any other string yields nullopt.
inline std::optional<ChainType> SpecieChainTypeFromString(std::string_view s) {
  if (s == "mainnet")
    return ChainType::MAIN;
  if (s == "testnet")
    return ChainType::TESTNET;
  if (s == "regtest")
    return ChainType::REGTEST;
  return std::nullopt;
}

}

#endif
