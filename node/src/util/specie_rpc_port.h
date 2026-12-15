// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Default JSON-RPC ports for Specie, chosen to differ from Bitcoin's.
// Specie reads a Bitcoin node over JSON-RPC (the anchor client defaults to 127.0.0.1:8332), so a
// Specie node and a Bitcoin node on one host must not share ports. Sharing would also let the
// anchor client read Specie's own getblockcount and verify against the wrong chain.
// The daemon and the CLI both resolve the port through SpecieDefaultRpcPort so they cannot diverge.
#ifndef SPECIE_UTIL_SPECIE_RPC_PORT_H
#define SPECIE_UTIL_SPECIE_RPC_PORT_H

#include <util/chaintype.h>

#include <cstdint>

namespace specie {

inline constexpr uint16_t RPC_PORT_MAIN = 9591;
inline constexpr uint16_t RPC_PORT_TESTNET = 19591;
inline constexpr uint16_t RPC_PORT_REGTEST = 29591;

// Default RPC port for a chain type; unserved selectors map to their nearest Specie network.
inline constexpr uint16_t SpecieDefaultRpcPort(ChainType chain) {
  switch (chain) {
  case ChainType::TESTNET:
  case ChainType::TESTNET4:
    return RPC_PORT_TESTNET;
  case ChainType::REGTEST:
    return RPC_PORT_REGTEST;
  case ChainType::MAIN:
  case ChainType::SIGNET:
    break;
  }
  return RPC_PORT_MAIN;
}

}

#endif
