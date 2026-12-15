// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implements the -getblockchaininfo startup flag's output: chain identity from chain parameters
// alone, as hand-built JSON. Height is fixed at 0 because no chainstate is opened. The live
// getblockchaininfo RPC is in node_rpc.cpp.

#include <rpc/rpc_blockchain.h>

#include <string>

namespace specie {

std::string RpcGetBlockchainInfo(const specie::chainstate::ChainParams& params) {
  const auto& genesis = params.GenesisBlock();
  std::string out = "{";
  out += "\"chain\":\"" + params.GetChainTypeString() + "\",";
  out += "\"blocks\":0,";
  out += "\"headers\":0,";
  out += "\"bestblockhash\":\"" + genesis.GetHash().ToString() + "\",";
  out += "\"rulesversion\":" + std::to_string(genesis.rulesVersion);
  out += "}";
  return out;
}

}
