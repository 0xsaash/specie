// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Declares the output for the -getblockchaininfo STARTUP FLAG (node/init.cpp), which prints chain
// identity from chain parameters alone and exits before any chainstate is opened, hence the fixed
// height 0. This is not the getblockchaininfo RPC, which reads the live tip and lives in
// rpc/node_rpc.cpp; the two answer different questions.

#ifndef SPECIE_RPC_RPC_BLOCKCHAIN_H
#define SPECIE_RPC_RPC_BLOCKCHAIN_H

#include <chainstate/chainparams.hpp>

#include <string>

namespace specie {

// Returns minimal JSON for the active chain: name, genesis hash, rules version, height 0.
std::string RpcGetBlockchainInfo(const specie::chainstate::ChainParams& params);

}

#endif
