// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Shim for rpc/server_util.h: the Ensure* boundary for the net RPCs.
// Bitcoin's server_util pulls in the whole node aggregate (coins engine, mempool, fee estimator,
// mining interface). This shim declares only the Ensure* helpers net.cpp uses, bound in
// server_util_shim.cpp to the minimal NodeContext carrying the PeerStack's net objects.

#ifndef SPECIE_RPC_SHIM_RPC_SERVER_UTIL_H
#define SPECIE_RPC_SHIM_RPC_SERVER_UTIL_H

#include <node/context.h>

#include <any>

class CConnman;
class PeerManager;
class BanMan;
class AddrMan;
class ArgsManager;

node::NodeContext& EnsureAnyNodeContext(const std::any& context);

CConnman& EnsureConnman(const node::NodeContext& node);
PeerManager& EnsurePeerman(const node::NodeContext& node);
BanMan& EnsureBanman(const node::NodeContext& node);
AddrMan& EnsureAddrman(const node::NodeContext& node);

BanMan& EnsureAnyBanman(const std::any& context);
AddrMan& EnsureAnyAddrman(const std::any& context);
ArgsManager& EnsureAnyArgsman(const std::any& context);
const CTxMemPool& EnsureAnyMemPool(const std::any& context);

#endif
