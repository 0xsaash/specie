// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Definitions for the rpc/server_util.h shim used by the vendored net RPCs.
//
// Each Ensure* function pulls one subsystem (connection manager, peer manager, ban manager,
// address manager, args manager) out of the minimal node::NodeContext, or throws a JSON-RPC
// error when that subsystem is absent. This is the boundary the vendored net RPC code binds to.

#include <rpc/server_util.h>
#include <rpc/protocol.h>
#include <rpc/request.h>

#include <stdexcept>

node::NodeContext& EnsureAnyNodeContext(const std::any& context) {
  auto* node = std::any_cast<node::NodeContext*>(&const_cast<std::any&>(context));
  if (!node || !*node) {
    throw JSONRPCError(RPC_INTERNAL_ERROR, "Node context not found");
  }
  return **node;
}

CConnman& EnsureConnman(const node::NodeContext& node) {
  if (!node.connman) {
    throw JSONRPCError(RPC_CLIENT_P2P_DISABLED, "Error: Peer-to-peer functionality missing or disabled");
  }
  return *node.connman;
}

PeerManager& EnsurePeerman(const node::NodeContext& node) {
  if (!node.peerman) {
    throw JSONRPCError(RPC_CLIENT_P2P_DISABLED, "Error: Peer-to-peer functionality missing or disabled");
  }
  return *node.peerman;
}

BanMan& EnsureBanman(const node::NodeContext& node) {
  if (!node.banman) {
    throw JSONRPCError(RPC_DATABASE_ERROR, "Error: Ban database not loaded");
  }
  return *node.banman;
}

AddrMan& EnsureAddrman(const node::NodeContext& node) {
  if (!node.addrman) {
    throw JSONRPCError(RPC_CLIENT_P2P_DISABLED, "Error: Address manager functionality missing or disabled");
  }
  return *node.addrman;
}

BanMan& EnsureAnyBanman(const std::any& context) {
  return EnsureBanman(EnsureAnyNodeContext(context));
}
AddrMan& EnsureAnyAddrman(const std::any& context) {
  return EnsureAddrman(EnsureAnyNodeContext(context));
}

ArgsManager& EnsureAnyArgsman(const std::any& context) {
  node::NodeContext& node = EnsureAnyNodeContext(context);
  if (!node.args) {
    throw JSONRPCError(RPC_INTERNAL_ERROR, "Args manager not found");
  }
  return *node.args;
}

const CTxMemPool& EnsureAnyMemPool(const std::any& context) {
  node::NodeContext& node = EnsureAnyNodeContext(context);
  if (node.mempool) {
    return *node.mempool;
  }
  static const CTxMemPool kEmptyMempool{};
  return kEmptyMempool;
}
