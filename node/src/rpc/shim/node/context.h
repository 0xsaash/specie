// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Shim for node/context.h: a minimal node::NodeContext for the vendored net RPCs.
// Bitcoin's NodeContext is a large aggregate; the vendored net.cpp reads only the net objects
// (connman, peerman, and similar). This shim carries just those as raw pointers, bound by the node to
// the PeerStack's CConnman, PeerManager, BanMan and AddrMan, plus the Specie node pointer so the
// node_rpc methods share one RPC context.

#ifndef SPECIE_RPC_SHIM_NODE_CONTEXT_H
#define SPECIE_RPC_SHIM_NODE_CONTEXT_H

#include <txmempool.h>

class CConnman;
class PeerManager;
class BanMan;
class AddrMan;
class ArgsManager;
class ChainstateManager;
class ValidationSignals;
class NetGroupManager;
namespace node {
class Warnings;
}
namespace specie::node {
class NodeContext;
}

namespace node {

struct NodeContext {
  CConnman* connman{nullptr};
  PeerManager* peerman{nullptr};
  BanMan* banman{nullptr};
  AddrMan* addrman{nullptr};
  CTxMemPool* mempool{nullptr};
  Warnings* warnings{nullptr};
  ArgsManager* args{nullptr};
  ChainstateManager* chainman{nullptr};
  ValidationSignals* validation_signals{nullptr};
  NetGroupManager* netgroupman{nullptr};
  specie::node::NodeContext* unode{nullptr};
};

}

#endif
