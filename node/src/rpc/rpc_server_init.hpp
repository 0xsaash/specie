// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Start/stop interface for the node's HTTP JSON-RPC server.
// Drives httpserver and httprpc (cookie auth) and registers the Specie node methods. The live node is
// passed as a NodeContext& whose accessor-only interface keeps the chain's uint256 out of this
// (Bitcoin-uint256) translation unit.

#ifndef SPECIE_RPC_RPC_SERVER_INIT_HPP
#define SPECIE_RPC_RPC_SERVER_INIT_HPP

#include <string>

namespace specie::node {
class NodeContext;
class PeerStack;
}

namespace specie::rpc {

// Settings for the RPC server: datadir, chain name, bind address and port (0 = chain default).
struct RpcServerOptions {
  std::string datadir;
  std::string chaintype{"regtest"};
  std::string bind{"127.0.0.1"};
  int port{0};
};

// Binds the loopback RPC server, registers methods, writes the cookie; true once listening.
bool StartNodeRpcServer(specie::node::NodeContext& node,
                        const RpcServerOptions& opts,
                        specie::node::PeerStack* peers = nullptr);

// Shuts down RPC and HTTP in order and leaves the server safe to start again.
void StopNodeRpcServer();

}

#endif
