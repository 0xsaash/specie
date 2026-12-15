// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// PeerStack: the live P2P message stack.
// Assembles and owns the vendored networking objects (CConnman, AddrMan, BanMan, CScheduler,
// node::Warnings) and the shims (a ChainstateManager over the node's live chainstate, a CTxMemPool
// stub, a BlockManager bound to the live index and body store), and builds the PeerManager over them.
// With default StartOptions the stack comes up without a listen socket or automatic outbound
// connections, so it can be exercised in isolation.

#ifndef SPECIE_NODE_PEER_STACK_HPP
#define SPECIE_NODE_PEER_STACK_HPP

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <vector>

class CConnman;
class PeerManager;
class BanMan;
class AddrMan;
class NetGroupManager;
class CTxMemPool;
namespace node {
class Warnings;
}

namespace specie::node {

class NodeContext;

class PeerStack {
public:
  explicit PeerStack(NodeContext& node);
  ~PeerStack();
  PeerStack(const PeerStack&) = delete;
  PeerStack& operator=(const PeerStack&) = delete;

  // Networking choices for Start(); the defaults leave the stack fully isolated.
  struct StartOptions {
    std::optional<uint16_t> listen_port;
    std::string bind_address;
    std::vector<std::string> add_nodes;
    std::vector<std::string> connect_nodes;
    std::vector<std::string> seed_nodes;
    bool discover{false};
    int max_connections{0};
  };

  // Starts the scheduler, connection manager and peer tasks; idempotent, false on failure.
  bool Start(const StartOptions& opts);
  bool Start() { return Start(StartOptions{}); }
  // Interrupts and joins the network threads; idempotent and called by the destructor.
  void Stop();

  // Returns the number of connected peers, inbound and outbound.
  size_t PeerCount() const;

  CConnman& Connman() const;
  PeerManager& Peerman() const;
  BanMan& Banman() const;
  AddrMan& Addrman() const;
  NetGroupManager& Netgroup() const;
  CTxMemPool& Mempool() const;
  ::node::Warnings& Warnings() const;

  // True if the last Start() listened, dialed manual peers or enabled discovery.
  bool IsNetworking() const { return m_networking; }

private:
  struct Impl;
  std::unique_ptr<Impl> m_impl;
  NodeContext* m_node{nullptr};
  bool m_networking{false};
};

}

#endif
