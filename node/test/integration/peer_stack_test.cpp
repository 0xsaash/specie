// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// peer_stack_test: the live P2P stack constructs, starts its threads, and stops cleanly.
// The stack is PeerManager, CConnman, AddrMan, BanMan and the scheduler, built over the shims that
// wrap a real NodeContext chain. No port is bound and no peers connect, so the test checks the
// assembly and thread lifecycle in isolation. It also checks that a default Start() comes up fully
// isolated: no listener, no outbound connections, no discovery.

#include <node/node_context.hpp>
#include <node/peer_stack.hpp>

#include <cstdio>
#include <filesystem>

int main() {
  namespace fs = std::filesystem;
  const fs::path dir = fs::temp_directory_path() / "specie_peerstack_test";
  fs::remove_all(dir);
  fs::create_directories(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  if (!node || !node->Startup()) {
    std::fprintf(stderr, "FAIL: NodeContext startup\n");
    return 1;
  }

  {
    specie::node::PeerStack stack(*node);
    std::printf("peer_stack_test: stack constructed\n");
    if (!stack.Start()) {
      std::fprintf(stderr, "FAIL: PeerStack::Start\n");
      return 1;
    }
    std::printf("peer_stack_test: stack started\n");
    // A default Start() must open no networking; a default listen port or discovery would expose the node.
    if (stack.IsNetworking()) {
      std::fprintf(stderr, "FAIL: default Start() came up networking (isolation default regressed)\n");
      return 1;
    }
    std::printf("peer_stack_test: default Start() is isolated (not networking)\n");
    stack.Stop();
    std::printf("peer_stack_test: stack stopped\n");
  }

  fs::remove_all(dir);
  std::printf("peer_stack_test OK\n");
  return 0;
}
