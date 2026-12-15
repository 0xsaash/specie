// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Integration test: two in-process PeerStacks open and hold a TCP connection over loopback.
// Node B listens; node A dials it as an added node. Both run the full net stack (connection manager
// and peer manager) over their own chainstate. Each side must hold exactly one connection, and still
// hold it 2 s later.
// Scope: in one process no P2P message is exchanged. The message-handler mutex is process-global and
// the first stack's handler thread holds it for its lifetime, so the second stack never sends its
// VERSION; the diagnostic line prints zero bytes received and no fully connected peer on either side.
// This test therefore cannot detect a magic or version mismatch. The version/verack handshake is
// checked across two processes by peer_2proc_sync_test.

#include <node/node_context.hpp>
#include <node/peer_stack.hpp>
#include <net.h>

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <string>
#include <thread>

// Peers that completed the version/verack handshake and are not being disconnected.
static size_t FullyConnected(specie::node::PeerStack& st) {
  size_t n = 0;
  st.Connman().ForEachNode([&n](CNode*) { ++n; });
  return n;
}

// The protocol version this stack recorded from its single peer's VERSION message (0 if none).
static int PeerVersion(specie::node::PeerStack& st) {
  std::vector<CNodeStats> v;
  st.Connman().GetNodeStats(v);
  return v.size() == 1 ? v[0].nVersion : -1;
}

// Bytes this stack has received from its single peer.
static long long PeerRecvBytes(specie::node::PeerStack& st) {
  std::vector<CNodeStats> v;
  st.Connman().GetNodeStats(v);
  return v.size() == 1 ? static_cast<long long>(v[0].nRecvBytes) : -1;
}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  namespace fs = std::filesystem;
  using namespace std::chrono_literals;
  const uint16_t PORT = 31787;

  const fs::path dirA = fs::temp_directory_path() / "specie_handshake_A";
  const fs::path dirB = fs::temp_directory_path() / "specie_handshake_B";
  fs::remove_all(dirA);
  fs::remove_all(dirB);
  fs::create_directories(dirA);
  fs::create_directories(dirB);

  auto nodeA = specie::node::NodeContext::Create("regtest", dirA);
  auto nodeB = specie::node::NodeContext::Create("regtest", dirB);
  if (!nodeA || !nodeA->Startup() || !nodeB || !nodeB->Startup()) {
    std::fprintf(stderr, "FAIL: NodeContext startup\n");
    return 1;
  }

  specie::node::PeerStack A(*nodeA);
  specie::node::PeerStack B(*nodeB);

  specie::node::PeerStack::StartOptions optB;
  optB.listen_port = PORT;
  std::printf("starting B (listen %u)...\n", PORT);
  if (!B.Start(optB)) {
    std::fprintf(stderr, "FAIL: B.Start (could not bind 127.0.0.1:%u?)\n", PORT);
    return 1;
  }
  std::printf("B started; starting A (dial B)...\n");
  specie::node::PeerStack::StartOptions optA;
  optA.add_nodes = {std::string("127.0.0.1:") + std::to_string(PORT)};
  if (!A.Start(optA)) {
    std::fprintf(stderr, "FAIL: A.Start\n");
    return 1;
  }
  std::printf("A started; polling for connection...\n");

  bool established = false;
  for (int i = 0; i < 100; ++i) {
    if (A.PeerCount() == 1 && B.PeerCount() == 1) {
      established = true;
      break;
    }
    if (i % 20 == 0)
      std::printf("  t=%.1fs A=%zu B=%zu\n", i * 0.1, A.PeerCount(), B.PeerCount());
    std::this_thread::sleep_for(100ms);
  }
  std::printf("after connect: A=%zu B=%zu (fully connected A=%zu B=%zu, peer version A=%d B=%d, "
              "bytes received A=%lld B=%lld)\n",
              A.PeerCount(),
              B.PeerCount(),
              FullyConnected(A),
              FullyConnected(B),
              PeerVersion(A),
              PeerVersion(B),
              PeerRecvBytes(A),
              PeerRecvBytes(B));

  bool persisted = false;
  if (established) {
    std::this_thread::sleep_for(2s);
    persisted = (A.PeerCount() == 1 && B.PeerCount() == 1);
    std::printf("after 2s: A=%zu B=%zu\n", A.PeerCount(), B.PeerCount());
  }

  fs::remove_all(dirA);
  fs::remove_all(dirB);

  const bool ok = established && persisted;
  std::printf(ok ? "peer_connection_test OK: two PeerStacks establish + hold a TCP connection (in-process, no "
                   "messages exchanged)\n"
                 : "FAIL: connection did not establish+persist\n");

  std::fflush(stdout);
  std::_Exit(ok ? 0 : 1);
}
