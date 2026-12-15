// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Minimal standalone P2P node process: one NodeContext plus a PeerStack per process.
// Each node is its own process because the vendored net layer holds a process-global mutex for the
// message thread's lifetime. It is the harness for the two-process P2P integration tests.
//
// Usage: specie_node_run <datadir> <listen_port|0> <peer host:port|-> <mine_k> <run_seconds>
//                        <status_file> [owner_hex] [tx_hex]
// Mines <mine_k> regtest blocks (coinbase to <owner_hex> when given), then starts P2P (listen and/or
// dials <peer>). Every 200 ms for <run_seconds> it writes
// "tip=<h> hdr=<best_header_h> mempool=<n> floor=<h>" to <status_file>, then exits.
// Readers parse that line, so keep it in sync with the loop.
// Environment: SPECIE_NET_LOG, SPECIE_SUBMIT_BEFORE_P2P, SPECIE_SET_FLOOR, SPECIE_GRACEFUL_STOP.

#include <node/node_context.hpp>
#include <node/peer_stack.hpp>
#include <tx/transaction.hpp>
#include <mempool/mempool.hpp>
#include <kernel/cs_main.h>
#include <sync.h>

#include <logging.h>

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <string>
#include <thread>
#include <vector>

int main(int argc, char** argv) {
  if (argc < 7 || argc > 9) {
    std::fprintf(
        stderr,
        "usage: %s <datadir> <listen_port|0> <peer|-> <mine_k> <run_seconds> <status_file> [owner_hex] [tx_hex]\n",
        argv[0]);
    return 2;
  }
  const std::string datadir = argv[1];
  const uint16_t listen_port = static_cast<uint16_t>(std::atoi(argv[2]));
  const std::string peer = argv[3];
  const int mine_k = std::atoi(argv[4]);
  const int run_seconds = std::atoi(argv[5]);
  const std::string status_file = argv[6];
  const bool mine_to_owner = (argc >= 8);
  std::vector<uint8_t> submit_tx;
  if (argc == 9) {
    const std::string th = argv[8];
    for (size_t i = 0; i + 1 < th.size(); i += 2)
      submit_tx.push_back(static_cast<uint8_t>(std::stoi(th.substr(i, 2), nullptr, 16)));
  }
  specie::tx::Word owner{};
  if (mine_to_owner) {
    const std::string oh = argv[7];
    if (oh.size() != 96) {
      std::fprintf(stderr, "owner_hex must be 96 hex chars\n");
      return 2;
    }
    for (int i = 0; i < 48; ++i)
      owner[i] = static_cast<uint8_t>(std::stoi(oh.substr(i * 2, 2), nullptr, 16));
  }

  if (std::getenv("SPECIE_NET_LOG")) {
    LogInstance().m_print_to_console = true;
    LogInstance().EnableCategory(BCLog::NET);
    LogInstance().StartLogging();
  }

  auto node = specie::node::NodeContext::Create("regtest", datadir);
  if (!node || !node->Startup()) {
    std::fprintf(stderr, "node startup failed\n");
    return 1;
  }
  for (int i = 0; i < mine_k; ++i) {
    const bool ok =
        mine_to_owner
            ? node->ConnectCoinbaseBlock({{specie::tx::Emission(static_cast<uint64_t>(node->Height()) + 1), owner}})
            : node->ConnectMempoolBlock(owner);
    if (!ok) {
      std::fprintf(stderr, "mine failed at %d\n", i);
      return 1;
    }
  }

  if (std::getenv("SPECIE_SUBMIT_BEFORE_P2P") && !submit_tx.empty()) {
    specie::tx::SpecieTransaction t;
    if (specie::tx::Deserialize(submit_tx, t)) {
      {
        LOCK(::cs_main);
        node->Mempool().Accept(t);
      }
      node->ConnectMempoolBlock(owner);
    }
    submit_tx.clear();
  }

  // spec: def:btcanchor
  if (const char* fh = std::getenv("SPECIE_SET_FLOOR")) {
    const uint64_t H = static_cast<uint64_t>(std::atoi(fh));
    const auto id = node->HeaderIdAtHeight(H);
    if (!id || !node->RaiseFinalityFloor(H, *id)) {
      std::fprintf(stderr,
                   "SPECIE_SET_FLOOR=%llu unavailable: id_H is above the validated tip or "
                   "the floor is already at/above H\n",
                   static_cast<unsigned long long>(H));
      return 1;
    }
    std::fprintf(stderr,
                 "[node] finality floor set to %llu (id_H self-attested)\n",
                 static_cast<unsigned long long>(H));
  }

  specie::node::PeerStack stack(*node);
  specie::node::PeerStack::StartOptions opts;
  if (listen_port != 0)
    opts.listen_port = listen_port;
  if (peer != "-")
    opts.add_nodes = {peer};
  if (!stack.Start(opts)) {
    std::fprintf(stderr, "PeerStack start failed\n");
    return 1;
  }

  const int ticks = run_seconds * 5;
  const int submit_at = ticks / 3;
  const int mine_at = submit_at + 150;
  bool submitted = submit_tx.empty();
  bool mined = submit_tx.empty();
  for (int i = 0; i < ticks; ++i) {
    if (!submitted && i >= submit_at) {
      specie::tx::SpecieTransaction t;
      if (specie::tx::Deserialize(submit_tx, t)) {
        LOCK(::cs_main);
        const auto r = node->Mempool().Accept(t);
        if (r == specie::mempool::AcceptResult::ACCEPTED) {
          specie::tx::Word id{};
          if (specie::tx::Txid(t,
                               node->SigningNetworkId(),
                               static_cast<uint64_t>(node->Height() < 0 ? 0 : node->Height()) + 1,
                               id))
            node->RelayTx(id);
        }
      }
      submitted = true;
    }
    if (!mined && i >= mine_at) {
      node->ConnectMempoolBlock(owner);
      mined = true;
    }
    size_t mp = 0;
    {
      LOCK(::cs_main);
      mp = node->Mempool().Size();
    }
    std::ofstream f(status_file, std::ios::trunc);
    f << "tip=" << node->Height() << " hdr=" << node->BestHeaderHeight() << " mempool=" << mp
      << " floor=" << node->FinalityFloor() << "\n";
    f.close();
    std::this_thread::sleep_for(std::chrono::milliseconds(200));
  }

  if (std::getenv("SPECIE_GRACEFUL_STOP")) {
    std::fprintf(stderr, "[node] graceful Stop() begin\n");
    stack.Stop();
    std::fprintf(stderr, "[node] graceful Stop() done\n");
    return 0;
  }
  std::fflush(stdout);
  std::_Exit(0);
}
