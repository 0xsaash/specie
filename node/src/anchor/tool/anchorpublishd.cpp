// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// specie-anchorpublishd: automated anchor producer daemon, counterpart of specie-anchord.
// On a timer it asks the Specie node for the commitment to anchor (getanchor) and publishes it to
//     Bitcoin
// through the Bitcoin node's wallet (create, fund, sign, send). Each Specie height is published
//     at most
// once. Regular anchors let full nodes advance their finality floor.
//
// Usage:
//   specie-anchorpublishd <specie_host> <specie_port> <specie_user:pass> \
//       <btc_host> <btc_port> <btc_user:pass> [<confirmations=6> [<interval_secs=600>
//       [<btc_wallet_endpoint=/>]]]
// A <user:pass> may be @<path> to read the credential from a file; this daemon holds a spending key.

#include "anchor/anchor.h"
#include "anchor/bitcoin_rpc.h"
#include "anchor/credential.h"

#include <stdexcept>
#include <uint256.h>
#include <util/strencodings.h>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <string>
#include <thread>

namespace {
std::atomic<bool> g_stop{false};
void OnSignal(int) {
  g_stop.store(true);
}
}

int main(int argc, char** argv) {
  if (argc < 7) {
    std::fprintf(stderr,
                 "usage: %s <specie_host> <specie_port> <specie_user:pass> <btc_host> <btc_port> <btc_user:pass>\n"
                 "          [<confirmations=6> [<interval_secs=600> [<btc_wallet_endpoint=/>]]]\n"
                 "  confirmations: Specie-side depth below the tip to anchor (getanchor arg; default 6).\n"
                 "  Either <user:pass> may be given as @<path> to read the credential from a FILE instead of the\n"
                 "  command line — @<datadir>/.cookie for the Specie node, @<btc_datadir>/.cookie for Bitcoin.\n"
                 "  argv is world-readable (ps, /proc/<pid>/cmdline), and the BITCOIN credential here can SPEND:\n"
                 "  publishing is createraw -> fund -> sign -> send against a funded wallet.\n",
                 argv[0]);
    return 2;
  }

  specie::anchor::BitcoinRpcConfig spc;
  spc.host = argv[1];
  spc.port = static_cast<uint16_t>(std::atoi(argv[2]));
  specie::anchor::BitcoinRpcConfig btc;
  btc.host = argv[4];
  btc.port = static_cast<uint16_t>(std::atoi(argv[5]));
  try {
    spc.credential = specie::anchor::ResolveCredential(argv[3]);
    btc.credential = specie::anchor::ResolveCredential(argv[6]);
  } catch (const std::exception& e) {
    std::fprintf(stderr, "FATAL: %s\n", e.what());
    return 1;
  }
  const int confs = (argc >= 8) ? std::atoi(argv[7]) : 6;
  const int interval = (argc >= 9) ? std::atoi(argv[8]) : 600;
  btc.endpoint = (argc >= 10) ? argv[9] : "/";

  std::signal(SIGINT, OnSignal);
  std::signal(SIGTERM, OnSignal);

  specie::anchor::BitcoinRpc spc_rpc(spc);
  specie::anchor::BitcoinRpc btc_rpc(btc);
  int64_t last_published = -1;

  std::fprintf(stderr,
               "specie-anchorpublishd: anchoring Specie tip-%d every %ds; publishing via Bitcoin "
               "%s:%u%s\n",
               confs,
               interval,
               btc.host.c_str(),
               btc.port,
               btc.endpoint.c_str());

  while (!g_stop.load()) {
    try {
      UniValue p(UniValue::VARR);
      p.push_back(confs);
      const UniValue a = spc_rpc.Call("getanchor", p);
      const int64_t H = a["height"].getInt<int64_t>();
      if (H > last_published) {
        const std::string id_hex = a["id"].get_str();
        const auto id_bytes = ParseHex(id_hex);
        if (id_bytes.size() != 32)
          throw std::runtime_error("getanchor returned a malformed id: " + id_hex);
        specie::anchor::AnchorId id{};
        std::copy(id_bytes.begin(), id_bytes.end(), id.begin());
        specie::anchor::AnchorMagic magic = specie::anchor::ANCHOR_MAGIC_MAINNET;
        if (a.exists("magic") && a["magic"].isStr() && a["magic"].get_str().size() == 4) {
          const std::string m = a["magic"].get_str();
          std::copy(m.begin(), m.end(), magic.begin());
        }
        const std::string txid = btc_rpc.PublishAnchor(static_cast<uint64_t>(H), id, magic);
        std::printf("published specie_height=%lld id=%s -> btc_txid=%s\n", (long long)H, id_hex.c_str(), txid.c_str());
        last_published = H;
      }
    } catch (const std::exception& e) {
      std::fprintf(stderr, "publish error (will retry): %s\n", e.what());
    }
    for (int slept = 0; slept < interval && !g_stop.load(); ++slept)
      std::this_thread::sleep_for(std::chrono::seconds(1));
  }
  std::fprintf(stderr, "specie-anchorpublishd: stopped.\n");
  return 0;
}
