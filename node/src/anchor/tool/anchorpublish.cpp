// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// specie-anchorpublish: posts one Specie anchor (height, header id) to Bitcoin.
// The connected Bitcoin node's wallet funds, signs and broadcasts the transaction, so no Bitcoin keys
// are handled locally. Prints the Bitcoin txid.
//
// Usage:
//   specie-anchorpublish <btc_host> <btc_port> <user:pass> <specie_height> <id_hex> [wallet_endpoint]
//   e.g. specie-anchorpublish 127.0.0.1 18332 alice:secret 12345 <64-hex-id> /wallet/anchorer
// id_hex is the 32-byte header identifier at that height, as served by the getanchor RPC.

#include "anchor/anchor.h"
#include "anchor/bitcoin_rpc.h"
#include "anchor/credential.h"

#include <util/strencodings.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <string>
#include <vector>

int main(int argc, char** argv) {
  if (argc < 6) {
    std::fprintf(stderr,
                 "usage: %s <btc_host> <btc_port> <user:pass> <specie_height> <id_hex> [wallet_endpoint]\n",
                 argv[0]);
    return 2;
  }
  specie::anchor::BitcoinRpcConfig cfg;
  cfg.host = argv[1];
  cfg.port = static_cast<uint16_t>(std::atoi(argv[2]));
  try {
    cfg.credential = specie::anchor::ResolveCredential(argv[3]);
  } catch (const std::exception& e) {
    std::fprintf(stderr, "FATAL: %s\n", e.what());
    return 1;
  }
  cfg.endpoint = (argc >= 7) ? argv[6] : "/";
  const uint64_t height = static_cast<uint64_t>(std::atoll(argv[4]));

  const auto id_bytes = ParseHex(argv[5]);
  if (id_bytes.size() != 32) {
    std::fprintf(stderr, "ERROR: <id_hex> is not a 32-byte (64-hex) value\n");
    return 2;
  }
  specie::anchor::AnchorId id{};
  std::copy(id_bytes.begin(), id_bytes.end(), id.begin());

  specie::anchor::BitcoinRpc rpc(cfg);
  try {
    const std::string txid = rpc.PublishAnchor(height, id);
    std::printf("published anchor: specie_height=%llu id=%s  ->  btc_txid=%s\n",
                (unsigned long long)height,
                HexStr(id).c_str(),
                txid.c_str());
    return 0;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "ERROR: %s\n", e.what());
    return 1;
  }
}
