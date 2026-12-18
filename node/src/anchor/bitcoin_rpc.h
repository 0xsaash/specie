// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Minimal synchronous JSON-RPC client for a Bitcoin node, over the vendored HTTP client.
// It is the transport that feeds the anchor watcher (block count, block hash, verbose block) and
// lets the anchor publisher delegate transaction building and signing to the node's wallet.
// Authentication is HTTP basic auth, from 'user:password' or a cookie credential string.
// Every transport, HTTP or JSON-RPC error is reported by throwing std::runtime_error.

#ifndef SPECIE_ANCHOR_BITCOIN_RPC_H
#define SPECIE_ANCHOR_BITCOIN_RPC_H

#include "anchor/anchor.h"

#include <uint256.h>
#include <univalue.h>

#include <cstdint>
#include <string>

namespace specie::anchor {

struct BitcoinRpcConfig {
  std::string host{"127.0.0.1"};
  uint16_t port{8332};
  std::string endpoint{"/"};
  std::string credential;
  int timeout_secs{30};
};

class BitcoinRpc {
public:
  explicit BitcoinRpc(BitcoinRpcConfig cfg) : m_cfg(std::move(cfg)) {}

  // Calls a JSON-RPC method (params must be an array or null) and returns its result; throws on error.
  UniValue Call(const std::string& method, const UniValue& params = UniValue(UniValue::VARR));

  int64_t GetBlockCount();
  std::string GetBlockHash(int64_t height);
  UniValue GetBlock(const std::string& block_hash, int verbosity = 2);

  // Uses the node wallet (createraw, fund, sign, send); the wallet must be funded and the
  // endpoint should target it, e.g. /wallet/<name>.
  // Publishes an OP_RETURN anchor for (height, id) via the node wallet and returns the txid.
  std::string PublishAnchor(uint64_t specie_height,
                            const AnchorId& id,
                            const AnchorMagic& magic = ANCHOR_MAGIC_MAINNET);

private:
  BitcoinRpcConfig m_cfg;
};

}

#endif
