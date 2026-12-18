// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The wallet core's view of the node, expressed as the ChainClient interface.
// Tests run against a mock or regtest fixture; the real RPC client implements the same interface.
// It covers block reads for scanning, coin lookup (getcoin), broadcast, regtest mining and the
// mempool, plus the node-status facts the one-time-signature sign gate depends on.

#ifndef SPECIE_WALLET_CHAIN_CLIENT_H
#define SPECIE_WALLET_CHAIN_CLIENT_H

#include <cstdint>

#include <stdexcept>
#include <string>
#include <vector>

#include "specie/wallet/coin.h"

namespace specie::wallet {

// Whether a commitment is live in the state tree, and its amount.
struct CoinStatus {
  bool live = false;
  uint64_t amount = 0;
};

// Result of a regtest mine-to-owner call: the new tip height and the mined block hashes.
struct MineResult {
  uint64_t height = 0;
  std::vector<std::string> block_hashes;
};

// All inputs are reported by the same node, so this is a heuristic: colluding peers still pass.
// True iff the node is at the network tip and has at least min_peers connections.
inline bool node_sync_ok(bool ibd, int64_t blocks, int64_t headers, int64_t nconn, int min_peers) {
  return !ibd && blocks == headers && nconn >= min_peers;
}

// The node's self-reported sync and chain posture, used for display and the sign gate.
struct NodeStatus {
  bool known = false;
  bool ibd = false;
  int64_t blocks = -1;
  int64_t headers = -1;
  int64_t connections = -1;
  std::string chain;
};

// Abstract node access used by the wallet; defaults suit mocks and fixtures.
class ChainClient {
public:
  virtual ~ChainClient() = default;

  virtual NodeStatus node_status() { return {}; }
  virtual Hash get_block_hash(uint64_t height) { return get_block(height).hash; }

  virtual uint64_t get_block_count() = 0;
  virtual Hash get_best_block_hash() = 0;

  // Returns the tip header's base fee. A failed read must throw before the wallet prices a spend.
  virtual uint64_t get_base_fee() = 0;

  // Pure virtual on purpose: a permissive default would let an implementation sign with no
  // network check, which risks reusing a one-time key.
  // True iff the node is at the network tip and adequately peered; each client must decide.
  virtual bool node_network_synced() = 0;

  // The node's lowest on-disk block height (0 when unpruned); each client must decide.
  virtual uint64_t node_prune_height() = 0;

  virtual WBlock get_block(uint64_t height) = 0;

  // Return the next block only if it extends the history already scanned.
  WBlock get_linked_block(uint64_t height, const Hash& parent) {
    WBlock block = get_block(height);
    if (block.height != height || (height != 0 && block.prev_hash != parent))
      throw std::runtime_error("CHAIN_SCAN_CHANGED: block does not extend the scanned chain; retry the scan");
    return block;
  }

  // Looks up a commitment in the node's state tree via JSON-RPC.
  virtual CoinStatus get_coin(const Hash& commitment) = 0;

  virtual uint64_t wait_for_new_block(int) {
    uint64_t n = get_block_count();
    return n ? n - 1 : 0;
  }

  virtual Hash broadcast(const std::vector<uint8_t>&) {
    throw std::runtime_error("broadcast: not supported by this ChainClient");
  }

  virtual MineResult mine_to_owner(const std::string&, int) {
    throw std::runtime_error("mine_to_owner: not supported by this ChainClient");
  }

  // Return every listed transaction, or throw if the mempool cannot be read in full.
  virtual std::vector<WTx> get_mempool() { throw std::runtime_error("get_mempool: unavailable"); }
};

}

#endif
