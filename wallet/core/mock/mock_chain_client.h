// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// In-memory ChainClient for wallet tests, backed by a regtest-style fixture chain.
// Blocks are appended at contiguous heights starting from 0. get_coin reports the canonical state
// at the tip: whether a coin is created, unspent and mature, with coinbase deferred insertion honored.
// The mock is permissive: it reports the node as synced and unpruned.

#ifndef SPECIE_WALLET_MOCK_CHAIN_CLIENT_H
#define SPECIE_WALLET_MOCK_CHAIN_CLIENT_H

#include <map>
#include <set>
#include <vector>

#include "specie/wallet/chain_client.h"

namespace specie::wallet::mock {

class MockChainClient : public ChainClient {
  bool node_network_synced() override { return true; }
  uint64_t node_prune_height() override { return 0; }

public:
  // Appends a block at its height, which must be the next height.
  void add_block(const WBlock& b);
  // Advances the tip by the given number of empty blocks.
  void add_empty_blocks(uint64_t count);
  // Drops all blocks above the height and rebuilds the derived coin state.
  void reorg_to(uint64_t height);

  uint64_t get_base_fee() override { return 0; }
  uint64_t get_block_count() override;
  Hash get_best_block_hash() override;
  WBlock get_block(uint64_t height) override;
  CoinStatus get_coin(const Hash& commitment) override;

  // Sets the unconfirmed transaction overlay returned by get_mempool.
  void set_mempool(std::vector<WTx> txs) { mempool_ = std::move(txs); }
  std::vector<WTx> get_mempool() override { return mempool_; }

private:
  struct Created {
    uint64_t amount;
    uint64_t height;
    bool coinbase;
  };
  std::vector<WBlock> blocks_;
  std::map<Hash, Created> created_;
  std::set<Hash> spent_;
  std::vector<WTx> mempool_;
};

}

#endif
