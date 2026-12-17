// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// mock_chain_client.cpp: in-memory chain client for wallet tests.
// Blocks are appended contiguously; created and spent commitments are tracked so get_coin reports
// liveness and amount, treating spent and immature coinbase coins as not live.
// reorg_to truncates the chain and rebuilds the derived state.

#include "mock_chain_client.h"

#include <stdexcept>

#include "specie/wallet/abi.h"
#include "specie/wallet/consts.h"

namespace specie::wallet::mock {

void MockChainClient::add_block(const WBlock& b) {
  if (b.height != blocks_.size())
    throw std::invalid_argument("MockChainClient: non-contiguous block height");
  WBlock stored = b;
  if (stored.height > 0 && stored.prev_hash == Hash{})
    stored.prev_hash = blocks_.back().hash;
  for (const auto& tx : stored.txs) {
    for (const auto& in : tx.inputs)
      spent_.insert(in.commitment);
    for (const auto& o : tx.outputs) {
      Hash c{};
      specie_commit(o.amount, o.owner.data(), o.salt.data(), c.data());
      created_[c] = Created{o.amount, stored.height, tx.coinbase};
    }
  }
  blocks_.push_back(std::move(stored));
}

void MockChainClient::add_empty_blocks(uint64_t count) {
  for (uint64_t i = 0; i < count; ++i) {
    WBlock b;
    b.height = blocks_.size();
    add_block(b);
  }
}

void MockChainClient::reorg_to(uint64_t height) {
  if (height + 1 < blocks_.size())
    blocks_.resize(size_t(height + 1));
  created_.clear();
  spent_.clear();
  for (const auto& b : blocks_) {
    for (const auto& tx : b.txs) {
      for (const auto& in : tx.inputs)
        spent_.insert(in.commitment);
      for (const auto& o : tx.outputs) {
        Hash c{};
        specie_commit(o.amount, o.owner.data(), o.salt.data(), c.data());
        created_[c] = Created{o.amount, b.height, tx.coinbase};
      }
    }
  }
}

uint64_t MockChainClient::get_block_count() {
  return blocks_.size();
}

Hash MockChainClient::get_best_block_hash() {
  return blocks_.empty() ? Hash{} : blocks_.back().hash;
}

WBlock MockChainClient::get_block(uint64_t height) {
  if (height >= blocks_.size())
    throw std::out_of_range("MockChainClient: no such height");
  return blocks_[height];
}

CoinStatus MockChainClient::get_coin(const Hash& commitment) {
  CoinStatus st;
  auto it = created_.find(commitment);
  if (it == created_.end())
    return st;
  if (spent_.count(commitment))
    return st;
  uint64_t tip = blocks_.empty() ? 0 : blocks_.back().height;
  if (it->second.coinbase && tip < it->second.height + COINBASE_MATURITY_BLOCKS)
    return st;
  st.live = true;
  st.amount = it->second.amount;
  return st;
}

}
