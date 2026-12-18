// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The indexing engine of the explorer backend.
// It is the wallet's chain-reading machinery with the "only my owners" filter removed: it reuses
// RealChainClient::get_block (full body parse), specie_commit (the coin commitment) and
// encode_address (owner to address), then writes every output and spend to the store.
// Reorg-safe: each pass walks back while the chain's block hash at the stored tip differs
// from the stored one, rolling the store back before indexing forward.

#ifndef SPECIE_INDEXER_INDEXER_HPP
#define SPECIE_INDEXER_INDEXER_HPP

#include <cstdint>
#include <cstdio>
#include <exception>

#include "specie/wallet/address.h"
#include "specie/wallet/chain_client.h"
#include "specie/wallet/specie_wallet.h"
#include "index_store.hpp"

namespace specie::indexer {

// Syncs an IndexStore from a ChainClient, handling reorgs and failed blocks.
class Indexer {
  specie::wallet::ChainClient& chain_;
  IndexStore& store_;
  specie::wallet::Network net_;

public:
  Indexer(specie::wallet::ChainClient& c, IndexStore& s, specie::wallet::Network net)
      : chain_(c), store_(s), net_(net) {}

  // Indexes block h atomically if it links to the stored parent hash; returns false on a
  // parent-link mismatch (mid-pass reorg), leaving the store untouched so sync_once can roll back
  // and reconcile. All coins (outputs and bridge releases), spends, txs and the block row are
  // written in one store transaction so a crash or write fault mid-block leaves no partial rows.
  bool index_block(uint64_t h) {
    specie::wallet::WBlock b = chain_.get_block(h);
    if (b.height != h)
      return false;
    if (h > 0) {
      const auto prev_stored = store_.hash_at(h - 1);
      if (!prev_stored || b.prev_hash != *prev_stored)
        return false;
    }
    struct TxGuard {
      IndexStore& s;
      bool committed = false;
      explicit TxGuard(IndexStore& store) : s(store) { s.begin_tx(); }
      void commit() {
        s.commit_tx();
        committed = true;
      }
      ~TxGuard() {
        if (!committed)
          s.rollback_tx();
      }
    };
    TxGuard tx_guard(store_);
    uint32_t cb_outputs = 0;
    for (const auto& tx : b.txs) {
      if (tx.coinbase)
        cb_outputs += static_cast<uint32_t>(tx.outputs.size());
      for (uint32_t v = 0; v < tx.outputs.size(); ++v) {
        const auto& o = tx.outputs[v];
        Hash c{};
        ::specie_commit(o.amount, o.owner.data(), o.salt.data(), c.data());
        store_.put_coin(CoinRow{c,
                                o.amount,
                                o.owner,
                                specie::wallet::encode_address(net_, o.owner),
                                tx.txid,
                                v,
                                h,
                                tx.coinbase,
                                false,
                                {},
                                0});
      }
    }
    for (uint32_t ri = 0; ri < b.releases.size(); ++ri) {
      const auto& r = b.releases[ri];
      Hash c{};
      ::specie_commit(r.amount, r.owner.data(), r.salt.data(), c.data());
      store_.put_coin(CoinRow{c,
                              r.amount,
                              r.owner,
                              specie::wallet::encode_address(net_, r.owner),
                              b.hash,
                              cb_outputs + ri,
                              h,
                              false,
                              false,
                              {},
                              0});
    }
    for (const auto& tx : b.txs) {
      uint64_t in_sum = 0;
      for (uint32_t vi = 0; vi < tx.inputs.size(); ++vi)
        in_sum += store_.mark_spent(tx.inputs[vi].commitment, tx.txid, h, vi);
      uint64_t out_sum = 0;
      for (const auto& o : tx.outputs)
        out_sum += o.amount;
      const uint64_t fee = tx.coinbase ? 0 : (in_sum >= out_sum ? in_sum - out_sum : 0);
      store_.put_tx(TxRow{tx.txid, h, tx.coinbase, uint32_t(tx.inputs.size()), uint32_t(tx.outputs.size()), fee});
    }
    const int64_t btime = b.mediantime > 0 ? b.mediantime : b.time;
    store_.put_block(BlockRow{h, b.hash, uint32_t(b.txs.size()), btime});
    tx_guard.commit();
    return true;
  }

  void sync_mempool() { store_.set_mempool(chain_.get_mempool()); }

  void handle_reorg(int64_t node_tip) {
    if (node_tip < store_.indexed_height())
      store_.rollback_above(node_tip);
    int64_t h = store_.indexed_height();
    while (h >= 0) {
      auto stored = store_.hash_at(uint64_t(h));
      if (!stored)
        break;
      const Hash chain_hash = chain_.get_block_hash(uint64_t(h));
      if (*stored == chain_hash)
        break;
      store_.rollback_above(h - 1);
      --h;
    }
  }

  void handle_reorg() {
    const uint64_t count = chain_.get_block_count();
    handle_reorg(count ? int64_t(count - 1) : -1);
  }

  // Handles any reorg, indexes new blocks with parent-hash verification, and returns the tip height.
  uint64_t sync_once() {
    static constexpr int kMaxReorgRetries = 8;
    for (int attempt = 0; attempt < kMaxReorgRetries; ++attempt) {
      const uint64_t count = chain_.get_block_count();
      const int64_t tip = count ? int64_t(count - 1) : -1;
      handle_reorg(tip);
      if (tip < 0)
        return 0;
      bool reorg_mid_pass = false;
      for (int64_t h = store_.indexed_height() + 1; h <= tip; ++h) {
        try {
          if (!index_block(uint64_t(h))) {
            std::fprintf(stderr,
                         "[indexer] parent-hash mismatch at height %lld — rolling back and retrying\n",
                         (long long)h);
            reorg_mid_pass = true;
            break;
          }
        } catch (const std::exception& e) {
          if (h == 0) {
            std::fprintf(stderr, "[indexer] skip genesis (height 0): %s\n", e.what());
            continue;
          }
          // A failed block stops the pass instead of being skipped, so the index never has a gap.
          std::fprintf(stderr,
                       "[indexer] HALT at height %lld — refusing to advance past a failed block; "
                       "retrying next poll: %s\n",
                       (long long)h,
                       e.what());
          break;
        }
      }
      if (!reorg_mid_pass)
        break;
    }
    return store_.indexed_height() < 0 ? 0 : uint64_t(store_.indexed_height());
  }
};

}

#endif
