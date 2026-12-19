// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Body-scan coin discovery, invoice ledger and balances.
// The CoinTracker watches a set of owner roots, ingests blocks, tracks created and spent coins,
// and reports confirmed versus maturing-coinbase balances. It detects and rolls back reorgs,
// and its invoice ledger watches precomputed commitments through the getcoin fast path or by scan.

#ifndef SPECIE_WALLET_COIN_TRACKER_H
#define SPECIE_WALLET_COIN_TRACKER_H

#include <chrono>
#include <cstdint>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "specie/wallet/chain_client.h"
#include "specie/wallet/coin.h"
#include "specie/wallet/recovery_leaves.h"

namespace specie::wallet {

class CoinTracker {
public:
  // Registers an owner root (address) to scan for; idempotent.
  bool watch_owner(const OwnerRoot& owner);

  // Rebuilds the active-chain view while retaining observed leaves and watched addresses.
  void rewind_scan();

  // Drops watched owners not in keep, with their coins; returns how many owners were dropped.
  size_t retain_owners(const std::set<OwnerRoot>& keep);

  // Ingests one parsed block: claims outputs to watched owners and marks spent inputs.
  void process_block(const WBlock& b);

  // Scans the inclusive height range [from, to] from the chain.
  void scan_range(ChainClient& c, uint64_t from, uint64_t to);
  // Rebuilds the chain view from genesis through the supplied snapshot height.
  void rescan_through(ChainClient& c, uint64_t tip);
  // Like scan_range but stops between blocks after the deadline; returns the height reached.
  uint64_t scan_range_until(ChainClient& c, uint64_t from, uint64_t to, std::chrono::steady_clock::time_point deadline);
  uint64_t last_node_count() const { return last_node_count_; }
  std::optional<Hash> scanned_hash_at(uint64_t height) const {
    auto it = block_hashes_.find(height);
    return it == block_hashes_.end() ? std::nullopt : std::optional<Hash>(it->second);
  }

  // A capped or deadline-limited call returns a partial height; that is safe, since fewer
  // confirmations only make the freshness gate fail closed.
  // Reorg-safe incremental scan to the tip, bounded by blocks and deadline; returns height.
  uint64_t sync(ChainClient& c,
                uint64_t max_blocks = 0,
                std::chrono::steady_clock::time_point deadline = std::chrono::steady_clock::time_point::max());

  // Undoes one block: drops coins it created and un-spends coins it spent.
  void disconnect_block(uint64_t height);

  struct Balance {
    uint64_t confirmed = 0;
    uint64_t immature = 0;
  };
  // Confirmed and immature-coinbase balances at the given tip.
  Balance balance(uint64_t tip) const;

  // Coins usable by the tx builder: live, unspent and mature.
  std::vector<Coin> spendable(uint64_t tip) const;

  // All known coins, including spent and immature ones.
  std::vector<Coin> coins() const;
  // A spent or immature output counts if its creating block is still on the active chain.
  bool has_chain_receipt(const OwnerRoot& owner, ChainClient& chain) const;
  size_t live_count(const Hash& commitment) const;
  uint32_t duplicate_sightings(const Hash& commitment) const;
  size_t duplicate_commitments() const;

  // Observed signatures stay public across disconnects. Only leaves inside the device's ranges count.
  uint64_t observed_leaf_floor(const OwnerRoot& owner, const std::vector<LeafRange>& ranges) const;
  std::optional<RecoveryLeafSet> observed_recovery_leaves(const OwnerRoot& owner) const;
  bool has_unindexed_spend(const OwnerRoot& owner) const;

  // Count of distinct confirmed txids spending coins of owner: a lower bound on leaves used.
  size_t distinct_spend_txids_for(const OwnerRoot& owner) const;

  // Registers an expected payment and returns its watched commitment.
  Hash watch_invoice(uint64_t amount, const OwnerRoot& owner, const Salt& salt);
  // Marks watched invoices paid via getcoin; returns how many became paid.
  size_t poll_invoices(ChainClient& c);
  std::vector<Invoice> invoices() const;

  int64_t last_scanned() const { return last_scanned_; }

  void set_reorg_logger(std::function<void(const std::string&)> fn) { reorg_log_ = std::move(fn); }

  // Drops all scan-derived state so the next sync re-ingests from genesis.
  void reset() {
    owners_.clear();
    coins_.clear();
    observed_leaves_.clear();
    unindexed_spends_.clear();
    coinbase_at_.clear();
    invoices_.clear();
    block_hashes_.clear();
    last_scanned_ = -1;
  }

private:
  std::set<OwnerRoot> owners_;
  std::multimap<Hash, Coin> coins_;
  std::map<OwnerRoot, std::set<uint32_t>> observed_leaves_;
  std::map<uint64_t, std::set<OwnerRoot>> unindexed_spends_;
  std::map<uint64_t, std::set<Hash>> coinbase_at_;
  uint64_t last_node_count_ = 0;
  std::map<Hash, Invoice> invoices_;
  std::map<uint64_t, Hash> block_hashes_;
  int64_t last_scanned_ = -1;
  std::function<void(const std::string&)> reorg_log_;
};

}

#endif
