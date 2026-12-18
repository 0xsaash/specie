// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// PostgreSQL-backed IndexStore (libpq), the production store for the indexer.
// It has the same interface as MemIndexStore, and its schema mirrors the row structs 1:1
// (blocks, txs, coins). Only confirmed rows are persisted; the mempool overlay stays in memory
// because it is refetched from the node on every poll.
// The caller serializes all store access with a mutex in serve mode, so a single connection
// without internal locking is enough. Compiled only with -DSPECIE_INDEXER_POSTGRES; the default
// build never links libpq.

#ifndef SPECIE_INDEXER_POSTGRES_INDEX_STORE_HPP
#define SPECIE_INDEXER_POSTGRES_INDEX_STORE_HPP

#include <string>
#include <vector>

#include "index_store.hpp"

struct pg_conn;

namespace specie::indexer {

class PostgresIndexStore : public IndexStore {
public:
  // Connects with a libpq conninfo string and creates the schema; reset truncates confirmed tables.
  explicit PostgresIndexStore(const std::string& conninfo, bool reset = false);
  ~PostgresIndexStore() override;

  void begin_tx() override;
  void commit_tx() override;
  void rollback_tx() override;
  void put_block(const BlockRow&) override;
  void put_tx(const TxRow&) override;
  void put_coin(const CoinRow&) override;
  uint64_t mark_spent(const Hash& commitment, const Hash& spent_txid, uint64_t height, uint32_t vin) override;
  void rollback_above(int64_t keep_height) override;
  std::optional<Hash> hash_at(uint64_t height) const override;
  int64_t indexed_height() const override;
  Stats stats() const override;
  std::optional<AddressSummary> address(const std::string& addr) const override;
  std::optional<BlockRow> block(uint64_t height) const override;
  std::optional<TxRow> tx(const Hash& txid) const override;
  std::vector<InputProvenance> inputs_for_tx(const Hash& txid) const override;
  std::vector<OwnerRoot> distinct_owners() const override;
  std::vector<std::pair<Hash, uint64_t>> history_for_owner(const OwnerRoot& owner) const override;
  uint64_t balance_for_owner(const OwnerRoot& owner) const override;
  void set_mempool(std::vector<WTx> txs) override;
  uint64_t mempool_version() const override;
  std::vector<OwnerRoot> mempool_owners() const override;
  int64_t unconfirmed_for_owner(const OwnerRoot& owner) const override;
  std::vector<Utxo> unspent_for_owner(const OwnerRoot& owner) const override;
  std::vector<Hash> mempool_txids() const override;

private:
  pg_conn* conn_ = nullptr;
  int64_t tip_ = -1;
  bool in_tx_ = false;
  int64_t pre_tx_tip_ = -1;
  std::vector<WTx> mempool_;
  uint64_t mempool_ver_ = 0;

  void recompute_tip();
  bool lookup_coin(const Hash& commitment, OwnerRoot& owner, uint64_t& amount) const;
};

}

#endif
