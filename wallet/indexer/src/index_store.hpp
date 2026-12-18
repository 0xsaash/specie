// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Storage abstraction for the explorer indexer, plus an in-memory implementation.
// The indexer watches all owners (unlike the wallet's coin tracker, which watches only its own)
// and writes one row per block, transaction, coin and spend.
// IndexStore is the seam: MemIndexStore keeps everything in std::map and needs no dependencies;
// PostgresIndexStore implements the same interface for production, with a schema that mirrors
// these row structs one to one.

#ifndef SPECIE_INDEXER_INDEX_STORE_HPP
#define SPECIE_INDEXER_INDEX_STORE_HPP

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

#include "specie/wallet/coin.h"
#include "specie/wallet/sha256.h"

namespace specie::indexer {

using specie::wallet::Hash;
using specie::wallet::OwnerRoot;
using specie::wallet::WTx;

inline std::string tohex(const uint8_t* p, size_t n) {
  static const char* d = "0123456789abcdef";
  std::string s;
  s.reserve(n * 2);
  for (size_t i = 0; i < n; ++i) {
    s += d[p[i] >> 4];
    s += d[p[i] & 15];
  }
  return s;
}
template <size_t N> inline std::string tohex(const std::array<uint8_t, N>& a) {
  return tohex(a.data(), N);
}

struct BlockRow {
  uint64_t height = 0;
  Hash hash{};
  uint32_t tx_count = 0;
  int64_t time = 0;
};
struct TxRow {
  Hash txid{};
  uint64_t height = 0;
  bool coinbase = false;
  uint32_t nin = 0, nout = 0;
  uint64_t fee = 0;
};
struct CoinRow {
  Hash commitment{};
  uint64_t amount = 0;
  OwnerRoot owner{};
  std::string address;
  Hash created_txid{};
  uint32_t vout = 0;
  uint64_t height = 0;
  bool coinbase = false;
  bool spent = false;
  Hash spent_txid{};
  uint64_t spent_height = 0;
  uint32_t spent_vin = 0;
};
struct Stats {
  int64_t tip = -1;
  uint64_t blocks = 0, txs = 0, coins = 0, utxos = 0, unspent_supply = 0;
};
struct AddressSummary {
  std::string address;
  uint64_t balance = 0, received = 0, coin_count = 0, utxo_count = 0;
};
struct Utxo {
  Hash tx_hash{};
  uint32_t tx_pos = 0;
  int64_t height = 0;
  uint64_t value = 0;
};
struct InputProvenance {
  uint64_t amount = 0;
  OwnerRoot owner{};
  int64_t created_height = 0;
  int64_t created_time = 0;
  bool coinbase = false;
};

// Abstract store of indexed blocks, transactions, coins, spends and the mempool overlay.
class IndexStore {
public:
  virtual ~IndexStore() = default;
  virtual void begin_tx() {}
  virtual void commit_tx() {}
  virtual void rollback_tx() {}
  virtual void put_block(const BlockRow&) = 0;
  virtual void put_tx(const TxRow&) = 0;
  virtual void put_coin(const CoinRow&) = 0;
  virtual uint64_t mark_spent(const Hash& commitment, const Hash& spent_txid, uint64_t height, uint32_t vin) = 0;
  virtual void rollback_above(int64_t keep_height) = 0;
  virtual std::optional<Hash> hash_at(uint64_t height) const = 0;
  virtual int64_t indexed_height() const = 0;
  virtual Stats stats() const = 0;
  virtual std::optional<AddressSummary> address(const std::string& addr) const = 0;
  virtual std::optional<BlockRow> block(uint64_t height) const = 0;
  virtual std::optional<TxRow> tx(const Hash& txid) const = 0;
  virtual std::vector<InputProvenance> inputs_for_tx(const Hash& txid) const = 0;
  virtual std::vector<OwnerRoot> distinct_owners() const = 0;
  virtual std::vector<std::pair<Hash, uint64_t>> history_for_owner(const OwnerRoot& owner) const = 0;
  virtual uint64_t balance_for_owner(const OwnerRoot& owner) const = 0;

  virtual void set_mempool(std::vector<WTx> txs) = 0;
  virtual uint64_t mempool_version() const = 0;
  virtual std::vector<OwnerRoot> mempool_owners() const = 0;
  virtual int64_t unconfirmed_for_owner(const OwnerRoot& owner) const = 0;
  virtual std::vector<Utxo> unspent_for_owner(const OwnerRoot& owner) const = 0;
  virtual std::vector<Hash> mempool_txids() const = 0;
};

// In-memory, std::map-backed IndexStore; PostgresIndexStore is the persistent alternative.
class MemIndexStore : public IndexStore {
  std::map<uint64_t, BlockRow> blocks_;
  std::map<std::string, TxRow> txs_;
  std::map<std::string, CoinRow> coins_;
  int64_t tip_ = -1;
  bool in_tx_ = false;
  int64_t pre_tx_tip_ = -1;
  std::vector<std::pair<uint64_t, std::optional<BlockRow>>> undo_blocks_;
  std::vector<std::pair<std::string, std::optional<TxRow>>> undo_txs_;
  std::vector<std::pair<std::string, std::optional<CoinRow>>> undo_coins_;
  std::vector<WTx> mempool_;
  uint64_t mempool_ver_ = 0;
  void recompute_tip() { tip_ = blocks_.empty() ? -1 : int64_t(blocks_.rbegin()->first); }

  const CoinRow* spent_coin(const Hash& commitment) const {
    auto it = coins_.find(tohex(commitment));
    return it == coins_.end() ? nullptr : &it->second;
  }
  bool mempool_touches(const WTx& tx, const OwnerRoot& owner) const {
    for (const auto& o : tx.outputs)
      if (o.owner == owner)
        return true;
    for (const auto& in : tx.inputs)
      if (const CoinRow* c = spent_coin(in.commitment))
        if (c->owner == owner)
          return true;
    return false;
  }

public:
  void begin_tx() override {
    in_tx_ = true;
    pre_tx_tip_ = tip_;
    undo_blocks_.clear();
    undo_txs_.clear();
    undo_coins_.clear();
  }
  void commit_tx() override {
    in_tx_ = false;
    undo_blocks_.clear();
    undo_txs_.clear();
    undo_coins_.clear();
  }
  void rollback_tx() override {
    if (!in_tx_)
      return;
    for (auto it = undo_coins_.rbegin(); it != undo_coins_.rend(); ++it) {
      if (it->second)
        coins_[it->first] = *it->second;
      else
        coins_.erase(it->first);
    }
    for (auto it = undo_txs_.rbegin(); it != undo_txs_.rend(); ++it) {
      if (it->second)
        txs_[it->first] = *it->second;
      else
        txs_.erase(it->first);
    }
    for (auto it = undo_blocks_.rbegin(); it != undo_blocks_.rend(); ++it) {
      if (it->second)
        blocks_[it->first] = *it->second;
      else
        blocks_.erase(it->first);
    }
    tip_ = pre_tx_tip_;
    in_tx_ = false;
    undo_blocks_.clear();
    undo_txs_.clear();
    undo_coins_.clear();
  }

  void put_block(const BlockRow& b) override {
    if (in_tx_) {
      auto it = blocks_.find(b.height);
      undo_blocks_.emplace_back(b.height, it == blocks_.end() ? std::nullopt : std::optional<BlockRow>(it->second));
    }
    blocks_[b.height] = b;
    if (int64_t(b.height) > tip_)
      tip_ = int64_t(b.height);
  }
  void put_tx(const TxRow& t) override {
    const std::string k = tohex(t.txid);
    if (in_tx_) {
      auto it = txs_.find(k);
      undo_txs_.emplace_back(k, it == txs_.end() ? std::nullopt : std::optional<TxRow>(it->second));
    }
    txs_[k] = t;
  }
  void put_coin(const CoinRow& c) override {
    const std::string k = tohex(c.commitment);
    if (in_tx_) {
      auto it = coins_.find(k);
      undo_coins_.emplace_back(k, it == coins_.end() ? std::nullopt : std::optional<CoinRow>(it->second));
    }
    coins_[k] = c;
  }

  uint64_t mark_spent(const Hash& c, const Hash& stx, uint64_t h, uint32_t vin) override {
    const std::string k = tohex(c);
    auto it = coins_.find(k);
    if (it == coins_.end())
      return 0;
    if (in_tx_)
      undo_coins_.emplace_back(k, std::optional<CoinRow>(it->second));
    it->second.spent = true;
    it->second.spent_txid = stx;
    it->second.spent_height = h;
    it->second.spent_vin = vin;
    return it->second.amount;
  }

  void rollback_above(int64_t keep) override {
    for (auto it = blocks_.begin(); it != blocks_.end();)
      it = (int64_t(it->first) > keep) ? blocks_.erase(it) : std::next(it);
    for (auto it = txs_.begin(); it != txs_.end();)
      it = (int64_t(it->second.height) > keep) ? txs_.erase(it) : std::next(it);
    for (auto it = coins_.begin(); it != coins_.end();) {
      if (int64_t(it->second.height) > keep) {
        it = coins_.erase(it);
        continue;
      }
      if (it->second.spent && int64_t(it->second.spent_height) > keep) {
        it->second.spent = false;
        it->second.spent_txid = Hash{};
        it->second.spent_height = 0;
        it->second.spent_vin = 0;
      }
      ++it;
    }
    recompute_tip();
  }

  std::optional<Hash> hash_at(uint64_t h) const override {
    auto it = blocks_.find(h);
    if (it == blocks_.end())
      return std::nullopt;
    return it->second.hash;
  }
  int64_t indexed_height() const override { return tip_; }

  Stats stats() const override {
    Stats s;
    s.tip = tip_;
    s.blocks = blocks_.size();
    s.txs = txs_.size();
    s.coins = coins_.size();
    for (const auto& [k, c] : coins_)
      if (!c.spent) {
        ++s.utxos;
        s.unspent_supply += c.amount;
      }
    return s;
  }

  std::optional<AddressSummary> address(const std::string& addr) const override {
    AddressSummary a;
    a.address = addr;
    bool found = false;
    for (const auto& [k, c] : coins_) {
      if (c.address != addr)
        continue;
      found = true;
      ++a.coin_count;
      a.received += c.amount;
      if (!c.spent) {
        ++a.utxo_count;
        a.balance += c.amount;
      }
    }
    return found ? std::optional<AddressSummary>(a) : std::nullopt;
  }

  std::optional<BlockRow> block(uint64_t height) const override {
    auto it = blocks_.find(height);
    if (it == blocks_.end())
      return std::nullopt;
    return it->second;
  }
  std::optional<TxRow> tx(const Hash& txid) const override {
    auto it = txs_.find(tohex(txid));
    if (it == txs_.end())
      return std::nullopt;
    return it->second;
  }
  std::vector<InputProvenance> inputs_for_tx(const Hash& txid) const override {
    const std::string tx = tohex(txid);
    std::vector<std::pair<uint32_t, InputProvenance>> tmp;
    for (const auto& [k, c] : coins_) {
      if (!c.spent || tohex(c.spent_txid) != tx)
        continue;
      int64_t ctime = 0;
      auto b = blocks_.find(c.height);
      if (b != blocks_.end())
        ctime = b->second.time;
      tmp.push_back({c.spent_vin, InputProvenance{c.amount, c.owner, int64_t(c.height), ctime, c.coinbase}});
    }
    std::sort(tmp.begin(), tmp.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
    std::vector<InputProvenance> out;
    out.reserve(tmp.size());
    for (auto& [vi, p] : tmp)
      out.push_back(p);
    return out;
  }

  std::vector<OwnerRoot> distinct_owners() const override {
    std::set<OwnerRoot> s;
    for (const auto& [k, c] : coins_)
      s.insert(c.owner);
    return {s.begin(), s.end()};
  }
  std::vector<std::pair<Hash, uint64_t>> history_for_owner(const OwnerRoot& owner) const override {
    std::map<std::string, std::pair<Hash, uint64_t>> by_txid;
    for (const auto& [k, c] : coins_) {
      if (c.owner != owner)
        continue;
      by_txid[tohex(c.created_txid)] = {c.created_txid, c.height};
      if (c.spent)
        by_txid[tohex(c.spent_txid)] = {c.spent_txid, c.spent_height};
    }
    std::vector<std::pair<Hash, uint64_t>> out;
    out.reserve(by_txid.size());
    for (const auto& [k, v] : by_txid)
      out.push_back(v);
    std::sort(out.begin(), out.end(), [](const auto& a, const auto& b) { return a.second < b.second; });
    for (const auto& tx : mempool_)
      if (mempool_touches(tx, owner))
        out.push_back({tx.txid, 0});
    return out;
  }
  uint64_t balance_for_owner(const OwnerRoot& owner) const override {
    uint64_t b = 0;
    for (const auto& [k, c] : coins_)
      if (c.owner == owner && !c.spent)
        b += c.amount;
    return b;
  }

  void set_mempool(std::vector<WTx> txs) override {
    mempool_ = std::move(txs);
    ++mempool_ver_;
  }
  uint64_t mempool_version() const override { return mempool_ver_; }
  std::vector<OwnerRoot> mempool_owners() const override {
    std::set<OwnerRoot> s;
    for (const auto& tx : mempool_) {
      for (const auto& o : tx.outputs)
        s.insert(o.owner);
      for (const auto& in : tx.inputs)
        if (const CoinRow* c = spent_coin(in.commitment))
          s.insert(c->owner);
    }
    return {s.begin(), s.end()};
  }
  int64_t unconfirmed_for_owner(const OwnerRoot& owner) const override {
    int64_t delta = 0;
    for (const auto& tx : mempool_) {
      for (const auto& o : tx.outputs)
        if (o.owner == owner)
          delta += int64_t(o.amount);
      for (const auto& in : tx.inputs)
        if (const CoinRow* c = spent_coin(in.commitment))
          if (c->owner == owner)
            delta -= int64_t(c->amount);
    }
    return delta;
  }
  std::vector<Utxo> unspent_for_owner(const OwnerRoot& owner) const override {
    std::vector<Utxo> out;
    for (const auto& [k, c] : coins_)
      if (c.owner == owner && !c.spent)
        out.push_back(Utxo{c.created_txid, c.vout, int64_t(c.height), c.amount});
    std::sort(out.begin(), out.end(), [](const Utxo& a, const Utxo& b) { return a.height < b.height; });
    for (const auto& tx : mempool_)
      for (uint32_t v = 0; v < tx.outputs.size(); ++v)
        if (tx.outputs[v].owner == owner)
          out.push_back(Utxo{tx.txid, v, 0, tx.outputs[v].amount});
    return out;
  }
  std::vector<Hash> mempool_txids() const override {
    std::vector<Hash> out;
    out.reserve(mempool_.size());
    for (const auto& tx : mempool_)
      out.push_back(tx.txid);
    return out;
  }

  void save(const std::string& path) const {
    const std::string tmp = path + ".tmp";
    std::vector<uint8_t> buf;
    auto u64 = [&](uint64_t v) {
      const auto* p = reinterpret_cast<const uint8_t*>(&v);
      buf.insert(buf.end(), p, p + 8);
    };
    auto u32 = [&](uint32_t v) {
      const auto* p = reinterpret_cast<const uint8_t*>(&v);
      buf.insert(buf.end(), p, p + 4);
    };
    auto raw = [&](const uint8_t* p, size_t n) { buf.insert(buf.end(), p, p + n); };
    const char magic[4] = {'S', 'P', 'I', 'X'};
    raw(reinterpret_cast<const uint8_t*>(magic), 4);
    u32(3);
    u64(blocks_.size());
    for (const auto& [h, b] : blocks_) {
      u64(b.height);
      raw(b.hash.data(), 48);
      u32(b.tx_count);
      u64(uint64_t(b.time));
    }
    u64(txs_.size());
    for (const auto& [k, t] : txs_) {
      raw(t.txid.data(), 48);
      u64(t.height);
      uint8_t cb = t.coinbase;
      raw(&cb, 1);
      u32(t.nin);
      u32(t.nout);
      u64(t.fee);
    }
    u64(coins_.size());
    for (const auto& [k, c] : coins_) {
      raw(c.commitment.data(), 48);
      u64(c.amount);
      raw(c.owner.data(), 48);
      u32(uint32_t(c.address.size()));
      raw(reinterpret_cast<const uint8_t*>(c.address.data()), c.address.size());
      raw(c.created_txid.data(), 48);
      u32(c.vout);
      u64(c.height);
      uint8_t cb = c.coinbase;
      raw(&cb, 1);
      uint8_t sp = c.spent;
      raw(&sp, 1);
      raw(c.spent_txid.data(), 48);
      u64(c.spent_height);
      u32(c.spent_vin);
    }
    const auto digest = specie::wallet::sha256(buf.data(), buf.size());
    buf.insert(buf.end(), digest.begin(), digest.end());

    std::ofstream f(tmp, std::ios::binary | std::ios::trunc);
    if (!f)
      return;
    f.write(reinterpret_cast<const char*>(buf.data()), std::streamsize(buf.size()));
    f.close();
    std::error_code ec;
    std::filesystem::rename(tmp, path, ec);
  }

  bool load(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f)
      return false;
    std::vector<uint8_t> buf((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    constexpr size_t DIGEST = 32;
    if (buf.size() < 4 + 4 + DIGEST)
      return false;
    const size_t body = buf.size() - DIGEST;
    const auto want = specie::wallet::sha256(buf.data(), body);
    if (!std::equal(want.begin(), want.end(), buf.begin() + std::ptrdiff_t(body)))
      return false;

    size_t off = 0;
    auto need = [&](size_t n) { return off + n <= body; };
    auto u64 = [&](uint64_t& v) {
      std::memcpy(&v, buf.data() + off, 8);
      off += 8;
    };
    auto u32 = [&](uint32_t& v) {
      std::memcpy(&v, buf.data() + off, 4);
      off += 4;
    };
    auto rd = [&](uint8_t* p, size_t n) {
      std::memcpy(p, buf.data() + off, n);
      off += n;
    };
    const uint32_t MAX_ADDR = 4096;

    if (!need(4) || buf[0] != 'S' || buf[1] != 'P' || buf[2] != 'I' || buf[3] != 'X')
      return false;
    off = 4;
    uint32_t ver = 0;
    if (!need(4))
      return false;
    u32(ver);
    const uint64_t max_count = body;

    std::map<uint64_t, BlockRow> blocks;
    std::map<std::string, TxRow> txs;
    std::map<std::string, CoinRow> coins;

    uint64_t nb = 0;
    if (!need(8))
      return false;
    u64(nb);
    if (nb > max_count)
      return false;
    for (uint64_t i = 0; i < nb; ++i) {
      const size_t rec = 8 + 48 + 4 + (ver >= 2 ? 8u : 0u);
      if (!need(rec))
        return false;
      BlockRow b;
      u64(b.height);
      rd(b.hash.data(), 48);
      u32(b.tx_count);
      if (ver >= 2) {
        uint64_t t = 0;
        u64(t);
        b.time = int64_t(t);
      }
      blocks[b.height] = b;
    }
    uint64_t nt = 0;
    if (!need(8))
      return false;
    u64(nt);
    if (nt > max_count)
      return false;
    for (uint64_t i = 0; i < nt; ++i) {
      if (!need(48 + 8 + 1 + 4 + 4 + 8))
        return false;
      TxRow t;
      rd(t.txid.data(), 48);
      u64(t.height);
      uint8_t cb = 0;
      rd(&cb, 1);
      t.coinbase = cb;
      u32(t.nin);
      u32(t.nout);
      u64(t.fee);
      txs[tohex(t.txid)] = t;
    }
    uint64_t nc = 0;
    if (!need(8))
      return false;
    u64(nc);
    if (nc > max_count)
      return false;
    for (uint64_t i = 0; i < nc; ++i) {
      if (!need(48 + 8 + 48 + 4))
        return false;
      CoinRow c;
      rd(c.commitment.data(), 48);
      u64(c.amount);
      rd(c.owner.data(), 48);
      uint32_t al = 0;
      u32(al);
      if (al > MAX_ADDR || !need(al))
        return false;
      c.address.resize(al);
      if (al)
        rd(reinterpret_cast<uint8_t*>(&c.address[0]), al);
      if (!need(48 + 4 + 8 + 1 + 1 + 48 + 8 + (ver >= 2 ? 4u : 0u)))
        return false;
      rd(c.created_txid.data(), 48);
      u32(c.vout);
      u64(c.height);
      uint8_t cb = 0;
      rd(&cb, 1);
      c.coinbase = cb;
      uint8_t sp = 0;
      rd(&sp, 1);
      c.spent = sp;
      rd(c.spent_txid.data(), 48);
      u64(c.spent_height);
      if (ver >= 2)
        u32(c.spent_vin);
      coins[tohex(c.commitment)] = c;
    }
    blocks_ = std::move(blocks);
    txs_ = std::move(txs);
    coins_ = std::move(coins);
    recompute_tip();
    return true;
  }
};

}

#endif
