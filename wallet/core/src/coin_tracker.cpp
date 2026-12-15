// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet view of the chain: tracks coins held at watched owners and invoice payments.
// CoinTracker scans blocks from a ChainClient, matches inputs and outputs by commitment, and marks
// coins created or spent. It keeps recent block hashes to detect reorgs and rolls back disconnected
// blocks; a reorg deeper than the tracked window forces a full rescan.
// Blocks come from an untrusted node, so malformed outputs are skipped rather than thrown on.

#include "specie/wallet/coin_tracker.h"

#include <optional>
#include <stdexcept>

#include "specie/wallet/abi.h"

namespace specie::wallet {

namespace {
Hash commit_of(uint64_t amount, const OwnerRoot& owner, const Salt& salt) {
  Hash c{};
  if (specie_commit(amount, owner.data(), salt.data(), c.data()) != SPECIE_SIG_VALID)
    throw std::runtime_error("coin_tracker: commit failed");
  return c;
}
std::optional<Hash> try_commit_of(uint64_t amount, const OwnerRoot& owner, const Salt& salt) {
  Hash c{};
  if (specie_commit(amount, owner.data(), salt.data(), c.data()) != SPECIE_SIG_VALID)
    return std::nullopt;
  return c;
}
}

void CoinTracker::watch_owner(const OwnerRoot& owner) {
  owners_.insert(owner);
}

// Drops watched owners not in keep, with their coins; returns how many owners were dropped.
size_t CoinTracker::retain_owners(const std::set<OwnerRoot>& keep) {
  size_t dropped = 0;
  for (auto it = owners_.begin(); it != owners_.end();) {
    if (keep.count(*it)) {
      ++it;
      continue;
    }
    it = owners_.erase(it);
    ++dropped;
  }
  for (auto it = coins_.begin(); it != coins_.end();) {
    if (keep.count(it->second.owner))
      ++it;
    else
      it = coins_.erase(it);
  }
  return dropped;
}

namespace {
constexpr size_t REORG_TRACK_DEPTH = 2016;
}

// Applies one block: marks spent coins, records coins to watched owners, marks paid invoices.
void CoinTracker::process_block(const WBlock& b) {
  for (const auto& tx : b.txs) {
    for (const auto& in : tx.inputs) {
      auto it = coins_.find(in.commitment);
      if (it != coins_.end() && !it->second.spent) {
        it->second.spent = true;
        it->second.spent_height = b.height;
        it->second.spent_txid = tx.txid;
      }
    }
    for (uint32_t vout = 0; vout < tx.outputs.size(); ++vout) {
      const WOutput& o = tx.outputs[vout];
      auto cc = try_commit_of(o.amount, o.owner, o.salt);
      // Foreign outputs must skip, not throw: one bad output in a hostile block would wedge sync.
      if (!cc)
        continue;
      const Hash c = *cc;
      if (owners_.count(o.owner)) {
        Coin coin;
        coin.commitment = c;
        coin.amount = o.amount;
        coin.owner = o.owner;
        coin.salt = o.salt;
        coin.txid = tx.txid;
        coin.vout = vout;
        coin.height = b.height;
        coin.coinbase = tx.coinbase;
        const auto ins = coins_.emplace(c, coin);
        if (!ins.second && ins.first->second.txid != tx.txid)
          duplicates_[c][tx.txid] = b.height;
      }
      auto inv = invoices_.find(c);
      if (inv != invoices_.end() && !inv->second.paid) {
        inv->second.paid = true;
        inv->second.paid_height = b.height;
      }
    }
  }
  block_hashes_[b.height] = b.hash;
  if (int64_t(b.height) > last_scanned_)
    last_scanned_ = int64_t(b.height);
}

// Undoes everything the block at height did, for reorg rollback.
void CoinTracker::disconnect_block(uint64_t height) {
  for (auto it = coins_.begin(); it != coins_.end();) {
    if (it->second.height == height) {
      it = coins_.erase(it);
      continue;
    }
    if (it->second.spent && it->second.spent_height == height) {
      it->second.spent = false;
      it->second.spent_height = 0;
      it->second.spent_txid = Hash{};
    }
    ++it;
  }
  for (auto& [comm, inv] : invoices_) {
    (void)comm;
    if (inv.paid && inv.paid_height == height) {
      inv.paid = false;
      inv.paid_height = 0;
    }
  }
  for (auto it = duplicates_.begin(); it != duplicates_.end();) {
    for (auto jt = it->second.begin(); jt != it->second.end();) {
      if (jt->second == height)
        jt = it->second.erase(jt);
      else
        ++jt;
    }
    if (it->second.empty())
      it = duplicates_.erase(it);
    else
      ++it;
  }
  block_hashes_.erase(height);
  if (last_scanned_ >= int64_t(height))
    last_scanned_ = int64_t(height) - 1;
}

void CoinTracker::scan_range(ChainClient& c, uint64_t from, uint64_t to) {
  (void)scan_range_until(c, from, to, std::chrono::steady_clock::time_point::max());
}

uint64_t CoinTracker::scan_range_until(ChainClient& c,
                                       uint64_t from,
                                       uint64_t to,
                                       std::chrono::steady_clock::time_point deadline) {
  for (uint64_t h = from; h <= to; ++h) {
    if (h > from && std::chrono::steady_clock::now() >= deadline)
      break;
    process_block(c.get_block(h));
  }
  return last_scanned_ >= 0 ? uint64_t(last_scanned_) : 0;
}

// Rolls back reorged blocks then scans forward, bounded by max_blocks and deadline.
uint64_t CoinTracker::sync(ChainClient& c, uint64_t max_blocks, std::chrono::steady_clock::time_point deadline) {
  uint64_t count = c.get_block_count();
  last_node_count_ = count;
  if (count == 0)
    return 0;
  uint64_t tip = count - 1;
  int disconnected = 0;
  while (last_scanned_ >= 0) {
    const uint64_t h = uint64_t(last_scanned_);
    if (h > tip) {
      disconnect_block(h);
      ++disconnected;
      continue;
    }
    auto rec = block_hashes_.find(h);
    if (rec == block_hashes_.end()) {
      if (disconnected > 0) {
        if (reorg_log_)
          reorg_log_("reorg deeper than REORG_TRACK_DEPTH (" + std::to_string(REORG_TRACK_DEPTH) + ") below height " +
                     std::to_string(h) + " — forcing a full rescan from genesis");
        coins_.clear();
        for (auto& [comm, inv] : invoices_) {
          (void)comm;
          inv.paid = false;
          inv.paid_height = 0;
        }
        duplicates_.clear();
        block_hashes_.clear();
        last_scanned_ = -1;
      }
      break;
    }
    if (rec->second == c.get_block_hash(h))
      break;
    disconnect_block(h);
    ++disconnected;
  }
  const uint64_t from = last_scanned_ < 0 ? 0 : uint64_t(last_scanned_ + 1);
  uint64_t scan_to = tip;
  if (max_blocks > 0 && from <= tip && (tip - from) >= max_blocks)
    scan_to = from + max_blocks - 1;
  if (from <= scan_to)
    scan_to = scan_range_until(c, from, scan_to, deadline);
  while (block_hashes_.size() > REORG_TRACK_DEPTH)
    block_hashes_.erase(block_hashes_.begin());
  return scan_to;
}

// Sums unspent coins into confirmed (mature) and immature amounts at tip.
CoinTracker::Balance CoinTracker::balance(uint64_t tip) const {
  Balance b;
  for (const auto& [c, coin] : coins_) {
    if (coin.spent || coin.height > tip)
      continue;
    if (coin.mature(tip))
      b.confirmed += coin.amount;
    else
      b.immature += coin.amount;
  }
  return b;
}

// Lists unspent coins deep enough to be offered for signing.
std::vector<Coin> CoinTracker::spendable(uint64_t tip) const {
  std::vector<Coin> out;
  for (const auto& [c, coin] : coins_)
    if (!coin.spent && coin.height <= tip && coin.confirmed(tip, CONFIRM_DEPTH_D))
      out.push_back(coin);
  return out;
}

std::vector<Coin> CoinTracker::coins() const {
  std::vector<Coin> out;
  for (const auto& [c, coin] : coins_)
    out.push_back(coin);
  return out;
}

// Counts distinct spending txids for an owner, a lower bound on leaves consumed.
size_t CoinTracker::distinct_spend_txids_for(const OwnerRoot& owner) const {
  std::set<Hash> txids;
  for (const auto& [c, coin] : coins_) {
    (void)c;
    if (coin.spent && coin.owner == owner)
      txids.insert(coin.spent_txid);
  }
  return txids.size();
}

// Registers an invoice and returns its commitment.
Hash CoinTracker::watch_invoice(uint64_t amount, const OwnerRoot& owner, const Salt& salt) {
  Invoice inv;
  inv.amount = amount;
  inv.owner = owner;
  inv.salt = salt;
  inv.commitment = commit_of(amount, owner, salt);
  invoices_.emplace(inv.commitment, inv);
  return inv.commitment;
}

// Marks invoices whose coin is live on the node; returns the number newly paid.
size_t CoinTracker::poll_invoices(ChainClient& c) {
  size_t newly = 0;
  for (auto& [comm, inv] : invoices_) {
    if (inv.paid)
      continue;
    CoinStatus st = c.get_coin(comm);
    if (st.live) {
      inv.paid = true;
      newly++;
    }
  }
  return newly;
}

std::vector<Invoice> CoinTracker::invoices() const {
  std::vector<Invoice> out;
  for (const auto& [c, inv] : invoices_)
    out.push_back(inv);
  return out;
}

}
