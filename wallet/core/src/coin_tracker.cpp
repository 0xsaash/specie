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

bool CoinTracker::watch_owner(const OwnerRoot& owner) {
  return owners_.insert(owner).second;
}

// Drops watched owners not in keep, with their coins; returns how many owners were dropped.
size_t CoinTracker::retain_owners(const std::set<OwnerRoot>& keep) {
  size_t dropped = 0;
  for (auto it = owners_.begin(); it != owners_.end();) {
    if (keep.count(*it)) {
      ++it;
      continue;
    }
    observed_leaves_.erase(*it);
    it = owners_.erase(it);
    ++dropped;
  }
  for (auto it = coins_.begin(); it != coins_.end();) {
    if (keep.count(it->second.owner))
      ++it;
    else
      it = coins_.erase(it);
  }
  for (auto it = unindexed_spends_.begin(); it != unindexed_spends_.end();) {
    std::erase_if(it->second, [&](const auto& owner) { return !keep.contains(owner); });
    if (it->second.empty())
      it = unindexed_spends_.erase(it);
    else
      ++it;
  }
  return dropped;
}

namespace {
constexpr size_t REORG_TRACK_DEPTH = 2016;
}

// Applies one block: marks spent coins, records coins to watched owners, marks paid invoices.
void CoinTracker::process_block(const WBlock& b) {
  if (!b.matured_slots.empty() && b.height >= g_coinbase_maturity) {
    const auto created = b.height - g_coinbase_maturity;
    auto cb = coinbase_at_.find(created);
    if (cb != coinbase_at_.end()) {
      for (const auto& commitment : cb->second) {
        const auto [first, end] = coins_.equal_range(commitment);
        for (auto it = first; it != end; ++it) {
          auto& coin = it->second;
          if (coin.coinbase && coin.height == created)
            coin.slot = b.matured_slots.at(coin.vout);
        }
      }
    }
  }
  auto record_output = [&](const WOutput& o, const Hash& txid, uint32_t pos, uint32_t vout, bool coinbase) {
    auto cc = try_commit_of(o.amount, o.owner, o.salt);
    // Foreign outputs must skip, not throw: one bad output in a hostile block would wedge sync.
    if (!cc)
      return;
    const Hash c = *cc;
    if (owners_.count(o.owner)) {
      Coin coin;
      coin.commitment = c;
      coin.amount = o.amount;
      coin.owner = o.owner;
      coin.salt = o.salt;
      coin.txid = txid;
      coin.vout = vout;
      coin.height = b.height;
      coin.block_hash = b.hash;
      coin.coinbase = coinbase;
      coin.slot = o.slot;
      coin.tx_position = pos;
      const auto [first, end] = coins_.equal_range(c);
      if (std::none_of(first, end, [&](const auto& entry) {
            const auto& prior = entry.second;
            return prior.height == b.height && prior.tx_position == pos && prior.txid == txid && prior.vout == vout;
          }))
        coins_.emplace(c, coin);
      if (coinbase)
        coinbase_at_[b.height].insert(c);
    }
    auto inv = invoices_.find(c);
    if (inv != invoices_.end() && !inv->second.paid) {
      inv->second.paid = true;
      inv->second.paid_height = b.height;
    }
  };
  uint32_t coinbase_outputs = 0;
  unindexed_spends_.erase(b.height);
  for (uint32_t pos = 0; pos < b.txs.size(); ++pos) {
    const auto& tx = b.txs[pos];
    for (uint32_t vin = 0; vin < tx.inputs.size(); ++vin) {
      const auto& input = tx.inputs[vin];
      if (owners_.count(input.owner)) {
        if (input.leaf_index && *input.leaf_index < LEAF_CAPACITY)
          observed_leaves_[input.owner].insert(*input.leaf_index);
        else
          unindexed_spends_[b.height].insert(input.owner);
      }
      const auto [first, end] = coins_.equal_range(input.commitment);
      auto candidate = end;
      for (auto it = first; it != end; ++it) {
        const auto& coin = it->second;
        if (coin.spent && coin.spent_height == b.height && coin.spent_txid == tx.txid &&
            coin.spent_tx_position == pos && coin.spent_input == vin) {
          candidate = end;
          break;
        }
        if (coin.spent || coin.height > b.height || (coin.height == b.height && coin.tx_position >= pos))
          continue;
        if (input.slot && coin.slot != input.slot)
          continue;
        if (candidate == end)
          candidate = it;
      }
      if (candidate != end) {
        auto& coin = candidate->second;
        coin.spent = true;
        coin.spent_height = b.height;
        coin.spent_txid = tx.txid;
        coin.spent_tx_position = pos;
        coin.spent_input = vin;
      }
    }
    for (uint32_t vout = 0; vout < tx.outputs.size(); ++vout)
      record_output(tx.outputs[vout], tx.txid, pos, vout, tx.coinbase);
    if (tx.coinbase)
      coinbase_outputs += tx.outputs.size();
  }
  // Release outputs follow the coinbase outputs under the block hash in the wallet index.
  for (uint32_t i = 0; i < b.releases.size(); ++i)
    record_output(b.releases[i].output(), b.hash, b.txs.size(), coinbase_outputs + i, false);
  block_hashes_[b.height] = b.hash;
  if (int64_t(b.height) > last_scanned_)
    last_scanned_ = int64_t(b.height);
}

// Undoes everything the block at height did, for reorg rollback.
void CoinTracker::disconnect_block(uint64_t height) {
  unindexed_spends_.erase(height);
  coinbase_at_.erase(height);
  for (auto it = coins_.begin(); it != coins_.end();) {
    if (it->second.coinbase && height >= g_coinbase_maturity && it->second.height == height - g_coinbase_maturity)
      it->second.slot.reset();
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
  block_hashes_.erase(height);
  if (last_scanned_ >= int64_t(height))
    last_scanned_ = int64_t(height) - 1;
}

void CoinTracker::scan_range(ChainClient& c, uint64_t from, uint64_t to) {
  (void)scan_range_until(c, from, to, std::chrono::steady_clock::time_point::max());
}

void CoinTracker::rescan_through(ChainClient& c, uint64_t tip) {
  rewind_scan();
  scan_range(c, 0, tip);
  last_node_count_ = tip + 1;
}

uint64_t CoinTracker::scan_range_until(ChainClient& c,
                                       uint64_t from,
                                       uint64_t to,
                                       std::chrono::steady_clock::time_point deadline) {
  Hash parent{};
  if (from > 0 && from <= to) {
    const auto prior = scanned_hash_at(from - 1);
    parent = prior ? *prior : c.get_block_hash(from - 1);
  }
  for (uint64_t h = from; h <= to; ++h) {
    if (h > from && std::chrono::steady_clock::now() >= deadline)
      break;
    const auto block = c.get_linked_block(h, parent);
    process_block(block);
    parent = block.hash;
  }
  return last_scanned_ >= 0 ? uint64_t(last_scanned_) : 0;
}

void CoinTracker::rewind_scan() {
  coins_.clear();
  coinbase_at_.clear();
  for (auto& [comm, inv] : invoices_) {
    (void)comm;
    inv.paid = false;
    inv.paid_height = 0;
  }
  unindexed_spends_.clear();
  block_hashes_.clear();
  last_scanned_ = -1;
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
        rewind_scan();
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
  for (auto first = coins_.begin(); first != coins_.end();) {
    const auto end = coins_.upper_bound(first->first);
    if (std::all_of(first, end, [&](const auto& entry) {
          const auto& coin = entry.second;
          return coin.spent || coin.confirmed(tip, CONFIRM_DEPTH_D);
        })) {
      for (auto it = first; it != end; ++it)
        if (!it->second.spent)
          out.push_back(it->second);
    }
    first = end;
  }
  return out;
}

bool CoinTracker::has_chain_receipt(const OwnerRoot& owner, ChainClient& chain) const {
  for (const auto& [commitment, coin] : coins_)
    if (coin.owner == owner && coin.height < last_node_count_ && chain.get_block_hash(coin.height) == coin.block_hash)
      return true;
  return false;
}

size_t CoinTracker::live_count(const Hash& commitment) const {
  const auto [first, end] = coins_.equal_range(commitment);
  return std::count_if(first, end, [](const auto& item) { return !item.second.spent; });
}

uint32_t CoinTracker::duplicate_sightings(const Hash& commitment) const {
  const auto count = coins_.count(commitment);
  return count ? uint32_t(count - 1) : 0;
}

size_t CoinTracker::duplicate_commitments() const {
  size_t count = 0;
  for (auto it = coins_.begin(); it != coins_.end();) {
    const auto end = coins_.upper_bound(it->first);
    if (std::next(it) != end)
      ++count;
    it = end;
  }
  return count;
}

std::vector<Coin> CoinTracker::coins() const {
  std::vector<Coin> out;
  for (const auto& [c, coin] : coins_)
    out.push_back(coin);
  return out;
}

uint64_t CoinTracker::observed_leaf_floor(const OwnerRoot& owner, const std::vector<LeafRange>& ranges) const {
  const auto it = observed_leaves_.find(owner);
  if (it == observed_leaves_.end())
    return 0;
  return observed_leaf_floor_in(it->second, ranges);
}

std::optional<RecoveryLeafSet> CoinTracker::observed_recovery_leaves(const OwnerRoot& owner) const {
  const auto found = observed_leaves_.find(owner);
  if (found == observed_leaves_.end())
    return std::nullopt;
  const auto& leaves = found->second;
  auto it = leaves.lower_bound(DISASTER_LEAF_BEGIN);
  if (it == leaves.end())
    return std::nullopt;
  RecoveryLeafSet bits;
  for (; it != leaves.end(); ++it)
    bits.set(*it - DISASTER_LEAF_BEGIN);
  return bits;
}

bool CoinTracker::has_unindexed_spend(const OwnerRoot& owner) const {
  return std::any_of(unindexed_spends_.begin(), unindexed_spends_.end(), [&](const auto& entry) {
    return entry.second.count(owner);
  });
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
