// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Adapts a ChainClient to a RecoveryChainView (for recover(), recovery.h) with one block-body scan.
//
// Specie is transparent, so a single pass over every block body yields each output's owner,
// amount, height and coinbase flag, plus the set of spent commitments; an output is spent if its
// commitment was later consumed. Block and mempool spends supply signing-leaf evidence. Pending
// spends also quarantine their live inputs. Header-only; the including translation unit links the ABI
// backend that provides specie_commit.
// All signals come from one node with no cross-validation: a lying or eclipsed node can hide past
// spends, so callers must not treat an empty fence as proof.
#ifndef SPECIE_WALLET_RECOVERY_SCAN_H
#define SPECIE_WALLET_RECOVERY_SCAN_H

#include <map>
#include <optional>
#include <set>
#include <vector>

#include "specie/wallet/abi.h"
#include "specie/wallet/chain_client.h"
#include "specie/wallet/leaf_cursor.h"
#include "specie/wallet/recovery.h"

namespace specie::wallet {

// A partial mempool cannot clear a recovered coin for signing.
inline std::vector<WTx> recovery_mempool(ChainClient& chain) {
  try {
    return chain.get_mempool();
  } catch (const std::exception& e) {
    throw std::runtime_error(std::string("MEMPOOL_UNAVAILABLE: retry after a complete mempool read: ") + e.what());
  }
}

inline std::set<Hash> pending_spend_commitments(ChainClient& chain) {
  std::set<Hash> spent;
  for (const auto& tx : recovery_mempool(chain))
    for (const auto& input : tx.inputs)
      spent.insert(input.commitment);
  return spent;
}

// Recovery chain view built from a full block scan and the mempool of one ChainClient.
class ScanRecoveryView : public RecoveryChainView {
public:
  explicit ScanRecoveryView(ChainClient& chain, std::optional<uint64_t> checkpoint_height = std::nullopt) {
    const uint64_t count = chain.get_block_count();
    tip_ = count ? count - 1 : 0;
    struct Rec {
      OwnerRoot owner;
      Out out;
      Hash commitment;
      std::optional<uint32_t> slot;
    };
    std::vector<Rec> recs;
    std::multimap<Hash, size_t> live;
    std::map<uint64_t, std::vector<size_t>> immature;
    for (uint64_t h = 0; count && h <= tip_; h++) {
      WBlock b = chain.get_linked_block(h, tip_hash_);
      tip_hash_ = b.hash;
      if (h == checkpoint_height)
        checkpoint_hash_ = b.hash;
      if (h >= g_coinbase_maturity) {
        auto mature = immature.find(h - g_coinbase_maturity);
        if (mature != immature.end()) {
          if (!b.matured_slots.empty())
            for (size_t i = 0; i < mature->second.size(); ++i)
              recs[mature->second[i]].slot = b.matured_slots.at(i);
          immature.erase(mature);
        }
      }
      auto record_output = [&](const WOutput& o, bool coinbase) {
        Hash c{};
        if (specie_commit(o.amount, o.owner.data(), o.salt.data(), c.data()) != SPECIE_SIG_VALID)
          throw std::runtime_error("invalid coin opening during recovery scan");
        if (coinbase)
          immature[h].push_back(recs.size());
        live.emplace(c, recs.size());
        recs.push_back({o.owner, Out{o.amount, b.height, coinbase, false}, c, o.slot});
      };
      for (const auto& tx : b.txs) {
        for (const auto& in : tx.inputs) {
          const auto [first, end] = live.equal_range(in.commitment);
          auto used = first;
          if (in.slot)
            used = std::find_if(first, end, [&](const auto& entry) { return recs[entry.second].slot == in.slot; });
          if (used != end) {
            recs[used->second].out.spent = true;
            live.erase(used);
          }
          observe_leaf(in);
        }
        for (const auto& o : tx.outputs)
          record_output(o, tx.coinbase);
      }
      for (const auto& release : b.releases)
        record_output(release.output(), false);
    }
    for (const auto& r : recs)
      by_owner_[r.owner].push_back(r.out);

    std::set<Hash> mempool_spent;
    for (const auto& tx : recovery_mempool(chain)) {
      for (const auto& input : tx.inputs) {
        observe_leaf(input, true);
        mempool_spent.insert(input.commitment);
      }
    }
    for (const auto& r : recs)
      if (!r.out.spent && mempool_spent.count(r.commitment))
        pending_owners_.insert(r.owner);
  }

  std::set<uint32_t> recovery_leaves(const OwnerRoot& owner) const override {
    const auto it = recovery_leaves_.find(owner);
    return it == recovery_leaves_.end() ? std::set<uint32_t>{} : it->second;
  }

  uint64_t pending_leaf_floor(const OwnerRoot& owner, const std::vector<LeafRange>& ranges) const {
    const auto it = pending_leaves_.find(owner);
    return it == pending_leaves_.end() ? 0 : observed_leaf_floor_in(it->second, ranges);
  }

  std::vector<Out> received_by(const OwnerRoot& owner) const override {
    auto it = by_owner_.find(owner);
    return it == by_owner_.end() ? std::vector<Out>{} : it->second;
  }
  bool ever_signed(const OwnerRoot& owner) const override {
    return highest_leaf_.count(owner) || spent_without_leaf_.count(owner);
  }
  // The requested checkpoint on the same linked history as tip_hash(), if reached.
  const std::optional<Hash>& checkpoint_hash() const { return checkpoint_hash_; }
  const Hash& tip_hash() const { return tip_hash_; }
  uint64_t tip_height() const override { return tip_; }
  bool has_pending_spend(const OwnerRoot& owner) const override { return pending_owners_.count(owner) != 0; }
  bool spent_without_leaf_index(const OwnerRoot& owner) const override { return spent_without_leaf_.count(owner) != 0; }
  std::optional<uint64_t> highest_leaf_used(const OwnerRoot& owner) const override {
    auto it = highest_leaf_.find(owner);
    if (it == highest_leaf_.end())
      return std::nullopt;
    return it->second;
  }

private:
  void observe_leaf(const WInput& in, bool pending = false) {
    if (in.leaf_index && *in.leaf_index < LEAF_CAPACITY) {
      if (pending)
        pending_leaves_[in.owner].insert(*in.leaf_index);
      if (*in.leaf_index >= DISASTER_LEAF_BEGIN)
        recovery_leaves_[in.owner].insert(*in.leaf_index);
      auto& hi = highest_leaf_[in.owner];
      hi = std::max(hi, *in.leaf_index);
    } else {
      spent_without_leaf_.insert(in.owner);
    }
  }

  std::map<OwnerRoot, std::set<uint32_t>> recovery_leaves_;
  std::map<OwnerRoot, std::set<uint32_t>> pending_leaves_;
  std::map<OwnerRoot, std::vector<Out>> by_owner_;
  std::map<OwnerRoot, uint32_t> highest_leaf_;
  std::set<OwnerRoot> pending_owners_;
  std::set<OwnerRoot> spent_without_leaf_;
  uint64_t tip_ = 0;
  Hash tip_hash_{};
  std::optional<Hash> checkpoint_hash_;
};

}

#endif
