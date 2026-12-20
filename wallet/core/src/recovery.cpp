// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Seed-only wallet recovery scan.
// Walks each (account, change) branch of the HD address space, deriving every address from the seed
// and probing a chain view for coins received, spends and highest used one-time-key leaf. The scan
// stops after gap_limit consecutive untouched indexes, and reports spendable and immature balance,
// per-address leaf fences, spent-without-leaf-index addresses and quarantined coins.
// Derived owners are memoized per process, keyed by a SHA-256 digest of the seed.
#include "specie/wallet/recovery.h"
#include "specie/wallet/xmss_tree.h"

#include <array>
#include <cstring>
#include <stdexcept>

#include <map>
#include <mutex>
#include <tuple>
#include "specie/wallet/abi.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/sha256.h"

namespace specie::wallet {

namespace {
using SeedDigest = std::array<uint8_t, 32>;
struct OwnerKey {
  SeedDigest seed_digest;
  uint32_t account, change, index;
  bool operator<(const OwnerKey& o) const {
    return std::tie(seed_digest, account, change, index) < std::tie(o.seed_digest, o.account, o.change, o.index);
  }
};
// The cache lives for the whole process, so it is keyed by a one-way digest of the seed,
// never the seed itself, which would leave a copy of the master seed alive after wallet lock.
std::map<OwnerKey, OwnerRoot>& owner_cache() {
  static std::map<OwnerKey, OwnerRoot> c;
  return c;
}
std::mutex& owner_cache_mu() {
  static std::mutex m;
  return m;
}
}

static OwnerRoot derive_owner_uncached(const Bip39Seed& seed, uint32_t account, uint32_t change, uint32_t index);

static OwnerRoot derive_owner(const Bip39Seed& seed, uint32_t account, uint32_t change, uint32_t index) {
  const OwnerKey k{sha256(seed.data(), seed.size()), account, change, index};
  {
    std::lock_guard<std::mutex> lk(owner_cache_mu());
    auto& cache = owner_cache();
    auto it = cache.find(k);
    if (it != cache.end())
      return it->second;
  }
  const OwnerRoot o = derive_owner_uncached(seed, account, change, index);
  {
    std::lock_guard<std::mutex> lk(owner_cache_mu());
    owner_cache().emplace(k, o);
  }
  return o;
}

bool owner_cache_retains_seed(const Bip39Seed& seed) {
  std::lock_guard<std::mutex> lk(owner_cache_mu());
  const auto& cache = owner_cache();
  for (const auto& [k, v] : cache) {
    (void)v;
    const auto* p = reinterpret_cast<const uint8_t*>(&k);
    for (size_t off = 0; off + seed.size() <= sizeof(OwnerKey); ++off)
      if (std::memcmp(p + off, seed.data(), seed.size()) == 0)
        return true;
  }
  return false;
}

static OwnerRoot derive_owner_uncached(const Bip39Seed& seed, uint32_t account, uint32_t change, uint32_t index) {
  std::array<uint8_t, 48> s{};
  ScopeWipe _s(s);
  if (specie_derive_seed(seed.data(), account, change, index, s.data()) != SPECIE_SIG_VALID)
    throw std::runtime_error("recover: derive_seed failed");
  return XmssTree::owner_root_for_seed(s);
}

// Scans the chain view for coins owned by seed-derived addresses and returns balance and fences.
RecoveryResult recover(const Bip39Seed& seed,
                       const std::vector<uint32_t>& accounts,
                       const RecoveryChainView& chain,
                       uint32_t coinbase_maturity,
                       int gap_limit,
                       const OwnerRoot* excluded_destination) {
  RecoveryResult r;
  const uint64_t tip = chain.tip_height();

  for (uint32_t account : accounts) {
    for (uint32_t change = 0; change <= 1; change++) {
      int gap = 0;
      for (uint32_t index = 0; gap < gap_limit || (excluded_destination && index < RECOVERY_DESTINATION_PROBE);
           index++) {
        OwnerRoot owner = derive_owner(seed, account, change, index);
        if (excluded_destination && owner == *excluded_destination)
          throw RecoveryDestinationOwned({account, change, index});
        auto outs = chain.received_by(owner);
        bool touched = !outs.empty() || chain.ever_signed(owner);
        if (const auto hi = chain.highest_leaf_used(owner)) {
          auto& f = r.leaf_fence[{account, change, index}];
          // Saturate: wrapping UINT64_MAX + 1 to 0 would drop the anti-rollback leaf floor,
          // so a hostile node height can only tighten the fence.
          const uint64_t fence = (*hi == UINT64_MAX) ? UINT64_MAX : *hi + 1;
          if (fence > f)
            f = fence;
        }
        if (!touched) {
          gap++;
          continue;
        }

        gap = 0;
        r.touched_roots.emplace(FenceKey{account, change, index}, owner);
        auto key = std::make_pair(account, change);
        auto it = r.highest_index.find(key);
        if (it == r.highest_index.end() || index > it->second)
          r.highest_index[key] = index;

        for (const auto leaf : chain.recovery_leaves(owner)) {
          if (leaf < DISASTER_LEAF_BEGIN || leaf >= LEAF_CAPACITY)
            throw std::runtime_error("invalid disaster-recovery leaf from recovery scan");
          r.observed_recovery_leaves[{account, change, index}].set(leaf - DISASTER_LEAF_BEGIN);
        }

        if (chain.spent_without_leaf_index(owner))
          r.unfenced_spent.push_back({account, change, index});

        const bool pending = chain.has_pending_spend(owner);
        for (const auto& o : outs) {
          if (o.spent)
            continue;
          bool mature = !o.coinbase || (tip >= o.height && tip - o.height >= coinbase_maturity);
          if (!mature) {
            r.immature += o.amount;
            continue;
          }
          r.spendable.push_back(RecoveredCoin{account, change, index, owner, o.amount});
          r.balance += o.amount;
          if (pending)
            r.quarantined.push_back(RecoveredCoin{account, change, index, owner, o.amount});
        }
      }
    }
  }
  return r;
}

}
