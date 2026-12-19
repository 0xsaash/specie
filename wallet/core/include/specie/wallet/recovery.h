// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Seed-only recovery scan.
//
// Specie is transparent: every output's amount, owner and salt is public, so a seed plus a chain
// index recovers all funds without a separate backup. The scan walks both HD branches (0 receive,
// 1 internal/change) per account from index 0, resets the gap on any touched index (ever received
// or ever signed; a spent or pruned output still touches), and stops after gap_limit consecutive
// untouched addresses. Recovery returns every unspent output; coinbase value is reported as
// immature until it matures. It also computes a per-address leaf fence for safe signing after restore.
#ifndef SPECIE_WALLET_RECOVERY_H
#define SPECIE_WALLET_RECOVERY_H

#include <array>
#include <set>
#include "specie/wallet/recovery_leaves.h"
#include <cstdint>
#include <map>
#include <optional>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

#include "specie/wallet/owner.h"

namespace specie::wallet {

using Bip39Seed = std::array<uint8_t, 64>;

// Identifies one address (account, change, index); each address has its own leaf cursor.
struct FenceKey {
  uint32_t account = 0, change = 0, index = 0;
  bool operator<(const FenceKey& o) const {
    return std::tie(account, change, index) < std::tie(o.account, o.change, o.index);
  }
};

// Probe a minimum prefix on each branch even when an unused address precedes the destination.
inline constexpr uint32_t RECOVERY_DESTINATION_PROBE = 4;
struct RecoveryDestinationOwned : std::runtime_error {
  explicit RecoveryDestinationOwned(FenceKey path)
      : std::runtime_error("RECOVERY_DESTINATION_OWNED: the destination belongs to the recovered seed"), address(path) {
  }
  FenceKey address;
};

// An unspent coin found by recovery, with the HD path that owns it.
struct RecoveredCoin {
  uint32_t account = 0, change = 0, index = 0;
  OwnerRoot owner{};
  uint64_t amount = 0;
};

// Coins, balances, quarantine, leaf fences and unfenced addresses found by recovery.
struct RecoveryResult {
  std::map<FenceKey, OwnerRoot> touched_roots;
  std::vector<RecoveredCoin> spendable;
  uint64_t balance = 0;
  uint64_t immature = 0;
  // Coins whose key may already have signed; discovered normally but refused at signing.
  std::vector<RecoveredCoin> quarantined;
  std::map<std::pair<uint32_t, uint32_t>, uint32_t> highest_index;

  // Highest observed leaf + 1 per address; an absent entry means unknown, so refuse to sign.
  std::map<FenceKey, uint64_t> leaf_fence;
  std::map<FenceKey, RecoveryLeafSet> observed_recovery_leaves;

  // Non-empty means the restore cannot be fenced: do not adopt or sign, or leaves may be reused.
  std::vector<FenceKey> unfenced_spent;
};

// Read-only view of the transparent chain that recovery scans.
struct RecoveryChainView {
  struct Out {
    uint64_t amount = 0;
    uint64_t height = 0;
    bool coinbase = false;
    bool spent = false;
  };
  virtual ~RecoveryChainView() = default;
  virtual std::vector<Out> received_by(const OwnerRoot& owner) const = 0;
  virtual bool ever_signed(const OwnerRoot& owner) const = 0;
  virtual uint64_t tip_height() const = 0;

  // True if a coin at owner is still unspent on-chain but has a visible pending or recent spend.
  virtual bool has_pending_spend(const OwnerRoot& owner) const {
    (void)owner;
    return false;
  }

  // Highest leaf seen spending from owner; nullopt means unknown, never none used.
  virtual std::optional<uint64_t> highest_leaf_used(const OwnerRoot& owner) const {
    (void)owner;
    return std::nullopt;
  }

  // Report only the observed recovery indices for this owner. Empty is never proof of first use.
  virtual std::set<uint32_t> recovery_leaves(const OwnerRoot&) const { return {}; }

  // True if owner has a confirmed or pending spend but at least one spend carried no leaf index.
  virtual bool spent_without_leaf_index(const OwnerRoot& owner) const {
    (void)owner;
    return false;
  }
};

// Recovers funds from a seed over the given accounts, with gap scanning and leaf fences.
RecoveryResult recover(const Bip39Seed& seed,
                       const std::vector<uint32_t>& accounts,
                       const RecoveryChainView& chain,
                       uint32_t coinbase_maturity = 128,
                       int gap_limit = 1,
                       const OwnerRoot* excluded_destination = nullptr);

// Test hook: true if the owner-derivation cache holds the raw seed; must be false.
bool owner_cache_retains_seed(const Bip39Seed& seed);

}

#endif
