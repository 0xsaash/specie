// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Coin availability for wallet balances, input selection, and expiry release.
#ifndef SPECIE_WALLETD_WALLET_COINS_HPP
#define SPECIE_WALLETD_WALLET_COINS_HPP

#include "specie/wallet/binding.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/tx.h"

#include <cstddef>
#include <cstdint>
#include <vector>

namespace specie::wallet {
class KeyManager;
}

namespace specie::walletd {
struct WalletContext;

extern const char* const RECOVERY_WARNING;

bool coin_pre_recovery(const WalletContext& w, uint64_t coin_height);
int64_t settle_blocks_left(const WalletContext& w, uint64_t tip);
bool coin_warns_withheld(const WalletContext& w, const wallet::Coin& c);
bool spends_withheld_risk(const WalletContext& w, const wallet::Tx& tx);
bool coin_bound_in_replay(const WalletContext& w, const wallet::Hash& commitment);
bool coin_vault_cleared(const WalletContext& w, const wallet::Coin& c);
bool coin_quarantined(const WalletContext& w, const wallet::Coin& c, uint64_t tip);
bool coin_unlocking(const wallet::Coin& c, uint64_t tip);
// True if the send path will not select the coin because it is pending, frozen or bound.
bool coin_committed(const WalletContext& w, const wallet::Coin& c);
const char* listcoins_status(const wallet::Coin& c, uint64_t tip, bool maturing, bool settling, bool committed = false);

struct SpendableSplit {
  uint64_t spendable = 0;
  uint64_t settling = 0;
};
SpendableSplit split_spendable(const WalletContext& w, const std::vector<wallet::Coin>& spendable, uint64_t tip);

std::set<wallet::Hash> conflicted_owner_coins(const std::vector<wallet::Coin>& coins,
                                              const wallet::KeyManager& km,
                                              const std::set<std::pair<uint32_t, uint32_t>>& owners);
std::vector<wallet::Hash> reconcile_conflicted_coins(WalletContext& w);

std::vector<wallet::Coin> exclude_pending(std::vector<wallet::Coin> coins, const WalletContext& w);
std::vector<wallet::Coin> unattended_pool(const WalletContext& w, uint64_t tip);

inline constexpr uint64_t EXPIRY_RELEASE_MARGIN_BLOCKS = wallet::RECOVERY_SETTLE_BLOCKS;
inline uint64_t settled_expiry_height(uint64_t synced_tip) {
  return synced_tip > EXPIRY_RELEASE_MARGIN_BLOCKS ? synced_tip - EXPIRY_RELEASE_MARGIN_BLOCKS : 0;
}
inline bool binding_expired(const wallet::ReplayBlob& rb, uint64_t synced_tip) {
  return rb.expiry_height != 0 && rb.expiry_height <= settled_expiry_height(synced_tip);
}
// Releases frozen inputs whose bindings have all expired and are unspent; returns the count.
size_t release_expired_freezes(WalletContext& w, uint64_t tip);
}

#endif
