// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet daemon chain scanning and durable leaf floors.
#ifndef SPECIE_WALLETD_WALLET_SCAN_HPP
#define SPECIE_WALLETD_WALLET_SCAN_HPP

#include "specie/wallet/recovery.h"
#include <chrono>

namespace specie::wallet {
class CoinTracker;
class ScanRecoveryView;
struct HighWater;
}

namespace specie::walletd {
struct WalletContext;

inline constexpr uint64_t SYNC_CHUNK_BLOCKS = 20000;
inline constexpr auto SYNC_WALL_BUDGET = std::chrono::seconds(20);
uint64_t sync_logged(WalletContext& w, std::chrono::milliseconds budget = SYNC_WALL_BUDGET);

bool collect_observed_leaves(const WalletContext& w,
                             const wallet::CoinTracker& tracker,
                             wallet::HighWater& next,
                             wallet::RecoveryLeafMap& observed);
void checkpoint_highwater(WalletContext& w, wallet::HighWater next);
void require_wallet_tip_floor(const WalletContext& w, uint64_t tip);

// Rebuild the unlocked wallet's chain view. A restore verifies and commits the recovery fence.
wallet::RecoveryResult scan_wallet(WalletContext& w, bool is_restore);
wallet::RecoveryResult apply_wallet_scan(WalletContext& w,
                                         bool is_restore,
                                         const wallet::ScanRecoveryView& view,
                                         wallet::RecoveryResult result);
std::string wallet_network_issue(const WalletContext& w);
int64_t current_tip(const WalletContext& w);

}

#endif
