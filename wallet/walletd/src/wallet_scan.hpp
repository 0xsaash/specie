// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet daemon chain scanning and durable leaf floors.
#ifndef SPECIE_WALLETD_WALLET_SCAN_HPP
#define SPECIE_WALLETD_WALLET_SCAN_HPP

#include "specie/wallet/recovery.h"

namespace specie::wallet {
class CoinTracker;
struct HighWater;
}

namespace specie::walletd {
struct WalletContext;

bool raise_observed_floors(const WalletContext& w, const wallet::CoinTracker& tracker, wallet::HighWater& next);
void checkpoint_highwater(WalletContext& w, wallet::HighWater next);

// Rebuild the unlocked wallet's chain view. A restore verifies and commits the recovery fence.
wallet::RecoveryResult scan_wallet(WalletContext& w, bool is_restore);
}

#endif
