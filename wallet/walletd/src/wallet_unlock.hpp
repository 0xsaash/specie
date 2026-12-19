// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unlock a wallet from its derived seed under the selected device registration mode.
#ifndef SPECIE_WALLETD_WALLET_UNLOCK_HPP
#define SPECIE_WALLETD_WALLET_UNLOCK_HPP

#include "installation.hpp"
#include <string_view>

namespace specie::walletd {
struct WalletContext;
bool installation_refuses_unlock(std::string_view error);
bool unlock_seed_wallet(WalletContext& w, wallet::Bip39Seed& seed, std::string& err, DeviceRegistration mode);
}

#endif
