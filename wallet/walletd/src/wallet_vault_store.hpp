// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Writer snapshots and configured backup location.
#ifndef SPECIE_WALLETD_WALLET_VAULT_STORE_HPP
#define SPECIE_WALLETD_WALLET_VAULT_STORE_HPP

#include "specie/wallet/vault.h"

namespace specie::walletd {
struct WalletContext;

std::vector<uint8_t> seal_writer_snapshot(WalletContext& w, wallet::VaultContent& content);
void select_vault_directory(WalletContext& w, const std::string& dir);
}

#endif
