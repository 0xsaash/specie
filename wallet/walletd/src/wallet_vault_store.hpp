// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Writer snapshots and configured backup location.
#ifndef SPECIE_WALLETD_WALLET_VAULT_STORE_HPP
#define SPECIE_WALLETD_WALLET_VAULT_STORE_HPP

#include "specie/wallet/vault.h"
#include <filesystem>
#include <optional>

namespace specie::walletd {
struct WalletContext;

std::vector<uint8_t> seal_writer_snapshot(WalletContext& w, wallet::VaultContent& content);
void select_vault_directory(WalletContext& w, const std::string& dir);
std::filesystem::path writer_replica(const WalletContext& w, const std::filesystem::path& directory);
std::filesystem::path writer_replica_for(const WalletContext& w,
                                         const std::filesystem::path& directory,
                                         const std::string& writer_id);
std::optional<wallet::VaultContent> read_own_vault(const WalletContext& w, const std::filesystem::path& own);
void load_own_vault(WalletContext& w, const wallet::VaultContent& own);
void save_range_assignment(WalletContext& w, bool checkpoint);

}

#endif
