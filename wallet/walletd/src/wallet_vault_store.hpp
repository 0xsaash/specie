// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Writer snapshots and configured backup location.
#ifndef SPECIE_WALLETD_WALLET_VAULT_STORE_HPP
#define SPECIE_WALLETD_WALLET_VAULT_STORE_HPP

#include "specie/wallet/vault.h"
#include <filesystem>

namespace specie::walletd {
struct WalletContext;

std::vector<uint8_t> seal_writer_snapshot(WalletContext& w, wallet::VaultContent& content);
void select_vault_directory(WalletContext& w, const std::string& dir);
struct VaultReplicas {
  std::vector<wallet::VaultContent> contents;
  bool own = false;
};
std::filesystem::path writer_replica(const WalletContext& w, const std::filesystem::path& directory);
VaultReplicas read_replicas(const WalletContext& w, const std::filesystem::path& own);
void load_replica_set(WalletContext& w, const VaultReplicas& replicas);
bool has_enrolment_vault(const std::filesystem::path& path, const wallet::Seed& key, wallet::VaultScope scope);

}

#endif
