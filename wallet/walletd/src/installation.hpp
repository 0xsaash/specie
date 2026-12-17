// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#ifndef SPECIE_WALLETD_INSTALLATION_HPP
#define SPECIE_WALLETD_INSTALLATION_HPP

#include "specie/wallet/address.h"
#include "specie/wallet/key_manager.h"
#include <filesystem>
#include <string>

namespace specie::walletd {

struct SigningIdentity {
  std::string id;
  bool primary = false;
};

std::filesystem::path installation_directory();

// Reserve the seed's network before creating or replacing signing state.
void reserve_wallet_network(const std::filesystem::path& directory,
                            const wallet::Bip39Seed& seed,
                            wallet::Network network,
                            const std::filesystem::path& existing_keys = {});

// The local ticket travels with backups. Its placement and the primary device ID
// are verified against the installation record before a signer uses either.
SigningIdentity register_wallet_device(const std::filesystem::path& directory,
                                       const std::filesystem::path& keys,
                                       const wallet::Bip39Seed& seed,
                                       wallet::Network network);
}
#endif
