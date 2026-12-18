// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#ifndef SPECIE_WALLETD_INSTALLATION_HPP
#define SPECIE_WALLETD_INSTALLATION_HPP

#include "specie/wallet/address.h"
#include "specie/wallet/key_manager.h"
#include <filesystem>
#include <memory>
#include <string>

namespace specie::walletd {

class SigningLease;
struct SigningIdentity {
  std::string id;
  bool primary = false;
  bool reclaiming = false;
  std::string range_owner;
  std::shared_ptr<SigningLease> lease;
};

std::filesystem::path installation_directory();

// Reserve the seed's network before creating or replacing signing state.
void reserve_wallet_network(const std::filesystem::path& directory,
                            const wallet::Bip39Seed& seed,
                            wallet::Network network,
                            const std::filesystem::path& existing_keys = {});

enum class DeviceRegistration { Open, Enrol, Reclaim };

// The local ticket travels with backups. Its placement and the primary device ID
// are verified against the installation record before a signer uses either.
SigningIdentity register_wallet_device(const std::filesystem::path& directory,
                                       const std::filesystem::path& keys,
                                       const wallet::Bip39Seed& seed,
                                       wallet::Network network,
                                       DeviceRegistration mode = DeviceRegistration::Open);

// Publish the successor only after the recovery scan and its fences are durable.
void finish_wallet_reclaim(SigningIdentity& identity,
                           const std::filesystem::path& keys,
                           const wallet::Bip39Seed& seed,
                           wallet::Network network);
}
#endif
