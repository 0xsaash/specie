// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#ifndef SPECIE_WALLETD_INSTALLATION_HPP
#define SPECIE_WALLETD_INSTALLATION_HPP

#include "specie/wallet/address.h"
#include "specie/wallet/key_manager.h"
#include <filesystem>
#include <functional>
#include <stdexcept>
#include <memory>
#include <set>
#include <string>

namespace specie::walletd {

class SigningLease;
struct WalletContext;
struct RetiredHandoff;
struct SigningIdentity {
  std::string id;
  bool primary = false;
  bool reclaiming = false;
  std::string range_owner;
  std::shared_ptr<SigningLease> lease;
  std::optional<wallet::OwnerRoot> recovery_destination{};
  std::filesystem::path recovery_head{};
  std::string handoff_predecessor{};
};

struct SigningLeaseLost : std::runtime_error {
  SigningLeaseLost() : std::runtime_error("SIGNING_LEASE_LOST: lock and reopen the wallet") {}
};

// A source can commit retirement only during the exclusive, account-checked callback.
class ExclusiveSource {
  const SigningIdentity& identity;
  uint32_t account;
  ExclusiveSource(const SigningIdentity& source, uint32_t selected) : identity(source), account(selected) {}
  friend void with_exclusive_source(const SigningIdentity&,
                                    uint32_t,
                                    const std::function<void(const ExclusiveSource&)>&);
  friend RetiredHandoff retire_handoff(WalletContext&,
                                       const wallet::Bip39Seed&,
                                       const std::string&,
                                       const std::string&,
                                       const std::string&);
  void retire(const std::filesystem::path& keys,
              const wallet::Bip39Seed& seed,
              wallet::Network network,
              const std::string& destination,
              const std::string& transfer_id) const;

public:
  ExclusiveSource(const ExclusiveSource&) = delete;
};
void with_exclusive_source(const SigningIdentity& identity,
                           uint32_t account,
                           const std::function<void(const ExclusiveSource&)>& inspect);
// Verify the pinned decision and its durability without opening a signing lease.
std::string retired_handoff_source(const std::filesystem::path& directory,
                                   const std::filesystem::path& keys,
                                   const wallet::Bip39Seed& seed,
                                   wallet::Network network,
                                   uint32_t account,
                                   const std::string& destination,
                                   const std::string& transfer_id);
std::filesystem::path installation_directory();

// Reserve the seed's network before creating or replacing signing state.
void reserve_wallet_network(const std::filesystem::path& directory,
                            const wallet::Bip39Seed& seed,
                            wallet::Network network,
                            const std::filesystem::path& existing_keys = {});

bool has_handoff_receiver_ticket(const std::filesystem::path& keys);

// Prepare a receiver without granting a signing lease. Retries return its original destination ID.
std::string prepare_wallet_handoff(const std::filesystem::path& directory,
                                   const std::filesystem::path& keys,
                                   const wallet::Bip39Seed& seed,
                                   wallet::Network network,
                                   bool fresh);

// All known accounts must be checked before pinning a seed-wide recovery destination.
std::set<uint32_t> recovery_probe_accounts(const std::filesystem::path& directory,
                                           const wallet::Bip39Seed& seed,
                                           uint32_t account);

// An authenticated, installation-wide recovery destination survives replacement of local wallet files.
void prepare_disaster_recovery(const std::filesystem::path& directory,
                               const std::filesystem::path& keys,
                               const wallet::Bip39Seed& seed,
                               wallet::Network network,
                               uint32_t account,
                               const wallet::OwnerRoot& destination,
                               bool fresh,
                               const std::set<uint32_t>& examined_accounts);
SigningIdentity open_disaster_recovery(const std::filesystem::path& directory,
                                       const std::filesystem::path& keys,
                                       const wallet::Bip39Seed& seed,
                                       wallet::Network network,
                                       uint32_t account);
bool has_recovery_ticket(const std::filesystem::path& keys);

enum class DeviceRegistration { Open, Reclaim, Receiver, Disaster };

// The local ticket travels with backups. Its placement and the primary device ID
// are verified against the installation record before a signer uses either.
SigningIdentity register_wallet_device(const std::filesystem::path& directory,
                                       const std::filesystem::path& keys,
                                       const wallet::Bip39Seed& seed,
                                       wallet::Network network,
                                       uint32_t account,
                                       DeviceRegistration mode = DeviceRegistration::Open);

// Commit this account to the seed inventory before exposing its configured signer.
void admit_signing_account(const SigningIdentity& identity);

// Publish the successor only after the recovery scan and its fences are durable.
void finish_wallet_reclaim(SigningIdentity& identity,
                           const std::filesystem::path& keys,
                           const wallet::Bip39Seed& seed,
                           wallet::Network network);
}
#endif
