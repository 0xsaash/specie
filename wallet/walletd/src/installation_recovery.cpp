// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "installation_storage.hpp"
#include "specie/wallet/atomic_file.h"
#include <algorithm>

namespace specie::walletd {
using namespace installation;
namespace {
SigningAccount recovery_account(uint32_t account, const std::array<uint8_t, 32>& location) {
  SigningAccount scope{account, {}};
  std::copy_n(location.begin(), scope.second.size(), scope.second.begin());
  return scope;
}

Bytes recovery_ticket_bytes(Network net, const std::array<uint8_t, 32>& location, const SigningAccount& scope) {
  Bytes payload{static_cast<uint8_t>(net), recovery_ticket};
  payload.insert(payload.end(), location.begin(), location.end());
  // Bind the ticket to the account too, including when a caller changes --account on an existing directory.
  Bytes identity(location.begin(), location.end());
  for (unsigned shift = 0; shift < 32; shift += 8)
    identity.push_back(uint8_t(scope.first >> shift));
  const auto id = sha256(identity);
  payload.insert(payload.end(), id.begin(), id.begin() + id_size);
  return payload;
}

OwnerRoot destination_of(const InstallationRecord& record) {
  if (record.data[1] != RecoveryOnly)
    throw std::runtime_error("RECOVERY_INSTALLATION_REQUIRED: this installation is not in disaster recovery");
  OwnerRoot destination{};
  std::copy_n(record.data.begin() + identity_header, destination.size(), destination.begin());
  if (!canonical_word(destination))
    throw std::runtime_error("invalid disaster recovery destination in installation record");
  return destination;
}
}

void prepare_disaster_recovery(const fs::path& directory,
                               const fs::path& keys,
                               const Bip39Seed& seed,
                               Network network,
                               uint32_t account,
                               const OwnerRoot& destination,
                               bool fresh) {
  if (!canonical_word(destination))
    throw std::invalid_argument("invalid recovery destination");
  DirectoryLock lock(directory);
  require_separate_installation(directory, keys);
  const auto seed_for = installation_seed(seed);
  const auto ticket = read_ticket(keys, seed_for, network);
  if (ticket && (*ticket)[1] != recovery_ticket)
    throw std::runtime_error("RECOVERY_INSTALLATION_IN_USE: this wallet already has a device identity");
  auto record = network_record(directory, network, seed_for, fresh && !ticket);
  const auto here = placement(keys.parent_path(), record.data);
  const auto scope = recovery_account(account, here);
  const auto expected = recovery_ticket_bytes(network, here, scope);
  if (ticket && *ticket != expected)
    throw std::runtime_error("RECOVERY_INSTALLATION_MISMATCH: the ticket belongs to another wallet or account");
  if (record.data[1] == Unclaimed && fresh && !ticket) {
    record.data[1] = RecoveryOnly;
    record.data.insert(record.data.end(), destination.begin(), destination.end());
  }
  if (destination_of(record) != destination)
    throw std::runtime_error("RECOVERY_DESTINATION_MISMATCH: this seed already has a fixed recovery destination");
  if (!record.accounts.contains(scope)) {
    if (!fresh || ticket || std::any_of(record.accounts.begin(), record.accounts.end(), [&](const auto& entry) {
          return entry.first == account || entry.second == scope.second;
        }))
      throw std::runtime_error("RECOVERY_INSTALLATION_MISMATCH: prepare a separate wallet directory for each account");
    record.accounts.insert(scope);
    record.save(seed_for);
  } else {
    // A previous attempt may have returned after rename but before the directory sync.
    sync_directory(directory.string());
  }
  if (!ticket)
    write_record(keys / "device.ticket", ticket_magic, expected, seed_for);
  else
    sync_directory(keys.string());
}

SigningIdentity open_disaster_recovery(const fs::path& directory,
                                       const fs::path& keys,
                                       const Bip39Seed& seed,
                                       Network network,
                                       uint32_t account) {
  DirectoryLock lock(directory);
  require_separate_installation(directory, keys);
  const auto seed_for = installation_seed(seed);
  const auto record = network_record(directory, network, seed_for, false);
  const auto destination = destination_of(record);
  const auto here = placement(keys.parent_path(), record.data);
  const auto scope = recovery_account(account, here);
  const auto expected = recovery_ticket_bytes(network, here, scope);
  if (!record.accounts.contains(scope) || read_ticket(keys, seed_for, network) != expected)
    throw std::runtime_error("RECOVERY_INSTALLATION_MISMATCH: this recovery wallet or account has no matching ticket");
  sync_directory(directory.string());
  sync_directory(keys.string());
  return {hex_id(expected.data() + expected.size() - id_size, id_size),
          false,
          false,
          {},
          std::make_shared<SigningLease>(record.path, false),
          destination};
}
}
