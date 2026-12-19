// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "installation_storage.hpp"
#include "handoff_request.hpp"
#include "installation_record.hpp"
#include "specie/wallet/specie_wallet.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/wallet_mac.h"

#include <algorithm>
#include <cerrno>
#include <exception>
#include <fcntl.h>
#include <sodium.h>
#include <string_view>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

namespace specie::walletd::installation {
std::string hex_id(const uint8_t* bytes, size_t size) {
  std::string hex(size * 2 + 1, '\0');
  sodium_bin2hex(hex.data(), hex.size(), bytes, size);
  hex.pop_back();
  return hex;
}

std::optional<Bytes> read_record(const fs::path& file, std::string_view magic, size_t size, const SeedFor& seed_for) {
  const auto type = fs::symlink_status(file).type();
  if (type == fs::file_type::not_found)
    return std::nullopt;
  if (type != fs::file_type::regular)
    throw std::runtime_error("wallet identity record is not a regular file: " + file.string());
  Bytes bytes;
  const auto status = read_file_status(file.string(), bytes);
  if (status != ReadStatus::Ok || !wallet_mac_verify_strip(bytes, seed_for) || bytes.size() != magic.size() + size ||
      !std::equal(magic.begin(), magic.end(), bytes.begin()))
    throw std::runtime_error("unreadable or unauthenticated wallet identity record: " + file.string());
  return Bytes(bytes.begin() + magic.size(), bytes.end());
}

void write_record(const fs::path& file, std::string_view magic, const Bytes& payload, const SeedFor& seed_for) {
  Bytes record(magic.begin(), magic.end());
  record.insert(record.end(), payload.begin(), payload.end());
  wallet_mac_append(record, seed_for);
  atomic_write(file.string(), record);
}

// The index and both MACs use account zero. Changing the active wallet account
// cannot create a new network reservation for the same master seed.
SeedFor installation_seed(const Bip39Seed& seed) {
  return [&seed](const Path& p) {
    Seed out{};
    if (specie_derive_seed(seed.data(), 0, p.change, p.index, out.data()) != 1)
      throw std::runtime_error("cannot derive wallet installation key");
    return out;
  };
}

fs::path installation_record_path(const fs::path& dir, const SeedFor& seed_for) {
  Bytes index{'S', 'P', 'C', 'I', 'N', 'D', 'X', '1'};
  wallet_mac_append(index, seed_for);
  return dir / hex_id(index.data() + 8, WALLET_MAC_LEN);
}

InstallationRecord network_record(const fs::path& dir,
                                  Network net,
                                  const SeedFor& seed_for,
                                  bool create,
                                  std::string_view missing) {
  auto record = read_installation_record(installation_record_path(dir, seed_for), seed_for);
  constexpr size_t header = 2 + 2 * id_size;
  auto& data = record.data;
  if (record.authenticated.empty()) {
    if (!create)
      throw std::runtime_error(std::string(missing));
    sync_directory(dir.parent_path().string());
    data.resize(header);
    data.front() = static_cast<uint8_t>(net);
    randombytes_buf(data.data() + 2, id_size);
    record.save(seed_for);
  }
  if (data.size() < header || data.size() > header + 255)
    throw std::runtime_error("malformed wallet installation identity");
  if (data.front() != static_cast<uint8_t>(net))
    throw std::runtime_error("SEED_NETWORK_MISMATCH: this installation already uses this seed on another network");
  const auto state = data[1];
  if (state > ActivatedRecovery ||
      ((state == InstallingRecovery || state == ActivatedRecovery) &&
       (data.size() != header + placement_size + retirement_tail + OwnerRoot{}.size() || !record.known_history ||
        record.accounts.size() != 1)) ||
      (state == RecoveryOnly &&
       (data.size() != header + OwnerRoot{}.size() || !record.known_history || record.accounts.empty())) ||
      ((state == Installing || state == Activated) && (data.size() != header + placement_size + retirement_tail ||
                                                       !record.known_history || record.accounts.size() != 1)) ||
      (state == Retired && data.size() != header + retirement_tail) ||
      (state == AwaitingHandoff && data.size() != header + placement_size) ||
      (state == Reclaimed && data.size() == header) || (state < Reclaimed && data.size() != header))
    throw std::runtime_error("malformed wallet installation identity");
  // These states have never issued a signing lease.
  if (state == Unclaimed || state == AwaitingHandoff) {
    if (!record.accounts.empty())
      throw std::runtime_error("unexpected signing accounts in an inactive installation");
    record.known_history = true;
  }
  return record;
}

std::array<uint8_t, 32> placement(const fs::path& directory, const Bytes& network) {
  const auto path = fs::canonical(directory);
  struct stat st{};
  if (stat(path.c_str(), &st) != 0)
    throw std::runtime_error("cannot identify wallet data directory");
  const auto location = path.string() + '\0' + std::to_string(st.st_dev) + '/' + std::to_string(st.st_ino);
  Bytes bytes(network.begin() + 2, network.begin() + 2 + id_size);
  bytes.insert(bytes.end(), location.begin(), location.end());
  return sha256(bytes);
}

std::optional<Bytes> read_ticket(const fs::path& keys, const SeedFor& seed_for, Network network) {
  auto ticket = read_record(keys / "device.ticket", ticket_magic, ticket_size, seed_for);
  if (ticket && ticket->front() != static_cast<uint8_t>(network))
    throw std::runtime_error("SEED_NETWORK_MISMATCH: this wallet directory was registered on another network");
  if (ticket && (*ticket)[1] > recovery_ticket)
    throw std::runtime_error("malformed wallet device ticket");
  return ticket;
}
InstallationRecord active_network_record(const fs::path& directory,
                                         Network network,
                                         const SeedFor& seed_for,
                                         const std::optional<Bytes>& ticket) {
  const bool receiver = ticket && (*ticket)[1] == receiver_ticket;
  if (ticket && (*ticket)[1] == recovery_ticket)
    throw std::runtime_error("RECOVERY_ONLY: this ticket opens only a disaster recovery wallet");
  if (receiver) {
    // A portable ticket cannot create an installation identity on a different host.
    if (fs::symlink_status(installation_record_path(directory, seed_for)).type() == fs::file_type::not_found)
      throw std::runtime_error("HANDOFF_AWAITING_ACTIVATION: this destination has no signing authority");
  }
  auto record = network_record(directory, network, seed_for, !receiver);
  if (record.data[1] == RecoveryOnly)
    throw std::runtime_error("RECOVERY_ONLY: ordinary signing is disabled for this seed on this installation");
  if (record.data[1] == Retired)
    throw std::runtime_error("HANDOFF_SOURCE_RETIRED: the source has permanently transferred signing authority");
  if (record.data[1] == AwaitingHandoff || record.data[1] == Installing || record.data[1] == InstallingRecovery ||
      (receiver && record.data[1] != Activated && record.data[1] != ActivatedRecovery) ||
      (!receiver && (record.data[1] == Activated || record.data[1] == ActivatedRecovery)))
    throw std::runtime_error("HANDOFF_AWAITING_ACTIVATION: this destination has no signing authority");
  return record;
}
void require_separate_installation(const fs::path& directory, const fs::path& keys) {
  const auto relative = fs::canonical(directory).lexically_relative(fs::canonical(keys.parent_path()));
  if (!relative.empty() && *relative.begin() != "..")
    throw std::runtime_error("wallet installation directory must be outside the wallet data directory");
}
}
