// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#pragma once
#include "installation_lock.hpp"
#include <string_view>

namespace specie::walletd::installation {
using namespace specie::wallet;
using Bytes = std::vector<uint8_t>;
using SeedFor = std::function<Seed(const Path&)>;
constexpr std::string_view ticket_magic = "SPCDEVC1";
constexpr size_t id_size = 16;
constexpr size_t placement_size = 32;
constexpr size_t ticket_size = 2 + placement_size + id_size;
constexpr uint8_t receiver_ticket = 2;
constexpr uint8_t recovery_ticket = 3;
enum Bootstrap : uint8_t {
  Unclaimed,
  Assigned,
  Closed,
  Reclaimed,
  AwaitingHandoff,
  Retired,
  Installing,
  Activated,
  RecoveryOnly,
  InstallingRecovery,
  ActivatedRecovery
};
constexpr size_t identity_header = 2 + 2 * id_size;
constexpr size_t retirement_tail = 32 + 64;

fs::path existing_recovery_head(const fs::path& directory, const std::string& id);
fs::path recovery_head_path(const fs::path& directory, const std::string& id);
void initialize_recovery_head(const fs::path& directory,
                              const std::string& id,
                              const Bip39Seed& seed,
                              uint32_t account,
                              const OwnerRoot& destination);
void identify_recovery_source(InstallationRecord& record,
                              const fs::path& keys,
                              const SeedFor& seed_for,
                              Network network,
                              uint32_t account);
std::string hex_id(const uint8_t* bytes, size_t size);
SeedFor installation_seed(const Bip39Seed& seed);
fs::path installation_record_path(const fs::path& dir, const SeedFor& seed_for);
InstallationRecord network_record(
    const fs::path& dir,
    Network net,
    const SeedFor& seed_for,
    bool create = true,
    std::string_view missing = "HANDOFF_DESTINATION_MISMATCH: the receiving installation has no matching record");
std::array<uint8_t, 32> placement(const fs::path& directory, const Bytes& network);
std::optional<Bytes> read_ticket(const fs::path& keys, const SeedFor& seed_for, Network network);
void write_record(const fs::path& file, std::string_view magic, const Bytes& payload, const SeedFor& seed_for);
InstallationRecord active_network_record(const fs::path& directory,
                                         Network network,
                                         const SeedFor& seed_for,
                                         const std::optional<Bytes>& ticket);
void require_separate_installation(const fs::path& directory, const fs::path& keys);
}
