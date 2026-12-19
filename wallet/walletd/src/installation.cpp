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

namespace specie::walletd {
using namespace specie::wallet;
using namespace installation;

namespace {
std::string primary_at(const InstallationRecord& record,
                       const fs::path& keys,
                       Network net,
                       const SeedFor& seed_for,
                       uint32_t account) {
  const auto ticket = read_ticket(keys, seed_for, net);
  const auto here = placement(keys.parent_path(), record.data);
  const auto primary = record.data.begin() + 2 + id_size;
  if (!ticket || !std::equal(here.begin(), here.end(), ticket->begin() + 2) ||
      !std::equal(primary, primary + id_size, ticket->end() - id_size) || !record.known_history ||
      record.accounts.size() != 1 || record.accounts.begin()->first != account ||
      !std::equal(primary, primary + id_size, record.accounts.begin()->second.begin()))
    throw std::runtime_error(
        "HANDOFF_SOURCE_REQUIRED: the original installation, placement and signing account are required");
  return hex_id(&*primary, id_size);
}
void check_selection(const std::string& destination, const std::string& id) {
  if (!valid_destination_id(destination) || id.size() != 64 ||
      id.find_first_not_of("0123456789abcdef") != std::string::npos)
    throw std::runtime_error("HANDOFF_STAGE_MISMATCH: invalid receiver or transfer ID");
}
}

void ExclusiveSource::retire(const fs::path& keys,
                             const Bip39Seed& seed,
                             Network network,
                             const std::string& destination,
                             const std::string& transfer_id) const {
  check_selection(destination, transfer_id);
  const auto seed_for = installation_seed(seed);
  auto record = network_record(identity.lease->directory, network, seed_for, false);
  if (record.data[1] == RecoveryOnly)
    identify_recovery_source(record, keys, seed_for, network, account);
  if ((record.data[1] != Assigned && record.data[1] != Reclaimed && record.data[1] != Activated &&
       record.data[1] != RecoveryOnly && record.data[1] != ActivatedRecovery) ||
      primary_at(record, keys, network, seed_for, account) != identity.id || destination == identity.id)
    throw std::runtime_error("HANDOFF_SOURCE_REQUIRED: expected the current primary");
  record.data.resize(identity_header);
  record.data[1] = Retired;
  record.data.insert(record.data.end(), destination.begin(), destination.end());
  record.data.insert(record.data.end(), transfer_id.begin(), transfer_id.end());
  record.save(seed_for);
}

std::string retired_handoff_source(const fs::path& directory,
                                   const fs::path& keys,
                                   const Bip39Seed& seed,
                                   Network network,
                                   uint32_t account,
                                   const std::string& destination,
                                   const std::string& transfer_id) {
  check_selection(destination, transfer_id);
  DirectoryLock control(directory);
  const auto seed_for = installation_seed(seed);
  const auto record = network_record(directory, network, seed_for, false);
  const auto selection = destination + transfer_id;
  if (record.data[1] != Retired ||
      !std::equal(selection.begin(), selection.end(), record.data.begin() + identity_header))
    throw std::runtime_error("HANDOFF_RETIREMENT_MISMATCH: no retirement for this receiver and transfer");
  const auto source = primary_at(record, keys, network, seed_for, account);
  // A prior save may have failed after rename and before the parent directory sync.
  sync_directory(directory.string());
  return source;
}

// This tag only denies replacement. The authenticated record and placement are
// required when preparing the receiver or changing signing authority.
static bool has_ticket_tag(const fs::path& keys, uint8_t tag) {
  if (keys.empty())
    return false;
  Bytes bytes;
  return read_file_status((keys / "device.ticket").string(), bytes) == ReadStatus::Ok &&
         bytes.size() >= ticket_magic.size() + 2 &&
         std::equal(ticket_magic.begin(), ticket_magic.end(), bytes.begin()) && bytes[ticket_magic.size() + 1] == tag;
}
bool has_handoff_receiver_ticket(const fs::path& keys) {
  return has_ticket_tag(keys, receiver_ticket);
}
bool has_recovery_ticket(const fs::path& keys) {
  return has_ticket_tag(keys, recovery_ticket);
}

std::string prepare_wallet_handoff(const fs::path& directory,
                                   const fs::path& keys,
                                   const Bip39Seed& seed,
                                   Network network,
                                   bool fresh) {
  DirectoryLock lock(directory);
  require_separate_installation(directory, keys);
  const auto seed_for = installation_seed(seed);
  const auto ticket = read_ticket(keys, seed_for, network);
  if (ticket && (*ticket)[1] != receiver_ticket)
    throw std::runtime_error("HANDOFF_DESTINATION_IN_USE: this wallet already has a device identity");
  auto record = network_record(directory, network, seed_for, fresh && !ticket);
  constexpr size_t id_offset = 2 + id_size;
  constexpr size_t location_offset = id_offset + id_size;
  const auto here = placement(keys.parent_path(), record.data);
  if (record.data[1] == Unclaimed && fresh && !ticket) {
    record.data[1] = AwaitingHandoff;
    randombytes_buf(record.data.data() + id_offset, id_size);
    record.data.insert(record.data.end(), here.begin(), here.end());
    // Refuse all signer registration for this seed before publishing the portable ticket.
    record.save(seed_for);
  }
  if (record.data[1] != AwaitingHandoff)
    throw std::runtime_error("HANDOFF_DESTINATION_IN_USE: this installation already knows a signer for the seed");
  if (!std::equal(here.begin(), here.end(), record.data.begin() + location_offset))
    throw std::runtime_error("HANDOFF_DESTINATION_MISMATCH: the receiver is bound to another wallet directory");
  Bytes expected{static_cast<uint8_t>(network), receiver_ticket};
  expected.insert(expected.end(), here.begin(), here.end());
  expected.insert(expected.end(), record.data.begin() + id_offset, record.data.begin() + location_offset);
  if (ticket && *ticket != expected)
    throw std::runtime_error("HANDOFF_DESTINATION_MISMATCH: the receiving ticket belongs to another installation");
  if (!ticket)
    write_record(keys / "device.ticket", ticket_magic, expected, seed_for);
  return hex_id(record.data.data() + id_offset, id_size);
}

bool install_retired_handoff(const fs::path& directory,
                             const fs::path& keys,
                             const Bip39Seed& seed,
                             Network network,
                             uint32_t account,
                             const std::string& source,
                             const std::string& destination,
                             const std::string& transfer_id,
                             const std::optional<OwnerRoot>& recovery_destination,
                             const std::function<void()>& check_empty,
                             const std::function<void()>& install) {
  DirectoryLock control(directory);
  require_separate_installation(directory, keys);
  const auto seed_for = installation_seed(seed);
  const auto record_ticket = read_ticket(keys, seed_for, network);
  auto record = network_record(directory, network, seed_for, false);
  const auto here = placement(keys.parent_path(), record.data);
  const auto state = record.data[1];
  const auto installing = recovery_destination ? InstallingRecovery : Installing;
  const auto activated = recovery_destination ? ActivatedRecovery : Activated;
  if ((state != AwaitingHandoff && state != installing && state != activated) || !record_ticket ||
      (*record_ticket)[1] != receiver_ticket ||
      !std::equal(here.begin(), here.end(), record.data.begin() + identity_header) ||
      !std::equal(here.begin(), here.end(), record_ticket->begin() + 2) ||
      !std::equal(record_ticket->end() - id_size, record_ticket->end(), record.data.begin() + 2 + id_size) ||
      hex_id(record.data.data() + 2 + id_size, id_size) != destination)
    throw std::runtime_error("HANDOFF_DESTINATION_MISMATCH: the original prepared destination is required");
  SigningAccount scope{account, {}};
  std::copy_n(record_ticket->end() - id_size, id_size, scope.second.begin());
  const auto selection = source + transfer_id;
  Bytes pin(selection.begin(), selection.end());
  if (recovery_destination)
    pin.insert(pin.end(), recovery_destination->begin(), recovery_destination->end());
  if (state == AwaitingHandoff) {
    check_empty();
    record.accounts.insert(scope);
    record.data.insert(record.data.end(), pin.begin(), pin.end());
    record.data[1] = installing;
    record.save(seed_for);
  } else if (!record.accounts.contains(scope) || !std::equal(pin.begin(),
                                                             pin.end(),
                                                             record.data.begin() + identity_header + placement_size,
                                                             record.data.end())) {
    throw std::runtime_error("HANDOFF_DESTINATION_MISMATCH: this installation already selected another transfer");
  }
  sync_directory(directory.string());
  if (state == activated)
    return false;
  if (recovery_destination)
    initialize_recovery_head(directory, destination, seed, account, *recovery_destination);
  install();
  record.data[1] = activated;
  record.save(seed_for);
  return true;
}

void reserve_wallet_network(const fs::path& directory,
                            const Bip39Seed& seed,
                            Network network,
                            const fs::path& existing_keys) {
  DirectoryLock lock(directory);
  const auto seed_for = installation_seed(seed);
  const auto ticket = existing_keys.empty() ? std::nullopt : read_ticket(existing_keys, seed_for, network);
  (void)active_network_record(directory, network, seed_for, ticket);
}

SigningIdentity register_wallet_device(const fs::path& directory,
                                       const fs::path& keys,
                                       const Bip39Seed& seed,
                                       Network network,
                                       uint32_t account,
                                       DeviceRegistration mode) {
  if (mode == DeviceRegistration::Disaster)
    return open_disaster_recovery(directory, keys, seed, network, account);
  DirectoryLock lock(directory);
  const auto seed_for = installation_seed(seed);
  const auto ticket_path = keys / "device.ticket";
  // A ticket records the network even when the data directory arrives on a new installation.
  auto ticket = read_ticket(keys, seed_for, network);
  require_separate_installation(directory, keys);
  if (mode == DeviceRegistration::Receiver && (!ticket || (*ticket)[1] != receiver_ticket))
    throw std::runtime_error("HANDOFF_AWAITING_ACTIVATION: missing receiving ticket");
  auto record = active_network_record(directory, network, seed_for, ticket);
  const auto here = placement(keys.parent_path(), record.data);
  const auto primary = record.data.begin() + 2 + id_size;
  if (record.data[1] == Activated || record.data[1] == ActivatedRecovery) {
    if (mode != DeviceRegistration::Receiver ||
        !std::equal(here.begin(), here.end(), record.data.begin() + identity_header) ||
        !std::equal(here.begin(), here.end(), ticket->begin() + 2) ||
        !std::equal(primary, primary + id_size, ticket->end() - id_size) || record.accounts.begin()->first != account)
      throw std::runtime_error("HANDOFF_AWAITING_ACTIVATION: a different receiver owns this transfer");
    sync_directory(directory.string());
    if (record.data[1] == ActivatedRecovery) {
      OwnerRoot to{};
      std::copy(record.data.end() - to.size(), record.data.end(), to.begin());
      if (!canonical_word(to))
        throw std::runtime_error("invalid handoff recovery destination");
      const auto id = hex_id(&*primary, id_size);
      auto lease = std::make_shared<SigningLease>(record.path, false);
      lease->observe_recovery_account(record, account);
      return {id, false, false, {}, std::move(lease), to, existing_recovery_head(directory, id)};
    }
  }
  const bool unclaimed = record.data[1] == Unclaimed;
  if (!ticket || !std::equal(here.begin(), here.end(), ticket->begin() + 2)) {
    // A copied or legacy identity can never bootstrap itself as the sole writer.
    const bool bootstrap = unclaimed && !ticket &&
                           fs::symlink_status(keys / "device_id").type() == fs::file_type::not_found &&
                           fs::symlink_status(keys / "ranges.dat").type() == fs::file_type::not_found;
    ticket = Bytes{static_cast<uint8_t>(network), static_cast<uint8_t>(bootstrap)};
    ticket->insert(ticket->end(), here.begin(), here.end());
    ticket->resize(ticket->size() + id_size);
    randombytes_buf(ticket->data() + 2 + here.size(), id_size);
    write_record(ticket_path, ticket_magic, *ticket, seed_for);
  }
  const auto id = ticket->end() - id_size;
  if (unclaimed) {
    record.data[1] = (*ticket)[1] ? Assigned : Closed;
    if (record.data[1] == Assigned)
      std::copy(id, ticket->end(), primary);
    record.save(seed_for);
  }
  const bool is_primary = (record.data[1] == Assigned || record.data[1] == Reclaimed || record.data[1] == Activated) &&
                          std::equal(id, ticket->end(), primary);
  const bool reclaim = mode == DeviceRegistration::Reclaim && !is_primary;
  const auto ticket_id = hex_id(&*id, id_size);
  std::string owner;
  if (is_primary || reclaim) {
    if (record.data[1] == Reclaimed)
      owner.assign(primary + id_size, record.data.end());
    else if (record.data[1] == Assigned || record.data[1] == Activated)
      owner = hex_id(&*primary, id_size);
  }
  auto lease = std::make_shared<SigningLease>(record.path, reclaim);
  SigningAccount scope{account, {}};
  std::copy(id, ticket->end(), scope.second.begin());
  lease->prepare_account(record, scope, seed_for);
  std::string predecessor;
  if (record.data[1] == Activated) {
    const size_t start = identity_header + placement_size;
    if (record.data.size() > start + 64)
      predecessor.assign(record.data.begin() + start, record.data.end() - 64);
  }
  return {ticket_id, is_primary, reclaim, owner, std::move(lease), std::nullopt, {}, std::move(predecessor)};
}

void finish_wallet_reclaim(SigningIdentity& identity, const fs::path& keys, const Bip39Seed& seed, Network network) {
  if (!identity.reclaiming || !identity.lease || identity.range_owner.empty() || identity.range_owner.size() > 255)
    throw std::runtime_error("incomplete wallet reclaim");
  DirectoryLock lock(identity.lease->directory);
  const auto seed_for = installation_seed(seed);
  auto record = network_record(identity.lease->directory, network, seed_for);
  auto ticket = read_ticket(keys, seed_for, network);
  const auto here = placement(keys.parent_path(), record.data);
  if (!ticket || !std::equal(here.begin(), here.end(), ticket->begin() + 2) ||
      hex_id(&*(ticket->end() - id_size), id_size) != identity.id)
    throw std::runtime_error("wallet directory changed during reclaim");
  // Change the salt to retire every old ticket, including pre-scan backups at
  // this very path. A crash before publishing the registry leaves the old primary in charge.
  record.data.resize(2 + 2 * id_size);
  randombytes_buf(record.data.data() + 2, id_size);
  std::copy(ticket->end() - id_size, ticket->end(), record.data.begin() + 2 + id_size);
  const auto successor = placement(keys.parent_path(), record.data);
  std::copy(successor.begin(), successor.end(), ticket->begin() + 2);
  write_record(keys / "device.ticket", ticket_magic, *ticket, seed_for);
  record.data[1] = Reclaimed;
  record.data.insert(record.data.end(), identity.range_owner.begin(), identity.range_owner.end());
  record.save(seed_for);
  identity.lease->saved_reclaim(record);
  identity.lease->share();
  identity.reclaiming = false;
  identity.primary = true;
}
}
