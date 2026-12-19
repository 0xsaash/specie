// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "installation.hpp"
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
namespace fs = std::filesystem;
using namespace specie::wallet;
// This stable file stays locked while a signer is open. The authenticated seed
// record itself is atomically replaced, so locking its inode would race a reclaim.
class SigningLease {
public:
  SigningLease(const fs::path& record, bool exclusive) : directory(record.parent_path()), record_path(record) {
    fd = ::open((record.string() + ".lock").c_str(), O_CREAT | O_NOFOLLOW | O_CLOEXEC | O_RDWR, 0600);
    if (fd < 0)
      throw std::runtime_error("cannot open wallet signing lock");
    if (flock(fd, (exclusive ? LOCK_EX : LOCK_SH) | LOCK_NB) != 0) {
      close(fd);
      throw std::runtime_error("SIGNER_BUSY: lock the other wallets using this seed before reclaiming it");
    }
  }
  ~SigningLease() { close(fd); }
  SigningLease(const SigningLease&) = delete;
  SigningLease& operator=(const SigningLease&) = delete;
  void share() {
    if (flock(fd, LOCK_SH) != 0)
      throw std::runtime_error("cannot retain wallet signing lock");
  }
  void exclusive(const std::function<void()>& inspect);
  // Prepare the authenticated update while the seed is available. Signer setup can
  // then erase the seed and check grants before committing the account under the lock.
  void prepare_account(InstallationRecord& record, const SigningAccount& scope, const InstallationSeedFor& seed_for) {
    selected = scope.first;
    expected = sha256(record.authenticated);
    record.accounts.insert(scope);
    proposed = record.encode(seed_for);
    fully_covered = record.known_history && record.accounts.size() == 1;
  }
  void admit_account();
  void require_account(uint32_t account) const;
  void saved_reclaim(const InstallationRecord& record) { expected = sha256(record.authenticated); }
  const fs::path directory;

private:
  const fs::path record_path;
  uint32_t selected{};
  bool fully_covered = false;
  std::array<uint8_t, 32> expected{};
  std::vector<uint8_t> proposed;
  int fd;
};
namespace {
using Bytes = std::vector<uint8_t>;
using SeedFor = std::function<Seed(const Path&)>;
constexpr std::string_view ticket_magic = "SPCDEVC1";
constexpr size_t id_size = 16;
constexpr size_t placement_size = 32;
constexpr size_t ticket_size = 2 + placement_size + id_size;
constexpr uint8_t receiver_ticket = 2;
enum Bootstrap : uint8_t { Unclaimed, Assigned, Closed, Reclaimed, AwaitingHandoff, Retired };
constexpr size_t identity_header = 2 + 2 * id_size;
constexpr size_t retirement_tail = 32 + 64;

std::string hex_id(const uint8_t* bytes, size_t size) {
  std::string hex(size * 2 + 1, '\0');
  sodium_bin2hex(hex.data(), hex.size(), bytes, size);
  hex.pop_back();
  return hex;
}

class DirectoryLock {
public:
  explicit DirectoryLock(const fs::path& dir) {
    if (::mkdir(dir.c_str(), 0700) != 0 && errno != EEXIST)
      throw std::runtime_error("cannot create wallet installation directory");
    fd = ::open(dir.c_str(), O_RDONLY | O_NOFOLLOW | O_DIRECTORY | O_CLOEXEC);
    struct stat st{};
    if (fd < 0 || fstat(fd, &st) || st.st_uid != geteuid() || (st.st_mode & 077) || flock(fd, LOCK_EX) != 0) {
      if (fd >= 0)
        close(fd);
      throw std::runtime_error("cannot lock private wallet installation directory");
    }
  }
  ~DirectoryLock() { close(fd); }
  DirectoryLock(const DirectoryLock&) = delete;
  DirectoryLock& operator=(const DirectoryLock&) = delete;

private:
  int fd;
};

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

InstallationRecord network_record(const fs::path& dir, Network net, const SeedFor& seed_for, bool create = true) {
  Bytes index{'S', 'P', 'C', 'I', 'N', 'D', 'X', '1'};
  wallet_mac_append(index, seed_for);
  auto record = read_installation_record(dir / hex_id(index.data() + 8, WALLET_MAC_LEN), seed_for);
  constexpr size_t header = 2 + 2 * id_size;
  auto& data = record.data;
  if (record.authenticated.empty()) {
    if (!create)
      throw std::runtime_error("HANDOFF_DESTINATION_MISMATCH: the receiving installation has no matching record");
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
  if (state > Retired || (state == Retired && data.size() != header + retirement_tail) ||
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
  if (ticket && (*ticket)[1] > receiver_ticket)
    throw std::runtime_error("malformed wallet device ticket");
  return ticket;
}
InstallationRecord active_network_record(const fs::path& directory,
                                         Network network,
                                         const SeedFor& seed_for,
                                         const std::optional<Bytes>& ticket) {
  if (ticket && (*ticket)[1] == receiver_ticket)
    throw std::runtime_error("HANDOFF_AWAITING_ACTIVATION: this destination has no signing authority");
  auto record = network_record(directory, network, seed_for);
  if (record.data[1] == Retired)
    throw std::runtime_error("HANDOFF_SOURCE_RETIRED: the source has permanently transferred signing authority");
  if (record.data[1] == AwaitingHandoff)
    throw std::runtime_error("HANDOFF_AWAITING_ACTIVATION: this destination has no signing authority");
  return record;
}
void require_separate_installation(const fs::path& directory, const fs::path& keys) {
  const auto relative = fs::canonical(directory).lexically_relative(fs::canonical(keys.parent_path()));
  if (!relative.empty() && *relative.begin() != "..")
    throw std::runtime_error("wallet installation directory must be outside the wallet data directory");
}
}

void SigningLease::exclusive(const std::function<void()>& inspect) {
  // flock conversion may release our shared lock even when the upgrade fails.
  // All other opens and conversions take this directory lock first.
  DirectoryLock control(directory);
  auto change = [&](int type) {
    int rc;
    do {
      rc = ::flock(fd, type | LOCK_NB);
    } while (rc < 0 && errno == EINTR);
    return rc == 0;
  };
  if (!change(LOCK_EX)) {
    if (!change(LOCK_SH))
      throw SigningLeaseLost();
    throw std::runtime_error("SIGNER_BUSY: close other wallets using this seed before the handoff");
  }
  std::exception_ptr failure;
  try {
    inspect();
  } catch (...) {
    failure = std::current_exception();
  }
  if (!change(LOCK_SH))
    throw SigningLeaseLost();
  if (failure)
    std::rethrow_exception(failure);
}

void SigningLease::admit_account() {
  DirectoryLock control(directory);
  Bytes current;
  if (proposed.empty() || fs::symlink_status(record_path).type() != fs::file_type::regular ||
      !read_file(record_path.string(), current))
    throw std::runtime_error("missing wallet signing-account registration");
  if (current != proposed) {
    if (sha256(current) != expected)
      throw std::runtime_error("SIGNER_BUSY: signing accounts changed during unlock; retry unlock");
    atomic_write(record_path.string(), proposed);
  }
  expected = sha256(proposed);
  proposed.clear();
}

void SigningLease::require_account(uint32_t account) const {
  Bytes current;
  if (!proposed.empty() || !fully_covered || selected != account)
    throw std::runtime_error("HANDOFF_ACCOUNT_COVERAGE: the account snapshot cannot cover this seed's signing history");
  if (fs::symlink_status(record_path).type() != fs::file_type::regular || !read_file(record_path.string(), current) ||
      sha256(current) != expected)
    throw std::runtime_error("HANDOFF_ACCOUNT_COVERAGE: the installation record changed; reopen the source wallet");
}

void admit_signing_account(const SigningIdentity& identity) {
  identity.lease->admit_account();
}

void with_exclusive_source(const SigningIdentity& identity,
                           uint32_t account,
                           const std::function<void(const ExclusiveSource&)>& inspect) {
  if (!identity.primary || identity.reclaiming || !identity.lease)
    throw std::runtime_error("HANDOFF_SOURCE_REQUIRED: no primary signing lease");
  identity.lease->exclusive([&] {
    identity.lease->require_account(account);
    inspect(ExclusiveSource(identity, account));
  });
}

namespace {
std::string primary_at(const InstallationRecord& record,
                       const fs::path& keys,
                       Network net,
                       const SeedFor& seed_for,
                       uint32_t account) {
  const auto ticket = read_ticket(keys, seed_for, net);
  const auto here = placement(keys.parent_path(), record.data);
  const auto primary = record.data.begin() + 2 + id_size;
  if (!ticket || (*ticket)[1] == receiver_ticket || !std::equal(here.begin(), here.end(), ticket->begin() + 2) ||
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
  if ((record.data[1] != Assigned && record.data[1] != Reclaimed) ||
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
bool has_handoff_receiver_ticket(const fs::path& keys) {
  if (keys.empty())
    return false;
  Bytes bytes;
  return read_file_status((keys / "device.ticket").string(), bytes) == ReadStatus::Ok &&
         bytes.size() >= ticket_magic.size() + 2 &&
         std::equal(ticket_magic.begin(), ticket_magic.end(), bytes.begin()) &&
         bytes[ticket_magic.size() + 1] == receiver_ticket;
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
  DirectoryLock lock(directory);
  const auto seed_for = installation_seed(seed);
  const auto ticket_path = keys / "device.ticket";
  // A ticket records the network even when the data directory arrives on a new installation.
  auto ticket = read_ticket(keys, seed_for, network);
  require_separate_installation(directory, keys);
  auto record = active_network_record(directory, network, seed_for, ticket);
  const auto here = placement(keys.parent_path(), record.data);
  const auto primary = record.data.begin() + 2 + id_size;
  const bool unclaimed = record.data[1] == Unclaimed;
  if (!ticket || !std::equal(here.begin(), here.end(), ticket->begin() + 2)) {
    // A copied or legacy identity can never bootstrap itself as the sole writer.
    const bool bootstrap = mode != DeviceRegistration::Enrol && unclaimed && !ticket &&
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
  const bool is_primary =
      (record.data[1] == Assigned || record.data[1] == Reclaimed) && std::equal(id, ticket->end(), primary);
  const bool reclaim = mode == DeviceRegistration::Reclaim && !is_primary;
  const auto ticket_id = hex_id(&*id, id_size);
  std::string owner;
  if (is_primary || reclaim) {
    if (record.data[1] == Reclaimed)
      owner.assign(primary + id_size, record.data.end());
    else if (record.data[1] == Assigned)
      owner = hex_id(&*primary, id_size);
  }
  auto lease = std::make_shared<SigningLease>(record.path, reclaim);
  SigningAccount scope{account, {}};
  std::copy(id, ticket->end(), scope.second.begin());
  lease->prepare_account(record, scope, seed_for);
  return {ticket_id, is_primary, reclaim, owner, std::move(lease)};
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
