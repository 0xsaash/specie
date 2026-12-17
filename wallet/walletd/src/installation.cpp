// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "installation.hpp"
#include "specie/wallet/specie_wallet.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/wallet_mac.h"

#include <algorithm>
#include <cerrno>
#include <fcntl.h>
#include <sodium.h>
#include <string_view>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

namespace specie::walletd {
namespace fs = std::filesystem;
using namespace specie::wallet;
namespace {
using Bytes = std::vector<uint8_t>;
using SeedFor = std::function<Seed(const Path&)>;
constexpr std::string_view network_magic = "SPCINST1";
constexpr std::string_view ticket_magic = "SPCDEVC1";
constexpr size_t id_size = 16;
constexpr size_t placement_size = 32;
constexpr size_t ticket_size = 2 + placement_size + id_size;
enum Bootstrap : uint8_t { Unclaimed, Assigned, Closed };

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

struct NetworkRecord {
  fs::path path;
  // Network, bootstrap state, random installation salt, and primary device ID.
  Bytes data;
};

NetworkRecord network_record(const fs::path& dir, Network net, const SeedFor& seed_for) {
  Bytes index{'S', 'P', 'C', 'I', 'N', 'D', 'X', '1'};
  wallet_mac_append(index, seed_for);
  const auto path = dir / hex_id(index.data() + 8, WALLET_MAC_LEN);
  auto data = read_record(path, network_magic, 2 + 2 * id_size, seed_for);
  if (!data) {
    // Make the directory entry itself durable before depending on its contents.
    sync_directory(dir.parent_path().string());
    data.emplace(2 + 2 * id_size, 0);
    data->front() = static_cast<uint8_t>(net);
    randombytes_buf(data->data() + 2, id_size);
    write_record(path, network_magic, *data, seed_for);
  }
  if (data->front() != static_cast<uint8_t>(net))
    throw std::runtime_error("SEED_NETWORK_MISMATCH: this installation already uses this seed on another network");
  return {path, std::move(*data)};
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
  return ticket;
}
}

void reserve_wallet_network(const fs::path& directory,
                            const Bip39Seed& seed,
                            Network network,
                            const fs::path& existing_keys) {
  DirectoryLock lock(directory);
  const auto seed_for = installation_seed(seed);
  if (!existing_keys.empty())
    (void)read_ticket(existing_keys, seed_for, network);
  (void)network_record(directory, network, seed_for);
}

SigningIdentity register_wallet_device(const fs::path& directory,
                                       const fs::path& keys,
                                       const Bip39Seed& seed,
                                       Network network) {
  DirectoryLock lock(directory);
  const auto seed_for = installation_seed(seed);
  const auto ticket_path = keys / "device.ticket";
  // A ticket records the network even when the data directory arrives on a new installation.
  auto ticket = read_ticket(keys, seed_for, network);
  const auto relative = fs::canonical(directory).lexically_relative(fs::canonical(keys.parent_path()));
  if (!relative.empty() && *relative.begin() != "..")
    throw std::runtime_error("wallet installation directory must be outside the wallet data directory");
  auto record = network_record(directory, network, seed_for);
  const auto here = placement(keys.parent_path(), record.data);
  const auto primary = record.data.begin() + 2 + id_size;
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
    write_record(record.path, network_magic, record.data, seed_for);
  }
  return {hex_id(&*id, id_size), record.data[1] == Assigned && std::equal(id, ticket->end(), primary)};
}
}
