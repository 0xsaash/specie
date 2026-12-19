// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Preserve signing-account history across installation updates and distinguish older records without an inventory.
#include "installation_record.hpp"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/wallet_mac.h"
#include <algorithm>
#include <string_view>

namespace specie::walletd {
namespace {
constexpr std::string_view magic = "SPCINST2";
constexpr std::string_view legacy = "SPCINST1";
}

std::vector<uint8_t> InstallationRecord::encode(const InstallationSeedFor& seed_for) const {
  if (data.size() > UINT16_MAX)
    throw std::runtime_error("installation identity too large");
  std::vector<uint8_t> bytes(magic.begin(), magic.end());
  bytes.push_back(uint8_t(data.size()));
  bytes.push_back(uint8_t(data.size() >> 8));
  bytes.insert(bytes.end(), data.begin(), data.end());
  bytes.push_back(known_history);
  for (const auto& [account, ticket] : accounts) {
    for (unsigned shift = 0; shift < 32; shift += 8)
      bytes.push_back(uint8_t(account >> shift));
    bytes.insert(bytes.end(), ticket.begin(), ticket.end());
  }
  wallet::wallet_mac_append(bytes, seed_for);
  return bytes;
}

void InstallationRecord::save(const InstallationSeedFor& seed_for) {
  authenticated = encode(seed_for);
  wallet::atomic_write(path.string(), authenticated);
}

InstallationRecord read_installation_record(const std::filesystem::path& path, const InstallationSeedFor& seed_for) {
  InstallationRecord result{path, {}, {}, true, {}};
  const auto type = std::filesystem::symlink_status(path).type();
  if (type == std::filesystem::file_type::not_found)
    return result;
  if (type != std::filesystem::file_type::regular ||
      wallet::read_file_status(path.string(), result.authenticated) != wallet::ReadStatus::Ok)
    throw std::runtime_error("unreadable wallet installation identity");
  auto bytes = result.authenticated;
  if (!wallet::wallet_mac_verify_strip(bytes, seed_for) || bytes.size() <= magic.size())
    throw std::runtime_error("unauthenticated wallet installation identity");
  if (std::equal(legacy.begin(), legacy.end(), bytes.begin())) {
    result.data.assign(bytes.begin() + legacy.size(), bytes.end());
    result.known_history = false;
    return result;
  }
  if (!std::equal(magic.begin(), magic.end(), bytes.begin()) || bytes.size() < magic.size() + 3)
    throw std::runtime_error("malformed wallet installation identity");
  const size_t start = magic.size() + 2;
  const size_t end = start + bytes[magic.size()] + (unsigned(bytes[magic.size() + 1]) << 8);
  constexpr size_t entry_size = 4 + std::tuple_size_v<SigningAccount::second_type>;
  if (end <= start || end >= bytes.size() || bytes[end] > 1 || (bytes.size() - end - 1) % entry_size)
    throw std::runtime_error("malformed installation account inventory");
  result.data.assign(bytes.begin() + start, bytes.begin() + end);
  result.known_history = bytes[end];
  for (size_t i = end + 1; i < bytes.size(); i += entry_size) {
    uint32_t account = 0;
    for (unsigned j = 0; j < 4; ++j)
      account |= uint32_t(bytes[i + j]) << (8 * j);
    SigningAccount scope{account, {}};
    std::copy_n(bytes.begin() + i + 4, scope.second.size(), scope.second.begin());
    if (!result.accounts.empty() && scope <= *result.accounts.rbegin())
      throw std::runtime_error("unordered installation account inventory");
    result.accounts.insert(result.accounts.end(), scope);
  }
  return result;
}
}
