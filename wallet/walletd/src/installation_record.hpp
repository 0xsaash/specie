// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The seed-wide installation identity and its inventory of signing accounts share one authenticated record.
#ifndef SPECIE_WALLETD_INSTALLATION_RECORD_HPP
#define SPECIE_WALLETD_INSTALLATION_RECORD_HPP

#include "specie/wallet/binding.h"
#include <filesystem>
#include <set>

namespace specie::walletd {
using InstallationSeedFor = std::function<wallet::Seed(const wallet::Path&)>;

using SigningAccount = std::pair<uint32_t, std::array<uint8_t, 16>>;

struct InstallationRecord {
  std::filesystem::path path;
  std::vector<uint8_t> data;
  std::set<SigningAccount> accounts;
  bool known_history = true;
  std::vector<uint8_t> authenticated;

  // Prepare an atomic replacement while the installation lock is held.
  std::vector<uint8_t> encode(const InstallationSeedFor& seed_for) const;
  void save(const InstallationSeedFor& seed_for);
};

// An absent record has empty identity data. An invalid existing record throws.
InstallationRecord read_installation_record(const std::filesystem::path& path, const InstallationSeedFor& seed_for);
}
#endif
