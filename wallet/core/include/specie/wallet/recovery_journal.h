// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#pragma once
#include "specie/wallet/signer.h"
#include <array>
#include <filesystem>
#include <functional>
#include <optional>
#include <vector>

namespace specie::wallet {
struct Path;
using RecoveryHash = std::array<uint8_t, 32>;
using JournalSeed = std::function<Seed(const Path&)>;

// The installation holds the authenticated head. The wallet directory holds the encrypted journal.
// Only preparation of a new identity, or installation of an authenticated retired transfer, initializes a head.
class RecoveryJournal {
public:
  static void initialize(const std::filesystem::path& head, const OwnerRoot& destination, const JournalSeed& seed_for);
  RecoveryJournal(std::filesystem::path head, OwnerRoot destination, JournalSeed seed_for);
  void reconcile(const std::string& store);
  void verify(const std::string& store) const;
  void commit(const std::string& store,
              const std::vector<uint8_t>& bytes,
              std::optional<RecoveryHash> new_coverage,
              bool clear_coverage = false);
  const std::optional<RecoveryHash>& coverage() const { return state_.coverage; }

private:
  struct Head {
    std::optional<RecoveryHash> file;
    std::optional<RecoveryHash> coverage;
    bool operator==(const Head&) const = default;
  };
  Head read() const;
  void write(const Head& state) const;
  std::filesystem::path head_;
  OwnerRoot destination_;
  JournalSeed seed_for_;
  Head state_;
};
}
