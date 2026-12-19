// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// highwater.h: the persisted anti-rollback state of the wallet's keys.
// It holds a per-address monotonic high-water (the highest leaf cursor ever handed out, a lower
// bound on leaves consumed) and the freshness proof (last scanned tip height and hash, plus the
// immutable birthday) that the per-sign gate compares against the node's current tip.
// The file carries a keyed MAC, mac_key = sha256("SPCHWMAC" || seed_for(0,0,0)). The MAC stops
// forgery and binds the file to the seed, but not rollback of the whole file; the chain floor and
// the freshness gate cover that. The file loader refuses an invalid MAC or malformed address floors.
#ifndef SPECIE_WALLET_HIGHWATER_H
#define SPECIE_WALLET_HIGHWATER_H

#include <array>
#include <cstdint>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "specie/wallet/coin.h"
#include "specie/wallet/signer.h"

namespace specie::wallet {

struct Path;

// Persisted high-water cursors, scan tip and birthday used by the anti-rollback gate.
struct HighWater {
  uint64_t birthday = 0;
  uint64_t last_scanned_height = 0;
  Hash last_scanned_hash{};
  std::map<std::pair<uint32_t, uint32_t>, uint64_t> hw;

  uint64_t high_water_for(uint32_t change, uint32_t index) const {
    auto it = hw.find({change, index});
    return it == hw.end() ? 0 : it->second;
  }
  // Raises an address's high-water, never lowers it; returns true if it changed.
  bool raise(uint32_t change, uint32_t index, uint64_t leaf_count) {
    auto& v = hw[{change, index}];
    if (leaf_count > v) {
      v = leaf_count;
      return true;
    }
    return false;
  }
  bool operator==(const HighWater& o) const {
    return birthday == o.birthday && last_scanned_height == o.last_scanned_height &&
           last_scanned_hash == o.last_scanned_hash && hw == o.hw;
  }
};

// Derives the 32-byte wallet-level MAC key from the seed at path (0,0,0).
std::array<uint8_t, 32> highwater_mac_key(const std::function<Seed(const Path&)>& seed_for);

// Serializes the state and appends the keyed MAC.
std::vector<uint8_t> highwater_serialize(const HighWater& h, const std::function<Seed(const Path&)>& seed_for);
// Returns the decoded state only when the MAC, framing and address floors are valid.
std::optional<HighWater> highwater_deserialize(const std::vector<uint8_t>& b,
                                               const std::function<Seed(const Path&)>& seed_for);
// Returns nullopt for an absent file and throws if an existing file cannot be read or verified.
std::optional<HighWater> highwater_load(const std::string& path, const std::function<Seed(const Path&)>& seed_for);
// Writes the MAC'd state atomically.
void highwater_store(const std::string& path, const HighWater& h, const std::function<Seed(const Path&)>& seed_for);

}

#endif
