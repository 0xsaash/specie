// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// keychain_manifest.h: the public backup and watch-only manifest.
// It holds what is needed to rebuild the keychain's public view: network, account, generated
// roots, active index and the device leaf range. It holds no secret; the seed is held separately.
// The encoding is versioned and checksummed (magic, version, body, sha256).
// The sha256 trailer is an unkeyed integrity check: it catches corruption, not tampering. A keyed
// MAC could not be verified while the wallet is locked, which is when watch-only use happens.
// A writer of the datadir can plant foreign roots (display-level deception only; spends re-derive
// from the seed). Unlock reconciles the watch set to the seed-derived roots.

#ifndef SPECIE_WALLET_KEYCHAIN_MANIFEST_H
#define SPECIE_WALLET_KEYCHAIN_MANIFEST_H

#include <cstdint>
#include <optional>
#include <vector>

#include "specie/wallet/address.h"
#include "specie/wallet/owner.h"

namespace specie::wallet {

// One generated root: an address index and its owner (the address's XMSS root).
struct ManifestRoot {
  uint32_t index = 0;
  OwnerRoot owner{};
};

// Public keychain description: network, account, active index, leaf range and roots.
struct KeychainManifest {
  uint32_t version = 1;
  Network net = Network::Regtest;
  uint32_t account = 0;
  uint32_t active_index = 0;
  uint64_t range_lo = 0;
  uint64_t range_hi = (1ull << 16);
  std::vector<ManifestRoot> roots;
};

// Serializes to the versioned, checksummed encoding; deterministic.
std::vector<uint8_t> serialize_manifest(const KeychainManifest& m);

// Parses a manifest; nullopt on bad magic, version, size or checksum. Never throws.
std::optional<KeychainManifest> deserialize_manifest(const std::vector<uint8_t>& v);

}

#endif
