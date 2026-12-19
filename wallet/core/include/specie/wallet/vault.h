// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The binding vault: a replicated, encrypted replica of the bind-once signer's binding map, plus
// the pending-allocation set and per-device leaf-range claims.
// Merge is set union: it never unbinds a path or rebinds it to a different digest. The same path
// bound to two digests is a double-sign alarm to be reported, not a conflict to resolve.
// The channel needs availability only; confidentiality and integrity come from the seed-derived
// key vault_key = h2(field(bip39[32:64]), [DOM_VLT, 0^11]), which is fixed by the wallet spec.
// The container (XChaCha20-Poly1305 under sha256(vault_key), random 24-byte nonce stored in the
// header and authenticated as AAD) is implementation-defined and not cross-implementation portable.

#ifndef SPECIE_WALLET_VAULT_H
#define SPECIE_WALLET_VAULT_H

#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

#include "specie/wallet/address.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/leaf_cursor.h"

namespace specie::wallet {

// Domain tag ("VLT0") for the vault encryption-key derivation.
inline constexpr uint32_t DOM_VLT = 0x564c5430u;

// Derives the 48-byte vault key from the BIP39 seed material.
std::array<uint8_t, 48> derive_vault_key(const std::array<uint8_t, 64>& bip39);

// The installed-wallet fingerprint covers all 64 seed bytes, including raw-seed imports.
std::array<uint8_t, 32> seed_fingerprint(const std::array<uint8_t, 64>& seed);

// A seed may have independent signing records for each account and network.
struct VaultScope {
  std::array<uint8_t, 32> fingerprint;
  Network network;
  uint32_t account;
};

enum class VaultScopeMatch { Matching, Unrelated, Indeterminate };

// Authenticated origin and scan position of one writer's snapshot.
struct VaultWriter {
  std::string device_id;
  uint64_t sequence = 0;
  int64_t scanned_height = -1;
  Hash scanned_hash{};
};

using VaultSequences = std::map<std::string, uint64_t>;

// Plaintext vault replica: bindings, pending allocations and leaf-range claims.
struct VaultContent {
  std::map<Path, Binding> bindings;
  std::vector<Path> pending_allocs;
  // Safety-critical: ranges record authority (which leaves a device may take), bindings record fact;
  // losing or corrupting a range can cause leaf reuse.
  std::vector<RangeRecord> ranges;
  std::optional<VaultWriter> writer;
  RecoveryLeafMap recovery_leaves;
};

// Overlapping leaf ranges on one branch; reuse may already have occurred, so signing must freeze.
struct RangeConflict {
  uint32_t change = 0;
  std::string device_a, device_b;
  LeafRange a, b;
};

// Thrown when a merge finds range conflicts and the caller gave no sink for them.
struct UnhandledRangeConflict : std::runtime_error {
  UnhandledRangeConflict()
      : std::runtime_error("vault merge found overlapping leaf ranges but the caller "
                           "provided no sink — refusing to merge silently (spec vault)") {}
};

// Same path bound to two different digests across replicas: a double-sign that discloses the key.
struct MergeConflict {
  Path path;
  Msg local;
  Msg incoming;
};

class Vault {
public:
  // Encodes range claims and per-writer sequence floors for the authenticated local record.
  static std::vector<uint8_t> encode_ranges(const std::vector<RangeRecord>& ranges, const VaultSequences& sequences);
  static std::optional<std::vector<RangeRecord>> decode_ranges(const std::vector<uint8_t>& bytes,
                                                               VaultSequences& sequences);

  // Serializes and AEAD-seals content under vault_key into a vault blob.
  static std::vector<uint8_t> seal(const std::array<uint8_t, 48>& vault_key,
                                   VaultScope scope,
                                   const VaultContent& content);

  // The scope tag selects candidate replicas. Only a successful open authenticates their contents.
  static VaultScopeMatch scope_match(const std::array<uint8_t, 48>& vault_key,
                                     VaultScope scope,
                                     const std::vector<uint8_t>& blob);

  // Decrypts a blob; nullopt on wrong scope, wrong key, tampering or malformed content.
  static std::optional<VaultContent> open(const std::array<uint8_t, 48>& vault_key,
                                          VaultScope scope,
                                          const std::vector<uint8_t>& blob);

  // Merges incoming into into by set union; returns double-sign conflicts and keeps local bindings.
  static std::vector<MergeConflict> merge(VaultContent& into,
                                          const VaultContent& incoming,
                                          std::vector<RangeConflict>* out_range_conflicts = nullptr);

  // Returns the claims still usable after conflicts, dropping every claim on an affected branch.
  static std::vector<RangeRecord> usable_after_conflicts(const std::vector<RangeRecord>& claims,
                                                         const std::vector<RangeConflict>& conflicts);
};

}

#endif
