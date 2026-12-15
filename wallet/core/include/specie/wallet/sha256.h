// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// A small self-contained SHA-256.
// Used for the durable-store integrity checksum and as the mock ABI's stand-in hash.
// SHA-256 is not the Specie consensus hash (Poseidon2 over KoalaBear); the mock uses it only as a
// deterministic placeholder.

#ifndef SPECIE_WALLET_SHA256_H
#define SPECIE_WALLET_SHA256_H

#include <array>
#include <cstdint>
#include <cstddef>
#include <vector>

namespace specie::wallet {

// Returns the SHA-256 digest of len bytes at data.
std::array<uint8_t, 32> sha256(const uint8_t* data, size_t len);

inline std::array<uint8_t, 32> sha256(const std::vector<uint8_t>& v) {
  return sha256(v.data(), v.size());
}

}

#endif
