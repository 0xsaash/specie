// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Genesis state root: the empty state tree's root, as the genesis header's stateRoot.
//
// Because the genesis stateRoot is a known constant, genesis is self-contained and needs no trust
// base. The bytes derive from the conformance pin's display hex (12 limbs of 8 hex digits, width 24)
// by reversing each 32-bit limb to little-endian, the header field encoding of 48 bytes.

#ifndef SPECIE_CONSENSUS_GENESIS_ROOTS_H
#define SPECIE_CONSENSUS_GENESIS_ROOTS_H

#include <consensus/consensus_constants.h>

#include <array>
#include <cstddef>
#include <cstdint>

namespace specie::consensus {

// The loop reads exactly 96 hex chars; a shorter literal reads out of bounds,
// a longer one silently drops limbs.
static_assert(R_GENESIS_HEX.size() == 96, "R_GENESIS_HEX must be 96 hex chars (12 limbs × 8) — re-pin drift");

// Returns the 48 header stateRoot field bytes of the genesis root (per-limb little-endian).
inline std::array<uint8_t, 48> RGenesisStateRootBytes() {
  auto hexval = [](char c) -> uint8_t {
    if (c >= '0' && c <= '9')
      return c - '0';
    if (c >= 'a' && c <= 'f')
      return c - 'a' + 10;
    return c - 'A' + 10;
  };
  std::array<uint8_t, 48> be{};
  for (size_t i = 0; i < 48; ++i)
    be[i] = (hexval(R_GENESIS_HEX[2 * i]) << 4) | hexval(R_GENESIS_HEX[2 * i + 1]);
  std::array<uint8_t, 48> field{};
  for (size_t limb = 0; limb < 12; ++limb)
    for (size_t b = 0; b < 4; ++b)
      field[limb * 4 + b] = be[limb * 4 + (3 - b)];
  return field;
}

}

#endif
