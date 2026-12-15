// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Single definition of the Word <-> raw-bytes encoding.
// A consensus Word is 12 KoalaBear limbs, each a canonical u32 little-endian, 48 bytes in all.
// Every first-party site converts through WordFromBytes / WordToBytes so the limb count (12) lives
// in one place; a hand-rolled loop with the wrong count would silently truncate a Word.
// ci/word_width_tripwire.sh forbids hand-rolled limb loops elsewhere in first-party source.
// These are raw reads and writes: no field reduction and no canonicality check. Consensus Words are
// already canonical; wire parsing validates that separately. The vendored wallet ABI
// word_from_bytes asserts canonicality and serves a different contract.
#pragma once

#include <array>
#include <cstddef>
#include <cstdint>

namespace specie::ledger {

// A Word as 12 native u32 limbs, the same type as the prover-side W12.
using WordLimbs = std::array<uint32_t, 12>;
inline constexpr std::size_t WORD_BYTES = 48;
inline constexpr int WORD_LIMBS = 12;

// Reads 48 bytes as 12 little-endian u32 limbs, with no reduction or canonicality check.
inline void WordFromBytes(const uint8_t* p, uint32_t* w) {
  for (int i = 0; i < WORD_LIMBS; ++i)
    w[i] = (uint32_t)p[4 * i] | ((uint32_t)p[4 * i + 1] << 8) | ((uint32_t)p[4 * i + 2] << 16) |
           ((uint32_t)p[4 * i + 3] << 24);
}
inline WordLimbs WordFromBytes(const uint8_t* p) {
  WordLimbs w{};
  WordFromBytes(p, w.data());
  return w;
}

// Writes 12 limbs as 48 bytes, each limb little-endian.
inline void WordToBytes(const uint32_t* w, uint8_t* out) {
  for (int i = 0; i < WORD_LIMBS; ++i) {
    const uint32_t v = w[i];
    out[4 * i] = (uint8_t)(v & 0xff);
    out[4 * i + 1] = (uint8_t)((v >> 8) & 0xff);
    out[4 * i + 2] = (uint8_t)((v >> 16) & 0xff);
    out[4 * i + 3] = (uint8_t)((v >> 24) & 0xff);
  }
}
inline void WordToBytes(const WordLimbs& w, uint8_t* out) {
  WordToBytes(w.data(), out);
}
inline std::array<uint8_t, WORD_BYTES> WordToBytes(const WordLimbs& w) {
  std::array<uint8_t, WORD_BYTES> b{};
  WordToBytes(w.data(), b.data());
  return b;
}

// Not the same encoding as WordToBytes: gethistoryproof renders Words big-endian per limb,
// while getmembershipproof renders them little-endian.
// Writes 12 limbs as 48 bytes, each limb big-endian (MSB first), for cross-tool hex output.
inline void WordToBytesBE(const uint32_t* w, uint8_t* out) {
  for (int i = 0; i < WORD_LIMBS; ++i) {
    const uint32_t v = w[i];
    out[4 * i] = (uint8_t)((v >> 24) & 0xff);
    out[4 * i + 1] = (uint8_t)((v >> 16) & 0xff);
    out[4 * i + 2] = (uint8_t)((v >> 8) & 0xff);
    out[4 * i + 3] = (uint8_t)(v & 0xff);
  }
}
inline void WordToBytesBE(const WordLimbs& w, uint8_t* out) {
  WordToBytesBE(w.data(), out);
}
inline std::array<uint8_t, WORD_BYTES> WordToBytesBE(const WordLimbs& w) {
  std::array<uint8_t, WORD_BYTES> b{};
  WordToBytesBE(w.data(), b.data());
  return b;
}

}
