// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Word and canonicalization helpers for the wallet ABI: canonical-limb parsing and the
// KoalaBear byte <-> Word wire encoding. Independent of the signature scheme; mirrors the
// scheme-agnostic core of the Rust wallet key derivation. One-time WOTS is the only scheme.
//
// Secret seed bytes are read by bytes_to_field_word: 12 little-endian u32 limbs, each reduced mod p
// (KoalaBear p = 0x7F000001). Consensus Words use word_from_bytes_checked, which rejects
// non-canonical limbs instead. The reduction is required: hashes of raw and reduced limbs differ
// for any limb >= 2^31, so reading such a limb unreduced would not match the reference.
#pragma once

#include <array>
#include <cstdint>
#include <vector>

#include "poseidon2_w24.hpp"

namespace specie_wallet_abi {

using specie_core::W12;

using specie_core::W12_BYTES;
using specie_core::W12_LIMBS;

static constexpr uint32_t KB_P = 0x7F000001u;

static constexpr uint32_t DOM_SPX_SK = 0x53534b30u;
static constexpr uint32_t DOM_SPX_PRF = 0x53505246u;
static constexpr uint32_t DOM_SPX_PKS = 0x53504b53u;
static constexpr uint32_t DOM_DRV = 0x53445256u;

// Parses 48 bytes as 12 little-endian limbs, reducing each mod p (never fails).
static inline W12 word_from_bytes(const uint8_t* b) {
  W12 w;
  for (size_t i = 0; i < W12_LIMBS; i++)
    w[i] = ((uint32_t)b[4 * i] | ((uint32_t)b[4 * i + 1] << 8) | ((uint32_t)b[4 * i + 2] << 16) |
            ((uint32_t)b[4 * i + 3] << 24)) %
           KB_P;
  return w;
}
// The byte-to-Word map is a bijection only on canonical input; untrusted Words must be checked first.
// True if every 4-byte limb of the 48 bytes is below p.
static inline bool is_canonical_word_bytes(const uint8_t* b) {
  for (size_t i = 0; i < W12_LIMBS; i++) {
    uint32_t limb = (uint32_t)b[4 * i] | ((uint32_t)b[4 * i + 1] << 8) | ((uint32_t)b[4 * i + 2] << 16) |
                    ((uint32_t)b[4 * i + 3] << 24);
    if (limb >= KB_P)
      return false;
  }
  return true;
}
// Parses a consensus Word; returns false and leaves out untouched on a non-canonical limb.
static inline bool word_from_bytes_checked(const uint8_t* b, W12& out) {
  if (!is_canonical_word_bytes(b))
    return false;
  out = word_from_bytes(b);
  return true;
}
// Reads secret seed bytes as 12 limbs each reduced mod p.
static inline W12 bytes_to_field_word(const uint8_t* b) {
  W12 w;
  for (size_t i = 0; i < W12_LIMBS; i++) {
    uint32_t limb = (uint32_t)b[4 * i] | ((uint32_t)b[4 * i + 1] << 8) | ((uint32_t)b[4 * i + 2] << 16) |
                    ((uint32_t)b[4 * i + 3] << 24);
    w[i] = limb % KB_P;
  }
  return w;
}
static inline void word_to_bytes(const W12& w, uint8_t* out) {
  for (size_t i = 0; i < W12_LIMBS; i++) {
    out[4 * i] = (uint8_t)(w[i]);
    out[4 * i + 1] = (uint8_t)(w[i] >> 8);
    out[4 * i + 2] = (uint8_t)(w[i] >> 16);
    out[4 * i + 3] = (uint8_t)(w[i] >> 24);
  }
}
static inline std::array<uint8_t, 48> word_to_bytes(const W12& w) {
  std::array<uint8_t, 48> b;
  word_to_bytes(w, b.data());
  return b;
}

static inline W12 h2(const W12& a, const W12& b) {
  W12 o;
  specie_core::hash_two_n12(a.data(), b.data(), o.data());
  return o;
}
// The domain-tag Word: limb 0 is the tag mod p, all other limbs zero.
static inline W12 dom_word(uint32_t tag) {
  W12 w{};
  w[0] = tag % KB_P;
  return w;
}
}
