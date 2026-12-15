// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// fold_vk: the embedded fold verifier key (VK) for rule:aggproof, plus its startup digest self-check.
// The VK is a pinned consensus constant generated into fold_vk.gen.h from the mainnet conformance
// files and carried in the binary. The node must confirm at startup that the embedded bytes hash to
// the pinned digest. A mismatch is a build error, not a block reject; init.cpp refuses to start on a
// failed check whenever a VK would be consumed (-aggproof or -prove), because a drifted build would
// reject every valid aggregate and look like a consensus failure.
#ifndef SPECIE_CONSENSUS_FOLD_VK_HPP
#define SPECIE_CONSENSUS_FOLD_VK_HPP

#include "consensus/fold/fold_vk.gen.h"

#include <crypto/sha256.h>

#include <array>
#include <cstdint>
#include <span>
#include <string>

namespace specie::consensus::fold {

// Mainnet coinbase-maturity ring depth (128 slots).
inline constexpr uint32_t RING_DEPTH_MAINNET = 7;
// Regtest ring depth (8 slots). The depth is baked into the VK, so each network pins its own.
inline constexpr uint32_t RING_DEPTH_REGTEST = 3;

// Returns the lowercase hex SHA-256 of an embedded VK's bytes.
inline std::string FoldVkDigestHex(const uint8_t* vk, std::size_t len) {
  std::array<uint8_t, 32> h{};
  CSHA256().Write(vk, len).Finalize(h.data());
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(64);
  for (uint8_t b : h) {
    s.push_back(k[b >> 4]);
    s.push_back(k[b & 0x0f]);
  }
  return s;
}

// True iff every embedded VK matches its pinned digest; false means a build error.
inline bool CheckFoldVkDigest() {
  if (FoldVkDigestHex(FOLD_VK, FOLD_VK_LEN) != FOLD_VK_SHA256)
    return false;
  if (FOLD_VK_REGTEST_LEN > 0 && FoldVkDigestHex(FOLD_VK_REGTEST, FOLD_VK_REGTEST_LEN) != FOLD_VK_REGTEST_SHA256)
    return false;
  return true;
}

// Returns the VK pinned for (rulesVersion, ring depth), or an empty span if none is pinned.
inline std::span<const uint8_t> FoldVkFor(uint32_t rules_version, uint32_t ring_depth) {
  // The VK is keyed by both rulesVersion (a rule change is a circuit change) and ring depth.
  if (rules_version != 1)
    return {};
  if (ring_depth == RING_DEPTH_MAINNET)
    return std::span<const uint8_t>(FOLD_VK, FOLD_VK_LEN);
  if (ring_depth == RING_DEPTH_REGTEST && FOLD_VK_REGTEST_LEN > 0)
    return std::span<const uint8_t>(FOLD_VK_REGTEST, FOLD_VK_REGTEST_LEN);
  return {};
}

}

#endif
