// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// blake3_pow: the proof-of-work hash (spec §6 def:powdigest / def:pow).
// The header prefix [0,292) is decomposed into the canonical limb sequence `pow_words` (domain-tagged
// DOM_POW; scalars and digests as LE 16-bit limbs, the four Word roots as their 12 field limbs).
// It is folded to the 48-byte `pow_digest` by width-24 Poseidon2 permutations (hash_two_n12), then
// hashPow = Blake3( POW_DOM_OUTER(4B BE) || len32(=292, LE) || header[0,292) || pow_digest(48B) ).
// The raw prefix enters the outer Blake3, so collision resistance rests on Blake3.
// hashPow is both the PoW value (checked <= target) and the block identifier; it is keyless.
// A Word-root limb >= the field prime p is non-canonical: the header is invalid and every function
// here returns nullopt for it, which removes id malleability from alternate root encodings.

#pragma once

#include "chainstate/block.hpp"

#include <blake3.h>
#include <uint256.h>

#include <array>
#include <cstdint>
#include <optional>

namespace specie {
namespace crypto {

// Slot count of the PoW limb stream: POW_WORDS twelve-limb Words.
inline constexpr std::size_t POW_SLOTS = static_cast<std::size_t>(specie::consensus::POW_WORDS) * 12u;

// Precomputed Words 0..3 Poseidon2 fold and Blake3 prefix for extraNonce rolling.
struct PowExtraNonceMidstate {
  std::array<uint32_t, POW_SLOTS> words{};
  std::array<uint32_t, 12> acc_after_word3{};
  CBlockHeader::HeaderBytes header_bytes{};
  blake3_hasher outer_prefix{};
};

// Canonical PoW limb sequence of the header, zero padded; nullopt if a Word root is non-canonical.
std::optional<std::array<uint32_t, POW_SLOTS>> PowWords(const CBlockHeader& block);

// The 12-limb pow_digest: left Poseidon2 fold of the PoW limb Words.
std::optional<std::array<uint32_t, 12>> PowDigest(const CBlockHeader& block);

// spec: def:pow
// PoW hash and block id via the Blake3 combiner; nullopt for a non-canonical header.
std::optional<uint256> PowHash(const CBlockHeader& block);

// Prepares an extraNonce-rolling midstate, or returns nullopt if any header root is non-canonical.
std::optional<PowExtraNonceMidstate> PrepareExtraNonceMidstate(const CBlockHeader& block);

// Evaluates PowHash for the midstate header with extraNonce replaced by extra_nonce.
uint256 HashWithExtraNonce(const PowExtraNonceMidstate& ms, uint64_t extra_nonce) noexcept;

}
}
