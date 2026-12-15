// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implements the proof-of-work hash declared in blake3_pow.hpp.
// PowWords builds the canonical limb stream from the header and rejects non-canonical roots.
// PowDigest folds it with width-24 Poseidon2; PowHash feeds the raw header prefix plus the
// digest into an outer Blake3 to produce the PoW value and block id.

#include "chainstate/blake3_pow.hpp"

#include "consensus/consensus_constants.h"
#include "poseidon2_w24.hpp"

#include <ledger/word_codec.h>

#include <blake3.h>

#include <cstring>

namespace specie {
namespace crypto {

namespace {
constexpr uint32_t kFieldPrime = 0x7F000001u;
}

std::optional<std::array<uint32_t, POW_SLOTS>> PowWords(const CBlockHeader& b) {
  std::array<uint32_t, POW_SLOTS> v{};
  size_t n = 0;
  auto u16s = [&](uint64_t x, int limbs) {
    for (int k = 0; k < limbs; ++k)
      v[n++] = (x >> (16 * k)) & 0xFFFF;
  };
  auto bytes16 = [&](const uint256& d) {
    const uint8_t* p = d.begin();
    for (int i = 0; i < 16; ++i)
      v[n++] = p[2 * i] | (uint32_t(p[2 * i + 1]) << 8);
  };
  auto root = [&](const uint384& r) -> bool {
    const specie::ledger::WordLimbs limbs = specie::ledger::WordFromBytes(r.begin());
    for (int g = 0; g < specie::ledger::WORD_LIMBS; ++g) {
      if (limbs[g] >= kFieldPrime)
        return false;
      v[n++] = limbs[g];
    }
    return true;
  };

  v[0] = static_cast<uint32_t>(specie::consensus::POW_DOM);
  n = 1;
  u16s(static_cast<uint32_t>(b.nVersion), 2);
  bytes16(b.hashPrevBlock);
  bytes16(b.payloadRoot);
  u16s(b.nTime, 2);
  u16s(b.nBits, 2);
  u16s(b.nNonce, 2);
  if (!root(b.stateRoot))
    return std::nullopt;
  u16s(b.rulesVersion, 2);
  u16s(b.extraNonce, 4);
  if (!root(b.ringRoot))
    return std::nullopt;
  if (!root(b.executionRoot))
    return std::nullopt;
  if (!root(b.bridgeRoot))
    return std::nullopt;
  u16s(b.baseFee, 4);
  return v;
}

std::optional<std::array<uint32_t, 12>> PowDigest(const CBlockHeader& b) {
  const auto w = PowWords(b);
  if (!w)
    return std::nullopt;
  std::array<uint32_t, 12> acc{};
  std::copy(w->begin(), w->begin() + 12, acc.begin());
  for (int k = 1; k < static_cast<int>(specie::consensus::POW_WORDS); ++k) {
    std::array<uint32_t, 12> next{};
    specie_core::hash_two_n12(acc.data(), w->data() + 12 * k, next.data());
    acc = next;
  }
  return acc;
}

std::optional<uint256> PowHash(const CBlockHeader& b) {
  const auto d = PowDigest(b);
  if (!d)
    return std::nullopt;
  // spec: def:powdigest
  uint8_t digest[specie::consensus::POW_DIGEST_BYTES];
  static_assert(specie::consensus::POW_DIGEST_BYTES == specie::ledger::WORD_BYTES);
  specie::ledger::WordToBytes(*d, digest);
  // spec: def:pow
  const auto hdr = b.Serialize();
  const uint32_t dom = specie::consensus::POW_DOM_OUTER;
  const uint8_t dom_be[4] = {(uint8_t)(dom >> 24), (uint8_t)(dom >> 16), (uint8_t)(dom >> 8), (uint8_t)dom};
  const uint32_t len = static_cast<uint32_t>(specie::consensus::PREFIX_BYTES);
  const uint8_t len_le[4] = {(uint8_t)len, (uint8_t)(len >> 8), (uint8_t)(len >> 16), (uint8_t)(len >> 24)};
  uint256 out;
  blake3_hasher h;
  blake3_hasher_init(&h);
  blake3_hasher_update(&h, dom_be, 4);
  blake3_hasher_update(&h, len_le, 4);
  blake3_hasher_update(&h, hdr.data(), specie::consensus::PREFIX_BYTES);
  blake3_hasher_update(&h, digest, sizeof(digest));
  blake3_hasher_finalize(&h, out.begin(), BLAKE3_OUT_LEN);
  static_assert(BLAKE3_OUT_LEN == 32, "Blake3 PoW output must be 32 bytes (uint256)");
  return out;
}

namespace {
constexpr std::size_t kExtraNonceSlot = 55;
constexpr std::size_t kExtraNonceWord = kExtraNonceSlot / 12u;
constexpr std::size_t kExtraNonceOffsetInWord = kExtraNonceSlot % 12u;
static_assert(kExtraNonceWord == 4u, "extraNonce must begin in Word 4");
static_assert(kExtraNonceOffsetInWord + 4u <= 12u, "all 4 extraNonce limbs must lie inside Word 4");
static_assert(specie::consensus::POW_WORDS == 9, "midstate expects 9 PoW words");
}

std::optional<PowExtraNonceMidstate> PrepareExtraNonceMidstate(const CBlockHeader& b) {
  const auto w = PowWords(b);
  if (!w)
    return std::nullopt;

  PowExtraNonceMidstate ms;
  ms.words = *w;

  std::array<uint32_t, 12> acc{};
  std::copy(ms.words.begin(), ms.words.begin() + 12, acc.begin());
  for (std::size_t k = 1; k < kExtraNonceWord; ++k) {
    std::array<uint32_t, 12> next{};
    specie_core::hash_two_n12(acc.data(), ms.words.data() + 12u * k, next.data());
    acc = next;
  }
  ms.acc_after_word3 = acc;

  ms.header_bytes = b.Serialize();
  const uint32_t dom = specie::consensus::POW_DOM_OUTER;
  const uint8_t dom_be[4] = {(uint8_t)(dom >> 24), (uint8_t)(dom >> 16), (uint8_t)(dom >> 8), (uint8_t)dom};
  const uint32_t len = static_cast<uint32_t>(specie::consensus::PREFIX_BYTES);
  const uint8_t len_le[4] = {(uint8_t)len, (uint8_t)(len >> 8), (uint8_t)(len >> 16), (uint8_t)(len >> 24)};
  blake3_hasher_init(&ms.outer_prefix);
  blake3_hasher_update(&ms.outer_prefix, dom_be, 4);
  blake3_hasher_update(&ms.outer_prefix, len_le, 4);
  blake3_hasher_update(&ms.outer_prefix, ms.header_bytes.data(), CBlockHeader::OFF_EXTRA);
  return ms;
}

uint256 HashWithExtraNonce(const PowExtraNonceMidstate& ms, uint64_t extra_nonce) noexcept {
  std::array<uint32_t, 12> word4{};
  std::copy(ms.words.begin() + 12u * kExtraNonceWord, ms.words.begin() + 12u * (kExtraNonceWord + 1u), word4.begin());
  for (std::size_t k = 0; k < 4u; ++k)
    word4[kExtraNonceOffsetInWord + k] = static_cast<uint32_t>((extra_nonce >> (16u * k)) & 0xFFFFu);

  std::array<uint32_t, 12> acc{};
  specie_core::hash_two_n12(ms.acc_after_word3.data(), word4.data(), acc.data());
  for (std::size_t k = kExtraNonceWord + 1u; k < static_cast<std::size_t>(specie::consensus::POW_WORDS); ++k) {
    std::array<uint32_t, 12> next{};
    specie_core::hash_two_n12(acc.data(), ms.words.data() + 12u * k, next.data());
    acc = next;
  }

  uint8_t digest[specie::consensus::POW_DIGEST_BYTES];
  specie::ledger::WordToBytes(acc, digest);

  uint8_t xn_le[8];
  for (int i = 0; i < 8; ++i)
    xn_le[i] = static_cast<uint8_t>((extra_nonce >> (8 * i)) & 0xFFu);

  blake3_hasher h = ms.outer_prefix;
  blake3_hasher_update(&h, xn_le, 8);
  blake3_hasher_update(&h,
                       ms.header_bytes.data() + CBlockHeader::OFF_EXTRA + 8u,
                       CBlockHeader::PREFIX_SIZE - (CBlockHeader::OFF_EXTRA + 8u));
  blake3_hasher_update(&h, digest, sizeof(digest));
  uint256 out;
  blake3_hasher_finalize(&h, out.begin(), BLAKE3_OUT_LEN);
  return out;
}

}
}
