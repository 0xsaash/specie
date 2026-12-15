// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// pow_c_abi: a small C ABI over the Blake3 proof-of-work hash (blake3_pow.hpp).
// The Python functional tests load the shared build with ctypes to compute block ids and grind valid
// blocks. Their headers are 292 bytes and carry no stored PoW hash, so the tests must stamp a real id
// because every network verifies real proof-of-work.

#include "chainstate/block.hpp"
#include "chainstate/blake3_pow.hpp"

#include <ledger/word_codec.h>

#include <cstdint>
#include <cstring>

extern "C" {

// The id hashes the whole header prefix together with the digest, so a caller needs the
// raw header, not just the digest.
// Writes the 32-byte block id of a 292-byte header; 0 ok, 1 non-canonical, 2 parse error.
int specie_pow_hash(const uint8_t* header292, uint8_t* out32) {
  CBlockHeader h;
  if (!h.Deserialize(header292, CBlockHeader::HEADER_SIZE))
    return 2;
  const auto ph = specie::crypto::PowHash(h);
  if (!ph)
    return 1;
  std::memcpy(out32, ph->begin(), 32);
  return 0;
}

// Writes the 48-byte PoW digest of a 292-byte header; same return codes as specie_pow_hash.
int specie_pow_digest(const uint8_t* header292, uint8_t* out48) {
  CBlockHeader h;
  if (!h.Deserialize(header292, CBlockHeader::HEADER_SIZE))
    return 2;
  const auto d = specie::crypto::PowDigest(h);
  if (!d)
    return 1;
  specie::ledger::WordToBytes(*d, out48);
  return 0;
}
}
