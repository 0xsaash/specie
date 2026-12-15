// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Derivation of per-leaf secrets (output salt, bridge nonce, recipient salt) from a seed.
// Each value is a chain of h2 hashes over canonical KoalaBear field words, domain-separated by tag
// and keyed by the leaf index. Results are returned as canonical words in little-endian-per-limb
// byte order, the form the node accepts on the wire; conformance vectors store the same word
// big-endian per limb, so a known-answer check reverses each 4-byte limb first.

#include "specie/wallet/kdf_derive.h"

#include <cstddef>
#include <stdexcept>

#include "specie/wallet/abi.h"
#include "specie/wallet/specie_wallet.h"

namespace specie::wallet {
namespace {

constexpr uint32_t KB_P = 0x7f000001u;

Hash field_word(const uint8_t* b, size_t n) {
  Hash w{};
  for (size_t i = 0; i < n / 4; i++) {
    uint32_t v = uint32_t(b[4 * i]) | (uint32_t(b[4 * i + 1]) << 8) | (uint32_t(b[4 * i + 2]) << 16) |
                 (uint32_t(b[4 * i + 3]) << 24);
    v %= KB_P;
    for (int k = 0; k < 4; k++)
      w[4 * i + k] = uint8_t(v >> (8 * k));
  }
  return w;
}

Hash dom_word(uint32_t tag) {
  Hash d{};
  for (int k = 0; k < 4; k++)
    d[k] = uint8_t(tag >> (8 * k));
  return d;
}

Hash idx_word(uint32_t a, uint32_t b) {
  Hash d{};
  for (int k = 0; k < 4; k++)
    d[k] = uint8_t(a >> (8 * k));
  for (int k = 0; k < 4; k++)
    d[4 + k] = uint8_t(b >> (8 * k));
  return d;
}

Hash h2_le(const Hash& x, const Hash& y) {
  Hash out{};
  if (specie_hash_h2(x.data(), y.data(), out.data()) != SPECIE_SIG_VALID)
    throw std::runtime_error("kdf_derive: h2 failed");
  return out;
}

}

// Derives the output salt for a leaf from the seed.
Hash derive_output_salt(const Seed& s, uint32_t leaf) {
  return h2_le(h2_le(field_word(s.data(), 48), dom_word(DOM_SALT)), dom_word(leaf));
}

// Derives the bridge-lock nonce for a leaf from the seed.
Hash derive_bridge_nonce(const Seed& s, uint32_t leaf) {
  return h2_le(h2_le(field_word(s.data(), 48), dom_word(DOM_BNCE)), dom_word(leaf));
}

// Derives the salt for a recipient output from the leaf-0 seed, leaf and output index.
Hash derive_recipient_salt(const Seed& s0, uint32_t leaf_0, uint32_t output_index) {
  return h2_le(h2_le(field_word(s0.data(), 48), dom_word(DOM_RSALT)), idx_word(output_index, leaf_0));
}

}
