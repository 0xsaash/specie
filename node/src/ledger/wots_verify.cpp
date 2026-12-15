// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Native verification of one WOTS+ one-time leaf signature.
// Checks the exact 6404-byte wire blob (sigma[133] x 48 B, then kp_seed[5] x 4 B), deserializes it
// with the vendored verifier, and recomputes the owner from the message digits of the seed.
// There is no tree or auth path here: the address is the compression of the leaf public key.

#include "wots_verify.h"

#include <consensus/wots.hpp>

#include <vector>

#include <ledger/word_codec.h>

namespace specie::ledger {

namespace {

inline specie_wots::W12 W12FromBytes(const uint8_t* p) {
  return specie::ledger::WordFromBytes(p);
}

constexpr std::size_t kWotsSigBytes = (std::size_t)specie_wots::CHAINS * 48 + (std::size_t)specie_wots::KP * 4;
static_assert(kWotsSigBytes == 6404, "one-time WOTS+ wire blob is 6404 bytes (spec v1.0 rulesVersion 1, width-24)");

}

// Returns true iff sig is a well-formed WOTS+ leaf signature over seed that recomputes owner.
bool VerifyWotsSig(const uint8_t* owner, const uint8_t* seed, const uint8_t* sig, std::size_t sig_len) {
  if (owner == nullptr || seed == nullptr || sig == nullptr)
    return false;
  if (sig_len != kWotsSigBytes)
    return false;

  specie_wots::Signature s;
  if (!specie_wots::deserialize(std::vector<uint8_t>(sig, sig + sig_len), s))
    return false;

  const auto digits = specie_wots::message_digits(W12FromBytes(seed));
  return specie_wots::verify(W12FromBytes(owner), s, digits);
}

}
