// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Native XMSS-root signature verification.
// Requires the exact 7192-byte wire blob, parses it strictly with the vendored specie_xmss codec,
// and checks it against the coin's owner (the tree root) using verify_wire over the message digits
// derived from the seed.

#include "xmss_verify.h"

#include <consensus/xmss_w24.hpp>
#include <consensus/wots.hpp>

#include <vector>

#include <ledger/word_codec.h>

namespace specie::ledger {

namespace {

inline specie_wots::W12 W12FromBytes(const uint8_t* p) {
  return specie::ledger::WordFromBytes(p);
}

constexpr std::size_t kXmssSigBytes = specie_xmss::XMSS_SIG_BYTES;
static_assert(kXmssSigBytes == 7192, "XMSS wire blob is 7192 bytes (export_version 46, seam 2, width-24)");

}

// Returns true iff sig is a well-formed XMSS signature over seed whose root equals owner.
bool VerifyXmssSig(const uint8_t* owner, const uint8_t* seed, const uint8_t* sig, std::size_t sig_len) {
  if (owner == nullptr || seed == nullptr || sig == nullptr)
    return false;
  if (sig_len != kXmssSigBytes)
    return false;

  specie_xmss::WireSignature s;
  if (!specie_xmss::deserialize(std::vector<uint8_t>(sig, sig + sig_len), s))
    return false;

  const auto digits = specie_wots::message_digits(W12FromBytes(seed));
  // owner is the tree root, not the leaf: specie_wots::verify alone would check only the leaf.
  return specie_xmss::verify_wire(W12FromBytes(owner), s, digits);
}

}
