// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Native XMSS-root signature verification (consensus hot path).
// Thin C++ wrapper over the vendored byte-identical verifier (xmss_w24.hpp, specie_xmss), behind
// the scheme-neutral seam in sig_scheme.h.
// A coin's owner is an XMSS root over 2^16 one-time WOTS leaves; each spend uses a different leaf.
// Verification chains each sigma to the leaf, then folds the auth path to the root and requires
// it to equal owner. The 7192-byte wire blob is sigma[133] x 48 B, kp_seed[5] x 4 B,
// auth[16] x 48 B, leaf_index u32 LE, kp_tree[4] x 4 B.
// Parsing is strict: exact length, canonical Words, and leaf_index < 2^16 so the encoding is
// injective. Malformed input gives false (Reject::BadSignature). owner and seed are 48-byte Words.
#pragma once

#include <cstddef>
#include <cstdint>

namespace specie::ledger {

// Returns true iff the 7192-byte signature over seed folds to the root owner; false if malformed.
bool VerifyXmssSig(const uint8_t* owner, const uint8_t* seed, const uint8_t* sig, std::size_t sig_len);

}
