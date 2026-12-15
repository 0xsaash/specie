// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Native one-time WOTS+ leaf verification.
// Thin C++ wrapper over the vendored byte-identical verifier (wots.hpp, specie_wots).
// This is the leaf primitive, not the active consensus verifier: the consensus scheme is XMSS-root
// (VerifyXmssSig, sig_scheme.h), where an owner is a root over 2^16 such leaves.
// The leaf wire blob is sigma[133] x 48 B (per-limb LE) then kp_seed[5] x 4 B LE, 6404 bytes in all,
// the prefix of the 7192-byte XMSS wire. Any other length is malformed and gives false
// (Reject::BadSignature). owner and seed are 48-byte Words read with WordFromBytes, so a shorter
// buffer is read out of bounds.
#pragma once

#include <cstddef>
#include <cstdint>

namespace specie::ledger {

// Returns true iff the 6404-byte leaf signature over seed recomputes owner; false if malformed.
bool VerifyWotsSig(const uint8_t* owner, const uint8_t* seed, const uint8_t* sig, std::size_t sig_len);

}
