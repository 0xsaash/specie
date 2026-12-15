// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Consensus transaction signature check for the XMSS-root scheme.
// Each owner is the root of a tree over one-time WOTS+ leaves; a signature is the leaf signature plus
// its authentication path. This header is the single call the consensus signature gate makes,
// forwarding to VerifyXmssSig.

#pragma once

#include <cstddef>
#include <cstdint>

#include <ledger/xmss_verify.h>

namespace specie::ledger {

// On-wire signature size: WOTS leaf 6404, auth path 16x48, leaf index u32, kp_tree 4x4.
inline constexpr std::size_t kSigBytes = 7192;

// True iff sig is valid for owner over the 48-byte tx digest; any other length is false.
inline bool VerifyTxSig(const uint8_t* owner, const uint8_t* seed, const uint8_t* sig, std::size_t sig_len) {
  return VerifyXmssSig(owner, seed, sig, sig_len);
}

}
