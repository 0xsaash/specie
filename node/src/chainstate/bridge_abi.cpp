// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of bridge_abi.h: the C ABI for the bridge mint commitment.
// It converts the wallet's 48-byte per-limb little-endian Words to the 12 x u32 limb form and
// delegates
// to the vendored specie_core::mint_commitment_12 (width-24 Poseidon2). No consensus rule lives here;
// the fold is the canonical one and is byte-identical to the prover's.

#include "bridge_abi.h"

#include <consensus/poseidon2_w24.hpp>
#include <ledger/word_codec.h>

namespace {
inline void BytesToLimbs(const uint8_t* p, uint32_t* w) {
  specie::ledger::WordFromBytes(p, w);
}
inline void LimbsToBytes(const uint32_t* w, uint8_t* p) {
  specie::ledger::WordToBytes(w, p);
}
}

extern "C" __attribute__((weak)) int32_t specie_mint_commitment(const uint8_t* chain_id48,
                                                                uint32_t mint_selector,
                                                                const uint8_t* dest48,
                                                                const uint8_t* nonce48,
                                                                uint8_t* out48) {
  if (!chain_id48 || !dest48 || !nonce48 || !out48)
    return -1;
  uint32_t ci[12], dest[12], nonce[12], out[12];
  BytesToLimbs(chain_id48, ci);
  BytesToLimbs(dest48, dest);
  BytesToLimbs(nonce48, nonce);
  specie_core::mint_commitment_12(ci, mint_selector, dest, nonce, out);
  LimbsToBytes(out, out48);
  return 1;
}
