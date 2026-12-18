// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// C ABI helper for BRIDGE_LOCK (transaction version 2), deriving the mint commitment from the
// lock's signed opening (spec: def:mintcommit) via width-24 Poseidon2.
//
// Every Word is 48 bytes: 12 KoalaBear limbs, each a canonical u32 < P in little-endian.
#ifndef SPECIE_CHAINSTATE_BRIDGE_ABI_H
#define SPECIE_CHAINSTATE_BRIDGE_ABI_H

#include <cstdint>

extern "C" {

// mint_commitment = h2(h2(token_word, dest), nonce); token_word folds the selector and chain_id.
// Returns 1 on success, or -1 on a null pointer, mint_selector >= P, or any non-canonical limb.
int32_t specie_mint_commitment(const uint8_t* chain_id48,
                               uint32_t mint_selector,
                               const uint8_t* dest48,
                               const uint8_t* nonce48,
                               uint8_t* out48);
}

#endif
