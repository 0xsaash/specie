// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// C ABI helper for BRIDGE_LOCK (transaction version 2), implemented in C++ over the vendored
// Poseidon2.
// The node never computes mint_commitment (a v2 transaction carries it opaquely); this entry point
// lets
// the wallet derive the destination pairing through the same fold consensus uses.
//
// Every Word is 48 bytes: 12 KoalaBear limbs, each a canonical u32 in little-endian (width-24).
#ifndef SPECIE_CHAINSTATE_BRIDGE_ABI_H
#define SPECIE_CHAINSTATE_BRIDGE_ABI_H

#include <cstdint>

extern "C" {

// mint_commitment = h2(h2(token_word, dest), nonce); token_word folds the selector and chain_id.
// mint_selector must be below the field prime; a larger value aborts, so callers range-check.
// Computes the bridge mint commitment; returns 1 on success, -1 on a null pointer.
int32_t specie_mint_commitment(const uint8_t* chain_id48,
                               uint32_t mint_selector,
                               const uint8_t* dest48,
                               const uint8_t* nonce48,
                               uint8_t* out48);
}

#endif
