// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// mock_abi.h: test-only helpers for the mock wallet ABI in mock_abi.cpp.
// Observes mock signer calls and controls the mock engine's live commitments.

#ifndef SPECIE_WALLET_MOCK_ABI_H
#define SPECIE_WALLET_MOCK_ABI_H

#include <cstdint>

namespace specie::wallet::mock {

// Counts calls to the stateful signing ABI.
uint64_t xmss_sign_calls();
// Marks a commitment as live in the mock engine.
void engine_insert(const uint8_t commitment[48]);
// Empties the mock engine's live-commitment set.
void engine_clear();

}

#endif
