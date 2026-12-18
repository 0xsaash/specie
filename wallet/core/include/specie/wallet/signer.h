// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Types and verification shared by the stateful wallet signer.

#ifndef SPECIE_WALLET_SIGNER_H
#define SPECIE_WALLET_SIGNER_H

#include "specie/wallet/owner.h"
#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace specie::wallet {

using Seed = std::array<uint8_t, 48>;
using Msg = std::array<uint8_t, 48>;

// Checks the complete XMSS wire against its expected address, message, and leaf.
void verify_signed_leaf(const OwnerRoot& owner,
                        const Msg& msg,
                        uint64_t leaf,
                        const std::vector<uint8_t>& sig,
                        size_t reported_size);

}

#endif
