// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Owner-root type shared by the keychain, coins, addresses and signer.
//
// An owner is an address's XMSS root over 2^16 one-time WOTS+ leaves. Each leaf public key is a
// compression hash of the chain ends. The root is one 48-byte Word (12 KoalaBear limbs).

#ifndef SPECIE_WALLET_OWNER_H
#define SPECIE_WALLET_OWNER_H

#include <array>
#include <cstdint>

namespace specie::wallet {

// The 48-byte XMSS root that identifies an address owner.
using OwnerRoot = std::array<uint8_t, 48>;

}

#endif
