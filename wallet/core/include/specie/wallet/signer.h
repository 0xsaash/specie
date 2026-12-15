// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// One-time WOTS+ signing for one identity.
// Each key signs exactly one message: a fresh leaf is used per spend, while the address (XMSS root)
// is reusable. A signature is a pure function of (address seed, message), with no per-key signing
// state and no leaf-index lifecycle.

#ifndef SPECIE_WALLET_SIGNER_H
#define SPECIE_WALLET_SIGNER_H

#include <array>
#include <cstdint>
#include <vector>

namespace specie::wallet {

using Seed = std::array<uint8_t, 48>;
using Msg = std::array<uint8_t, 48>;

// Raw leaf-0 signing is safe only for a single spend per key; reusing addresses needs the
// per-address leaf cursor (XmssTree with BindOnceSigner).
// Signs msg at leaf 0; returns the 7192-byte XMSS-root wire blob, throws on ABI failure.
std::vector<uint8_t> wots_sign(const Seed& seed, const Msg& msg);

}

#endif
