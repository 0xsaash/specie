// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// wallet_mac: the one wallet-level keyed MAC, plus a seed-keyed AEAD for secret bodies.
// Every safety-critical wallet file (keys/highwater, keys/tree*, bindings.dat, used.dat) is protected
// by this single primitive, so file writers cannot drift apart and weaken the guarantee.
//
//   mac_key = sha256("SPCHWMAC" || seed_for(Path{0,0,0}))   (32 B)
//   MAC     = crypto_auth(message, mac_key)                  (32 B, HMAC-SHA512-256)
//
// The MAC covers the whole message (magic || fingerprint || payload). It stops forgery and binds a
// file to its seed; it does not stop rollback, which the chain floor and freshness gate handle.
// Only a hash of seed_for(0,0,0) is ever persisted; mac_key is a distinct domain and not derivable.

#ifndef SPECIE_WALLET_WALLET_MAC_H
#define SPECIE_WALLET_WALLET_MAC_H

#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <vector>

#include "specie/wallet/signer.h"

namespace specie::wallet {

struct Path;

constexpr size_t WALLET_MAC_LEN = 32;

// Derives the wallet MAC key from the seed's reference path (0,0,0).
std::array<uint8_t, 32> wallet_mac_key(const std::function<Seed(const Path&)>& seed_for);

// Appends a MAC over the current contents of body, in place.
void wallet_mac_append(std::vector<uint8_t>& body, const std::function<Seed(const Path&)>& seed_for);

// Verifies and strips the trailing MAC; on failure body is untouched, caller fails closed.
bool wallet_mac_verify_strip(std::vector<uint8_t>& body, const std::function<Seed(const Path&)>& seed_for);

// Sealed layout is nonce(24) || ciphertext+tag. The aad must match on open; it stops swapping
// one tree file's body for another's.
// Seals secret bytes (XChaCha20-Poly1305, seed-derived key), binding them to the optional aad.
std::vector<uint8_t> wallet_seal(const std::vector<uint8_t>& plaintext,
                                 const std::function<Seed(const Path&)>& seed_for,
                                 const std::vector<uint8_t>& aad = {});

// Opens a sealed blob; nullopt on tamper, wrong seed or aad, or cleartext input.
std::optional<std::vector<uint8_t>> wallet_open(const std::vector<uint8_t>& sealed,
                                                const std::function<Seed(const Path&)>& seed_for,
                                                const std::vector<uint8_t>& aad = {});

}

#endif
