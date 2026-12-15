// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// C ABI for wallet and tooling: Poseidon2 hash, coin commitment, and XMSS-root keygen/sign/verify.
// Used by the wallet, fixture generators and Python tests; see ledger/wallet_abi_shim.cpp.
// Consensus signature verification does not use this header; it goes through the sig_scheme seam.
//
// Every Word is 48 bytes (12 KoalaBear limbs, canonical u32 little-endian). The declarations take
// bare `const uint8_t*`, so the compiler cannot catch a wrongly sized buffer: callers must size to 48.
//
// - specie_hash_h2 / specie_commit: the consensus hash and coin commitment (def:hash).
// - specie_sig_keygen / specie_sig_sign / specie_wots_verify: the signer ABI.
// No consensus rule is evaluated here.

#ifndef SPECIE_CHAINSTATE_WALLET_ABI_H
#define SPECIE_CHAINSTATE_WALLET_ABI_H

#include <cstddef>
#include <cstdint>

extern "C" {

// Return codes: 1 = ok/valid, 0 = invalid, negative = error (null pointer, bad length).
#define SPECIE_SIG_VALID 1
#define SPECIE_SIG_INVALID 0
#define SPECIE_SIG_ERR (-1)

// spec: def:hash
// Hashes two 48-byte Words to one with the consensus Poseidon2 hash; 1 on success, <0 on null.
int32_t specie_hash_h2(const uint8_t* x, const uint8_t* y, uint8_t* out);

// Computes the 48-byte coin commitment h2(h2(amount, owner), salt); 0 if amount > A_MAX.
int32_t specie_commit(uint64_t amount, const uint8_t* owner, const uint8_t* salt, uint8_t* out);

// Derives the 48-byte owner Word (XMSS tree root) from a 48-byte seed.
int32_t specie_sig_keygen(const uint8_t* seed, uint8_t* out_owner);

// Signs a 48-byte message Word; out_sig may be NULL to query the signature size.
int32_t specie_sig_sign(const uint8_t* seed, const uint8_t* msg, uint8_t* out_sig, size_t* out_sig_len);

// Wallet-side self-test verify of a signature; consensus verifies elsewhere.
int32_t specie_wots_verify(const uint8_t* owner, const uint8_t* msg, const uint8_t* sig, size_t sig_len);
}

#endif
