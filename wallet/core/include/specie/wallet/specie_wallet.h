// Specie wallet crypto C ABI.
// The signer, keygen and hash surface the wallet builds against: a mock backend for standalone
// unit tests, and the native C++ shim in the real build. The wallet computes commitments and signs
// over this ABI.
// Every Word is 48 bytes = 12 limbs, each a canonical little-endian u32. Return codes: >=1 ok,
// 0 invalid, <0 error. A signature is the XMSS-root wire: WOTS leaf (6404) || auth[16] ||
// leaf_index || kp_tree = 7192 bytes (spec def:sig, rulesVersion 1).
#pragma once
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

// Hashes two 48-byte Words into one (Poseidon2 over KoalaBear).
int32_t specie_hash_h2(const uint8_t x[48], const uint8_t y[48], uint8_t out[48]);

// Computes the coin commitment h2(h2(amount_word(a), owner), salt); amount at most 2^32-1.
int32_t specie_commit(uint64_t amount, const uint8_t owner[48], const uint8_t salt[48], uint8_t out[48]);

// Previews the bridge-lock mint commitment; the node derives it from the signed opening.
int32_t specie_mint_commitment(const uint8_t chain_id[48],
                               uint32_t mint_selector,
                               const uint8_t dest[48],
                               const uint8_t nonce[48],
                               uint8_t out[48]);

// Derives a 48-byte address seed from a BIP39 seed and path (account, change, index).
int32_t specie_derive_seed(const uint8_t bip39_seed[64],
                           uint32_t account,
                           uint32_t change,
                           uint32_t address_index,
                           uint8_t out_seed[48]);

// Verifies an XMSS-root signature over msg against the owner Word.
int32_t specie_sig_verify(const uint8_t owner[48], const uint8_t msg[48], const uint8_t* sig, size_t sig_len);

// spec: def:sig
// Derives the owner Word (XMSS root) from a 48-byte address seed.
int32_t specie_sig_keygen(const uint8_t seed[48], uint8_t out_owner[48]);
// Stateless signing at leaf 0; safe for one spend per address (out_sig NULL sizes it).
int32_t specie_sig_sign(const uint8_t seed[48], const uint8_t msg[48], uint8_t* out_sig, size_t* out_sig_len);
// Wallet-side self-test verification of a signature.
int32_t specie_wots_verify(const uint8_t owner[48], const uint8_t msg[48], const uint8_t* sig, size_t sig_len);

// Creates a stateful signer handle whose leaf cursor advances on every signature.
int32_t specie_xmss_keygen(const uint8_t seed[48], uint8_t out_owner[48], void** out_handle);
// Persist specie_xmss_state_save output BEFORE releasing the signature; otherwise a crash
// lets the same leaf sign a second message, which forfeits every coin at the address.
// Signs msg at the handle's next leaf and advances the cursor.
int32_t specie_xmss_sign(void* handle, const uint8_t msg[48], uint8_t* out_sig, size_t* out_sig_len);
// Returns the next leaf index to be consumed, or a negative error.
int64_t specie_xmss_cursor(const void* handle);
// Advances the cursor forward only, never backward.
int32_t specie_xmss_skip_to(void* handle, uint64_t leaf);
// Marks every leaf consumed without signing. Repeating exhaustion is safe.
int32_t specie_xmss_exhaust(void* handle);
// Serializes the handle state, including the cursor, for durable storage.
int32_t specie_xmss_state_save(const void* handle, uint8_t* out, size_t* out_len);
// Restores a handle from saved state.
int32_t specie_xmss_state_load(const uint8_t* bytes, size_t len, void** out_handle);
// Writes the tree root, which is the address.
int32_t specie_xmss_root(const void* handle, uint8_t out_owner[48]);
// Releases a signer handle.
void specie_xmss_free(void* handle);
uint32_t specie_xmss_sig_bytes(void);
uint32_t specie_xmss_height(void);

// Returns 1 if the commitment is live in the engine state tree, 0 if absent, <0 on error.
int32_t specie_engine_lookup(const uint8_t commitment[48]);

#ifdef __cplusplus
}
#endif
