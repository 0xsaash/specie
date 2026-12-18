// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Native C++ implementation of the Specie wallet crypto C ABI (specie/wallet/specie_wallet.h).
// It is the signer used by the wallet, fixture generators and Python functional tests.
// No crypto is implemented here: each function delegates to a vendored, byte-identical port
// (Poseidon2 hash/commit, the wallet seed KDF, XMSS keygen/sign, WOTS+ verify).
// Production scheme is XMSS-root at width 24: the owner is the root over 2^H one-time WOTS+ leaves.
// Words are 48 bytes (12 limbs), seeds are 48 bytes, and a wire signature is 7192 bytes.
// Consensus verification is VerifyTxSig in ledger/sig_scheme.h, not this file.
// Return codes: 1 ok, 0 invalid request, negative error.

#include "specie/wallet/specie_wallet.h"
#include "ledger/sig_scheme.h"
#include <consensus/poseidon2_w24.hpp>
#include <consensus/wallet_abi.hpp>
#include <consensus/wots.hpp>
#include <consensus/wots_wallet.hpp>
#include <consensus/xmss_w24.hpp>

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <vector>

#include <ledger/word_codec.h>

namespace {
inline void secure_zero(void* p, size_t n) {
  volatile unsigned char* v = static_cast<volatile unsigned char*>(p);
  while (n--)
    *v++ = 0;
}
}

namespace {
constexpr int32_t RC_OK = 1, RC_INVALID = 0, RC_ERR = -1;

inline bool RdCanonicalWord(const uint8_t* p, uint32_t* w) {
  specie::ledger::WordFromBytes(p, w);
  for (int i = 0; i < 12; ++i)
    if (w[i] >= specie_core::KB::P)
      return false;
  return true;
}
inline void WrWord(const uint32_t* w, uint8_t* p) {
  specie::ledger::WordToBytes(w, p);
}
inline std::array<uint8_t, 48> Seed48(const uint8_t* p) {
  std::array<uint8_t, 48> s{};
  std::memcpy(s.data(), p, 48);
  return s;
}
}

extern "C" {

// Build-introspection hook, not part of the wallet ABI; always returns 1.
int32_t specie_signer_glue_ready(void) {
  return 1;
}

// These twins are weak: the prover library exports the same symbols, and its strong
// definitions win in targets that link both.
__attribute__((weak)) int32_t specie_hash_h2(const uint8_t x[48], const uint8_t y[48], uint8_t out[48]) {
  if (!x || !y || !out)
    return RC_ERR;
  uint32_t a[12], b[12], o[12];
  if (!RdCanonicalWord(x, a) || !RdCanonicalWord(y, b))
    return RC_ERR;
  specie_core::hash_two_n12(a, b, o);
  WrWord(o, out);
  return RC_OK;
}

__attribute__((weak)) int32_t specie_commit(uint64_t amount,
                                            const uint8_t owner[48],
                                            const uint8_t salt[48],
                                            uint8_t out[48]) {
  if (!owner || !salt || !out)
    return RC_ERR;
  if (amount > specie_core::A_MAX)
    return RC_INVALID;
  uint32_t ow[12], sa[12], o[12];
  if (!RdCanonicalWord(owner, ow) || !RdCanonicalWord(salt, sa))
    return RC_ERR;
  specie_core::commitment_12(amount, ow, sa, o);
  WrWord(o, out);
  return RC_OK;
}

__attribute__((weak)) int32_t specie_mint_commitment(const uint8_t chain_id[48],
                                                     uint32_t mint_selector,
                                                     const uint8_t dest[48],
                                                     const uint8_t nonce[48],
                                                     uint8_t out[48]) {
  if (!chain_id || !dest || !nonce || !out)
    return RC_ERR;
  if (mint_selector >= specie_core::KB::P)
    return RC_ERR;
  uint32_t ci[12], de[12], no[12], o[12];
  if (!RdCanonicalWord(chain_id, ci) || !RdCanonicalWord(dest, de) || !RdCanonicalWord(nonce, no))
    return RC_ERR;
  specie_core::mint_commitment_12(ci, mint_selector, de, no, o);
  WrWord(o, out);
  return RC_OK;
}

// Derives the 48-byte per-address seed from a BIP39 seed and account/change/index.
int32_t specie_derive_seed(const uint8_t bip39_seed[64],
                           uint32_t account,
                           uint32_t change,
                           uint32_t address_index,
                           uint8_t out_seed[48]) {
  if (!bip39_seed || !out_seed)
    return RC_ERR;
  std::array<uint8_t, 64> b{};
  std::memcpy(b.data(), bip39_seed, 64);
  struct WipeB {
    std::array<uint8_t, 64>& b;
    ~WipeB() { secure_zero(b.data(), b.size()); }
  } _wb{b};
  const std::array<uint8_t, 48> s = specie_wots::wallet::derive_address_seed(b, account, change, address_index);
  std::memcpy(out_seed, s.data(), s.size());
  return RC_OK;
}

__attribute__((weak)) int32_t specie_sig_verify(const uint8_t owner[48],
                                                const uint8_t msg[48],
                                                const uint8_t* sig,
                                                size_t sig_len) {
  if (!owner || !msg || !sig)
    return RC_ERR;
  uint32_t msg_w[12];
  if (!RdCanonicalWord(msg, msg_w))
    return RC_ERR;
  return specie::ledger::VerifyTxSig(owner, msg, sig, sig_len) ? RC_OK : RC_INVALID;
}

// Builds the XMSS tree from an address seed and writes its root as the 48-byte owner.
int32_t specie_sig_keygen(const uint8_t seed[48], uint8_t out_owner[48]) {
  if (!seed || !out_owner)
    return RC_ERR;
  specie_wots::W12 sk_seed;
  specie_xmss::KpSeed kp_tree;
  struct WipeSK {
    specie_wots::W12& s;
    specie_xmss::KpSeed& k;
    ~WipeSK() {
      secure_zero(&s, sizeof s);
      secure_zero(&k, sizeof k);
    }
  } _wsk{sk_seed, kp_tree};
  specie_wots::wallet::expand_seed_xmss(Seed48(seed), sk_seed, kp_tree);
  const specie_wots::W12 root = specie_xmss::keygen(specie_xmss::H, sk_seed, kp_tree).second;
  specie_wallet_abi::word_to_bytes(root, out_owner);
  return RC_OK;
}

// Stateless sign of msg under leaf 0; out_sig NULL queries the 7192-byte size.
int32_t specie_sig_sign(const uint8_t seed[48], const uint8_t msg[48], uint8_t* out_sig, size_t* out_sig_len) {
  if (!seed || !msg || !out_sig_len)
    return RC_ERR;
  constexpr size_t need = specie_xmss::XMSS_SIG_BYTES;
  if (out_sig == nullptr) {
    *out_sig_len = need;
    return RC_OK;
  }
  if (*out_sig_len < need) {
    *out_sig_len = need;
    return RC_ERR;
  }
  specie_wots::W12 sk_seed;
  specie_xmss::KpSeed kp_tree;
  struct WipeSK {
    specie_wots::W12& s;
    specie_xmss::KpSeed& k;
    ~WipeSK() {
      secure_zero(&s, sizeof s);
      secure_zero(&k, sizeof k);
    }
  } _wsk{sk_seed, kp_tree};
  specie_wots::wallet::expand_seed_xmss(Seed48(seed), sk_seed, kp_tree);
  const specie_xmss::WireSignature ws =
      specie_xmss::sign_wire(sk_seed, kp_tree, 0, specie_wallet_abi::word_from_bytes(msg));
  const std::vector<uint8_t> sig = specie_xmss::serialize(ws);
  std::memcpy(out_sig, sig.data(), sig.size());
  *out_sig_len = sig.size();
  return RC_OK;
}

namespace {
constexpr int kBdsK = 2;
}

// Builds a stateful signer at leaf 0, writing the owner root and an opaque handle.
int32_t specie_xmss_keygen(const uint8_t seed[48], uint8_t out_owner[48], void** out_handle) {
  if (!seed || !out_owner || !out_handle)
    return RC_ERR;
  specie_wots::W12 sk_seed;
  specie_xmss::KpSeed kp_tree;
  struct WipeSK {
    specie_wots::W12& s;
    specie_xmss::KpSeed& k;
    ~WipeSK() {
      secure_zero(&s, sizeof s);
      secure_zero(&k, sizeof k);
    }
  } _wsk{sk_seed, kp_tree};
  specie_wots::wallet::expand_seed_xmss(Seed48(seed), sk_seed, kp_tree);
  auto* bds = new (std::nothrow) specie_xmss::Bds(specie_xmss::H, kBdsK, sk_seed, kp_tree);
  if (!bds)
    return RC_ERR;
  specie_wallet_abi::word_to_bytes(bds->root, out_owner);
  *out_handle = bds;
  return RC_OK;
}

// The leaf cursor lives in the handle; there is no sign-at-leaf entry point because leaf reuse
// forfeits every coin at the address. Callers must persist state before releasing each signature.
// Signs msg with the handle's current leaf and advances the cursor; errors when exhausted.
int32_t specie_xmss_sign(void* handle, const uint8_t msg[48], uint8_t* out_sig, size_t* out_sig_len) {
  if (!msg || !out_sig_len)
    return RC_ERR;
  constexpr size_t need = specie_xmss::XMSS_SIG_BYTES;
  if (out_sig == nullptr) {
    *out_sig_len = need;
    return RC_OK;
  }
  if (!handle)
    return RC_ERR;
  if (*out_sig_len < need) {
    *out_sig_len = need;
    return RC_ERR;
  }
  auto* bds = static_cast<specie_xmss::Bds*>(handle);
  if (bds->h != (int)specie_xmss::H)
    return RC_ERR;
  if (bds->leaf_idx >= ((uint64_t)1 << specie_xmss::H))
    return RC_ERR;
  const std::vector<uint8_t> sig = specie_xmss::serialize(bds->sign(specie_wallet_abi::word_from_bytes(msg)));
  if (sig.size() != need)
    return RC_ERR;
  std::memcpy(out_sig, sig.data(), sig.size());
  *out_sig_len = sig.size();
  return RC_OK;
}

// Returns the next leaf to be consumed, or negative on error.
int64_t specie_xmss_cursor(const void* handle) {
  if (!handle)
    return -1;
  return (int64_t)static_cast<const specie_xmss::Bds*>(handle)->leaf_idx;
}

// Advances the cursor forward to leaf, burning skipped leaves; non-forward or out-of-range is invalid.
int32_t specie_xmss_skip_to(void* handle, uint64_t leaf) {
  if (!handle)
    return RC_ERR;
  auto* bds = static_cast<specie_xmss::Bds*>(handle);
  // A target equal to the cursor is refused too, so an off-by-one in the caller's fence is not masked.
  if (leaf <= bds->leaf_idx)
    return RC_INVALID;
  if (leaf >= ((uint64_t)1 << specie_xmss::H))
    return RC_INVALID;
  bds->skip_to(leaf);
  return RC_OK;
}

// A terminal cursor has no next authentication path to compute.
int32_t specie_xmss_exhaust(void* handle) {
  if (!handle)
    return RC_ERR;
  auto* bds = static_cast<specie_xmss::Bds*>(handle);
  bds->leaf_idx = uint64_t{1} << specie_xmss::H;
  return RC_OK;
}

// Serializes the signer state; out NULL queries the required size.
int32_t specie_xmss_state_save(const void* handle, uint8_t* out, size_t* out_len) {
  if (!handle || !out_len)
    return RC_ERR;
  const std::vector<uint8_t> b = static_cast<const specie_xmss::Bds*>(handle)->save();
  if (out == nullptr) {
    *out_len = b.size();
    return RC_OK;
  }
  if (*out_len < b.size()) {
    *out_len = b.size();
    return RC_ERR;
  }
  std::memcpy(out, b.data(), b.size());
  *out_len = b.size();
  return RC_OK;
}

// Restores a signer from saved state, rejecting any non-consensus tree height.
int32_t specie_xmss_state_load(const uint8_t* bytes, size_t len, void** out_handle) {
  if (!bytes || !out_handle)
    return RC_ERR;
  auto* bds = new (std::nothrow) specie_xmss::Bds();
  if (!bds)
    return RC_ERR;
  const std::vector<uint8_t> b(bytes, bytes + len);
  if (!specie_xmss::Bds::load(b, *bds) || bds->h != (int)specie_xmss::H) {
    delete bds;
    return RC_ERR;
  }
  *out_handle = bds;
  return RC_OK;
}

// Writes the signer's XMSS root (the owner Word) without parsing state.
int32_t specie_xmss_root(const void* handle, uint8_t out_owner[48]) {
  if (!handle || !out_owner)
    return RC_ERR;
  specie_wallet_abi::word_to_bytes(static_cast<const specie_xmss::Bds*>(handle)->root, out_owner);
  return RC_OK;
}

static inline void secure_wipe_bytes(void* p, size_t n) {
  volatile unsigned char* vp = static_cast<volatile unsigned char*>(p);
  while (n--)
    *vp++ = 0;
}

// Wipes the signer's secret seeds, then frees the handle.
void specie_xmss_free(void* handle) {
  if (auto* bds = static_cast<specie_xmss::Bds*>(handle)) {
    secure_wipe_bytes(bds->sk_seed.data(), bds->sk_seed.size() * sizeof(*bds->sk_seed.data()));
    secure_wipe_bytes(bds->kp.data(), bds->kp.size() * sizeof(*bds->kp.data()));
    delete bds;
  }
}

uint32_t specie_xmss_sig_bytes(void) {
  return (uint32_t)specie_xmss::XMSS_SIG_BYTES;
}
uint32_t specie_xmss_height(void) {
  return (uint32_t)specie_xmss::H;
}

// Wallet self-test verify of a bare WOTS+ signature: 1 valid, 0 invalid, negative error.
int32_t specie_wots_verify(const uint8_t owner[48], const uint8_t msg[48], const uint8_t* sig, size_t sig_len) {
  if (!owner || !msg || !sig)
    return RC_ERR;
  constexpr size_t need = (size_t)specie_wots::CHAINS * 48 + (size_t)specie_wots::KP * 4;
  if (sig_len != need)
    return RC_INVALID;
  const std::vector<uint8_t> buf(sig, sig + sig_len);
  specie_wots::Signature s;
  if (!specie_wots::deserialize(buf, s))
    return RC_INVALID;
  const auto digits = specie_wots::message_digits(specie_wallet_abi::word_from_bytes(msg));
  return specie_wots::verify(specie_wallet_abi::word_from_bytes(owner), s, digits) ? RC_OK : RC_INVALID;
}
}
