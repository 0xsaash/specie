// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Seed-keyed integrity and confidentiality helpers for wallet files.
// A MAC key and a separate seal key are derived from the seed of path (0,0,0) under distinct domain
// strings. wallet_mac_append / wallet_mac_verify_strip add and check a trailing MAC, and
// wallet_seal / wallet_open encrypt with XChaCha20-Poly1305 using a random nonce and caller AAD.

#include "specie/wallet/wallet_mac.h"

#include <sodium.h>

#include <stdexcept>

#include "specie/wallet/binding.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/sha256.h"

namespace specie::wallet {

static constexpr char WALLET_MAC_DOM[8] = {'S', 'P', 'C', 'H', 'W', 'M', 'A', 'C'};

std::array<uint8_t, 32> wallet_mac_key(const std::function<Seed(const Path&)>& seed_for) {
  Seed s = seed_for(Path{0, 0, 0});
  ScopeWipe _s(s);
  std::vector<uint8_t> pre(WALLET_MAC_DOM, WALLET_MAC_DOM + 8);
  pre.insert(pre.end(), s.begin(), s.end());
  ScopeWipe _pre(pre);
  return sha256(pre);
}

void wallet_mac_append(std::vector<uint8_t>& body, const std::function<Seed(const Path&)>& seed_for) {
  auto k = wallet_mac_key(seed_for);
  struct WipeK {
    std::array<uint8_t, 32>& k;
    ~WipeK() { sodium_memzero(k.data(), k.size()); }
  } _wk{k};
  uint8_t mac[WALLET_MAC_LEN];
  crypto_auth(mac, body.data(), body.size(), k.data());
  body.insert(body.end(), mac, mac + WALLET_MAC_LEN);
}

bool wallet_mac_verify_strip(std::vector<uint8_t>& body, const std::function<Seed(const Path&)>& seed_for) {
  if (body.size() < WALLET_MAC_LEN)
    return false;
  const size_t signed_len = body.size() - WALLET_MAC_LEN;
  auto k = wallet_mac_key(seed_for);
  struct WipeK {
    std::array<uint8_t, 32>& k;
    ~WipeK() { sodium_memzero(k.data(), k.size()); }
  } _wk{k};
  if (crypto_auth_verify(body.data() + signed_len, body.data(), signed_len, k.data()) != 0)
    return false;
  body.resize(signed_len);
  return true;
}

static constexpr char WALLET_SEAL_DOM[8] = {'S', 'P', 'C', 'T', 'R', 'E', 'E', 'K'};

static std::array<uint8_t, 32> wallet_seal_key(const std::function<Seed(const Path&)>& seed_for) {
  Seed s = seed_for(Path{0, 0, 0});
  std::vector<uint8_t> pre(WALLET_SEAL_DOM, WALLET_SEAL_DOM + 8);
  pre.insert(pre.end(), s.begin(), s.end());
  auto key = sha256(pre);
  sodium_memzero(s.data(), s.size());
  sodium_memzero(pre.data(), pre.size());
  return key;
}

std::vector<uint8_t> wallet_seal(const std::vector<uint8_t>& plaintext,
                                 const std::function<Seed(const Path&)>& seed_for,
                                 const std::vector<uint8_t>& aad) {
  if (sodium_init() < 0)
    throw std::runtime_error("wallet_seal: sodium_init failed");
  auto key = wallet_seal_key(seed_for);
  std::vector<uint8_t> out(crypto_aead_xchacha20poly1305_ietf_NPUBBYTES);
  randombytes_buf(out.data(), out.size());
  std::vector<uint8_t> ct(plaintext.size() + crypto_aead_xchacha20poly1305_ietf_ABYTES);
  unsigned long long ct_len = 0;
  crypto_aead_xchacha20poly1305_ietf_encrypt(ct.data(),
                                             &ct_len,
                                             plaintext.data(),
                                             plaintext.size(),
                                             aad.data(),
                                             aad.size(),
                                             nullptr,
                                             out.data(),
                                             key.data());
  sodium_memzero(key.data(), key.size());
  ct.resize(ct_len);
  out.insert(out.end(), ct.begin(), ct.end());
  return out;
}

std::optional<std::vector<uint8_t>> wallet_open(const std::vector<uint8_t>& sealed,
                                                const std::function<Seed(const Path&)>& seed_for,
                                                const std::vector<uint8_t>& aad) {
  constexpr size_t NP = crypto_aead_xchacha20poly1305_ietf_NPUBBYTES;
  constexpr size_t AB = crypto_aead_xchacha20poly1305_ietf_ABYTES;
  if (sealed.size() < NP + AB)
    return std::nullopt;
  if (sodium_init() < 0)
    return std::nullopt;
  auto key = wallet_seal_key(seed_for);
  std::vector<uint8_t> pt(sealed.size() - NP - AB);
  unsigned long long pt_len = 0;
  const int rc = crypto_aead_xchacha20poly1305_ietf_decrypt(pt.data(),
                                                            &pt_len,
                                                            nullptr,
                                                            sealed.data() + NP,
                                                            sealed.size() - NP,
                                                            aad.data(),
                                                            aad.size(),
                                                            sealed.data(),
                                                            key.data());
  sodium_memzero(key.data(), key.size());
  if (rc != 0)
    return std::nullopt;
  pt.resize(pt_len);
  return pt;
}

}
