// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Seed-keyed integrity and confidentiality helpers for wallet files.
// A MAC key and a separate seal key are derived from the seed of path (0,0,0) under distinct domain
// strings. wallet_mac_append / wallet_mac_verify_strip add and check a trailing MAC, and
// wallet_seal / wallet_open encrypt with XChaCha20-Poly1305 using a random nonce and caller AAD.

#include "specie/wallet/wallet_mac.h"

#include <sodium.h>

#include <algorithm>
#include <stdexcept>
#include <utility>

#include "specie/wallet/binding.h"
#include "specie/wallet/secure_wipe.h"

namespace specie::wallet {

namespace {
using Domain = std::array<uint8_t, 8>;
using RecordKey = Zeroizing<std::array<uint8_t, crypto_hash_sha256_BYTES>>;
constexpr Domain MAC_DOMAIN{'S', 'P', 'C', 'H', 'W', 'M', 'A', 'C'};
constexpr Domain SEAL_DOMAIN{'S', 'P', 'C', 'T', 'R', 'E', 'E', 'K'};

RecordKey derive_record_key(const Domain& domain, const std::function<Seed(const Path&)>& seed_for) {
  auto seed = seed_for(Path{0, 0, 0});
  ScopeWipe wipe_seed(seed);
  std::array<uint8_t, Domain{}.size() + Seed{}.size()> input;
  ScopeWipe wipe_input(input);
  const auto after_domain = std::copy(domain.begin(), domain.end(), input.begin());
  std::copy(seed.begin(), seed.end(), after_domain);
  RecordKey key;
  crypto_hash_sha256(key.data(), input.data(), input.size());
  return key;
}
}

std::array<uint8_t, 32> wallet_mac_key(const std::function<Seed(const Path&)>& seed_for) {
  return derive_record_key(MAC_DOMAIN, seed_for).array();
}

void wallet_mac_append(std::vector<uint8_t>& body, const std::function<Seed(const Path&)>& seed_for) {
  const auto key = derive_record_key(MAC_DOMAIN, seed_for);
  uint8_t mac[WALLET_MAC_LEN];
  crypto_auth(mac, body.data(), body.size(), key.data());
  body.insert(body.end(), mac, mac + WALLET_MAC_LEN);
}

bool wallet_mac_verify_strip(std::vector<uint8_t>& body, const std::function<Seed(const Path&)>& seed_for) {
  if (body.size() < WALLET_MAC_LEN)
    return false;
  const size_t signed_len = body.size() - WALLET_MAC_LEN;
  const auto key = derive_record_key(MAC_DOMAIN, seed_for);
  if (crypto_auth_verify(body.data() + signed_len, body.data(), signed_len, key.data()) != 0)
    return false;
  body.resize(signed_len);
  return true;
}

std::vector<uint8_t> wallet_seal(const std::vector<uint8_t>& plaintext,
                                 const std::function<Seed(const Path&)>& seed_for,
                                 const std::vector<uint8_t>& aad) {
  if (sodium_init() < 0)
    throw std::runtime_error("wallet_seal: sodium_init failed");
  const auto key = derive_record_key(SEAL_DOMAIN, seed_for);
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
  const auto key = derive_record_key(SEAL_DOMAIN, seed_for);
  std::vector<uint8_t> pt(sealed.size() - NP - AB);
  ScopeWipe wipe_plaintext(pt);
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
  if (rc != 0)
    return std::nullopt;
  pt.resize(pt_len);
  return std::optional{std::move(pt)};
}

}
