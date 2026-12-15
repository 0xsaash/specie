// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Passphrase-sealed at-rest storage for wallet secrets.
// A blob is a header (magic, version, Argon2id cost parameters, salt, nonce) followed by an
// XChaCha20-Poly1305 ciphertext; the whole header is authenticated as additional data.
// Cost parameters are stored per blob, so older blobs stay readable when the write preset changes.

#include "specie/wallet/at_rest.h"

#include "specie/wallet/atomic_file.h"

#include <sodium.h>

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>

namespace specie::wallet {

namespace {

constexpr uint8_t MAGIC[8] = {'u', 'c', 'a', 'e', 'a', 'd', '0', '1'};
constexpr uint8_t VER = 1;

// New blobs use the SENSITIVE Argon2id preset. SPECIE_AT_REST_FAST_KDF lowers only the write cost,
// for tests; it is never for a real seed. Reads use the per-blob parameters.
static void write_kdf_cost(uint64_t& ops, uint64_t& mem) {
  if (std::getenv("SPECIE_AT_REST_FAST_KDF")) {
    static bool warned = false;
    if (!warned) {
      warned = true;
      std::fprintf(stderr,
                   "specie: WARNING: SPECIE_AT_REST_FAST_KDF is set — sealing NEW at-rest blobs "
                   "with the INTERACTIVE (fast, weak) KDF preset. TEST/DEV ONLY; never set this "
                   "for a real wallet seed.\n");
    }
    ops = crypto_pwhash_OPSLIMIT_INTERACTIVE;
    mem = crypto_pwhash_MEMLIMIT_INTERACTIVE;
  } else {
    ops = crypto_pwhash_OPSLIMIT_SENSITIVE;
    mem = crypto_pwhash_MEMLIMIT_SENSITIVE;
  }
}

// KDF cost is read from the untrusted blob before it can be authenticated, so it is capped at the
// SENSITIVE presets to prevent an unbounded-compute denial of service.
constexpr uint64_t MAX_OPS = crypto_pwhash_OPSLIMIT_SENSITIVE;
constexpr uint64_t MAX_MEM = crypto_pwhash_MEMLIMIT_SENSITIVE;

constexpr size_t HDR = 8 + 1 + 8 + 8 + crypto_pwhash_SALTBYTES + crypto_aead_xchacha20poly1305_ietf_NPUBBYTES;

void ensure_init() {
  if (sodium_init() < 0)
    throw std::runtime_error("at_rest: sodium_init failed");
}
void put_u64(std::vector<uint8_t>& v, uint64_t x) {
  for (int i = 0; i < 8; i++)
    v.push_back(uint8_t(x >> (8 * i)));
}
uint64_t get_u64(const uint8_t* p) {
  uint64_t x = 0;
  for (int i = 0; i < 8; i++)
    x |= uint64_t(p[i]) << (8 * i);
  return x;
}

}

// Encrypts plaintext under a passphrase-derived key and returns the self-describing blob.
std::vector<uint8_t> at_rest_seal(const std::string& passphrase, const std::vector<uint8_t>& plaintext) {
  ensure_init();
  unsigned char salt[crypto_pwhash_SALTBYTES];
  randombytes_buf(salt, sizeof salt);
  unsigned char nonce[crypto_aead_xchacha20poly1305_ietf_NPUBBYTES];
  randombytes_buf(nonce, sizeof nonce);

  uint64_t ops = 0, mem = 0;
  write_kdf_cost(ops, mem);
  unsigned char key[crypto_aead_xchacha20poly1305_ietf_KEYBYTES];
  if (crypto_pwhash(key,
                    sizeof key,
                    passphrase.data(),
                    passphrase.size(),
                    salt,
                    static_cast<unsigned long long>(ops),
                    static_cast<size_t>(mem),
                    crypto_pwhash_ALG_ARGON2ID13) != 0)
    throw std::runtime_error("at_rest: Argon2id key derivation failed (out of memory?)");

  std::vector<uint8_t> blob;
  blob.reserve(HDR + plaintext.size() + crypto_aead_xchacha20poly1305_ietf_ABYTES);
  blob.insert(blob.end(), MAGIC, MAGIC + 8);
  blob.push_back(VER);
  put_u64(blob, ops);
  put_u64(blob, mem);
  blob.insert(blob.end(), salt, salt + sizeof salt);
  blob.insert(blob.end(), nonce, nonce + sizeof nonce);

  std::vector<uint8_t> ct(plaintext.size() + crypto_aead_xchacha20poly1305_ietf_ABYTES);
  unsigned long long ct_len = 0;
  crypto_aead_xchacha20poly1305_ietf_encrypt(ct.data(),
                                             &ct_len,
                                             plaintext.data(),
                                             plaintext.size(),
                                             blob.data(),
                                             blob.size(),
                                             nullptr,
                                             nonce,
                                             key);
  sodium_memzero(key, sizeof key);
  blob.insert(blob.end(), ct.begin(), ct.begin() + ct_len);
  return blob;
}

// Decrypts a blob; returns nullopt on a wrong passphrase, tampering, or malformed input.
std::optional<std::vector<uint8_t>> at_rest_open(const std::string& passphrase, const std::vector<uint8_t>& blob) {
  ensure_init();
  if (blob.size() < HDR + crypto_aead_xchacha20poly1305_ietf_ABYTES)
    return std::nullopt;
  if (std::memcmp(blob.data(), MAGIC, 8) != 0)
    return std::nullopt;
  if (blob[8] != VER)
    return std::nullopt;

  const uint8_t* p = blob.data() + 9;
  const uint64_t ops = get_u64(p);
  p += 8;
  const uint64_t mem = get_u64(p);
  p += 8;
  const unsigned char* salt = p;
  p += crypto_pwhash_SALTBYTES;
  const unsigned char* nonce = p;

  if (ops < crypto_pwhash_OPSLIMIT_MIN || ops > MAX_OPS)
    return std::nullopt;
  if (mem < crypto_pwhash_MEMLIMIT_MIN || mem > MAX_MEM)
    return std::nullopt;

  unsigned char key[crypto_aead_xchacha20poly1305_ietf_KEYBYTES];
  if (crypto_pwhash(key,
                    sizeof key,
                    passphrase.data(),
                    passphrase.size(),
                    salt,
                    static_cast<unsigned long long>(ops),
                    static_cast<size_t>(mem),
                    crypto_pwhash_ALG_ARGON2ID13) != 0)
    return std::nullopt;

  const unsigned char* ct = blob.data() + HDR;
  const size_t ct_len = blob.size() - HDR;
  std::vector<uint8_t> pt(ct_len);
  unsigned long long pt_len = 0;
  const int rc =
      crypto_aead_xchacha20poly1305_ietf_decrypt(pt.data(), &pt_len, nullptr, ct, ct_len, blob.data(), HDR, nonce, key);
  sodium_memzero(key, sizeof key);
  if (rc != 0)
    return std::nullopt;
  pt.resize(pt_len);
  return pt;
}

// Seals the secret and durably replaces the file at path.
void at_rest_write(const std::string& path, const std::string& passphrase, const std::vector<uint8_t>& secret) {
  atomic_write(path, at_rest_seal(passphrase, secret));
}

// Reads and opens a sealed file; returns nullopt if missing, tampered, or wrong passphrase.
std::optional<std::vector<uint8_t>> at_rest_read(const std::string& path, const std::string& passphrase) {
  std::vector<uint8_t> raw;
  if (!read_file(path, raw))
    return std::nullopt;
  return at_rest_open(passphrase, raw);
}

}
