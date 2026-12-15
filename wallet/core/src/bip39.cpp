// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// BIP39 mnemonic support: entropy to words, words to entropy, validation and seed derivation.
// Mnemonics are checksummed against SHA-256 of the entropy and mapped through the 2048-word list.
// bip39_to_seed NFKD-normalizes the phrase and passphrase, then runs PBKDF2-HMAC-SHA512 with 2048
// rounds, so the same visible text yields the same seed on every platform. Intermediate secret
// copies are wiped before return.

#include "specie/wallet/bip39.h"

#include <sodium.h>
#include <utf8proc.h>

#include <cstdlib>
#include <cstring>
#include <sstream>
#include <stdexcept>
#include <unordered_map>

#include "specie/wallet/sha256.h"

namespace specie::wallet {

namespace {

const std::unordered_map<std::string, int>& word_index() {
  static const std::unordered_map<std::string, int> m = [] {
    std::unordered_map<std::string, int> t;
    t.reserve(2048);
    for (int i = 0; i < 2048; i++)
      t.emplace(BIP39_WORDLIST[i], i);
    return t;
  }();
  return m;
}

inline int get_bit(const uint8_t* b, int i) {
  return (b[i / 8] >> (7 - (i % 8))) & 1;
}
inline void set_bit(uint8_t* b, int i, int v) {
  if (v)
    b[i / 8] |= uint8_t(1 << (7 - (i % 8)));
}

std::vector<std::string> split_words(const std::string& s) {
  std::vector<std::string> out;
  std::istringstream is(s);
  std::string w;
  while (is >> w)
    out.push_back(w);
  return out;
}

std::array<uint8_t, 64> pbkdf2_hmac_sha512_1block(const uint8_t* pw,
                                                  size_t pwlen,
                                                  const std::vector<uint8_t>& salt,
                                                  uint32_t iters) {
  crypto_auth_hmacsha512_state st;
  uint8_t u[64], t[64];
  const uint8_t idx[4] = {0, 0, 0, 1};
  crypto_auth_hmacsha512_init(&st, pw, pwlen);
  crypto_auth_hmacsha512_update(&st, salt.data(), salt.size());
  crypto_auth_hmacsha512_update(&st, idx, 4);
  crypto_auth_hmacsha512_final(&st, u);
  std::memcpy(t, u, 64);
  for (uint32_t i = 1; i < iters; i++) {
    crypto_auth_hmacsha512_init(&st, pw, pwlen);
    crypto_auth_hmacsha512_update(&st, u, 64);
    crypto_auth_hmacsha512_final(&st, u);
    for (int j = 0; j < 64; j++)
      t[j] ^= u[j];
  }
  std::array<uint8_t, 64> out{};
  std::memcpy(out.data(), t, 64);
  sodium_memzero(u, 64);
  sodium_memzero(t, 64);
  sodium_memzero(&st, sizeof st);
  return out;
}

bool valid_entropy_len(size_t n) {
  return n == 16 || n == 20 || n == 24 || n == 28 || n == 32;
}

}

// Encodes 16/20/24/28/32 bytes of entropy as a space-separated mnemonic.
std::string bip39_from_entropy(const std::vector<uint8_t>& entropy) {
  if (!valid_entropy_len(entropy.size()))
    throw std::invalid_argument("bip39: entropy must be 16/20/24/28/32 bytes");
  const int ENT = int(entropy.size()) * 8;
  const int CS = ENT / 32;
  const auto hash = sha256(entropy);

  std::vector<uint8_t> data = entropy;
  data.push_back(hash[0]);
  const int nwords = (ENT + CS) / 11;

  std::string out;
  for (int w = 0; w < nwords; w++) {
    int idx = 0;
    for (int b = 0; b < 11; b++)
      idx = (idx << 1) | get_bit(data.data(), w * 11 + b);
    if (w)
      out += ' ';
    out += BIP39_WORDLIST[idx];
  }
  return out;
}

// Decodes a mnemonic to entropy, or nullopt on bad length, unknown word or bad checksum.
std::optional<std::vector<uint8_t>> bip39_to_entropy(const std::string& mnemonic) {
  const auto words = split_words(mnemonic);
  const size_t mw = words.size();
  if (mw != 12 && mw != 15 && mw != 18 && mw != 21 && mw != 24)
    return std::nullopt;

  const int totalBits = int(mw) * 11;
  const int ENT = totalBits * 32 / 33;
  const int CS = totalBits - ENT;
  if (ENT % 8 != 0)
    return std::nullopt;

  std::vector<uint8_t> bits((totalBits + 7) / 8, 0);
  int pos = 0;
  const auto& wi = word_index();
  for (const auto& w : words) {
    auto it = wi.find(w);
    if (it == wi.end())
      return std::nullopt;
    const int idx = it->second;
    for (int b = 10; b >= 0; b--)
      set_bit(bits.data(), pos++, (idx >> b) & 1);
  }

  std::vector<uint8_t> entropy(ENT / 8, 0);
  for (int i = 0; i < ENT; i++)
    set_bit(entropy.data(), i, get_bit(bits.data(), i));

  const auto hash = sha256(entropy);
  for (int i = 0; i < CS; i++)
    if (get_bit(bits.data(), ENT + i) != get_bit(hash.data(), i))
      return std::nullopt;

  return entropy;
}

// Returns true when the mnemonic is well formed and its checksum matches.
bool bip39_validate(const std::string& mnemonic) {
  return bip39_to_entropy(mnemonic).has_value();
}

// Collapses whitespace so words are separated by single spaces.
std::string bip39_canonicalize(const std::string& mnemonic) {
  std::string out;
  for (const auto& w : split_words(mnemonic)) {
    if (!out.empty())
      out += ' ';
    out += w;
  }
  return out;
}

static std::string nfkd(const std::string& s) {
  if (s.empty())
    return s;
  utf8proc_uint8_t* out = nullptr;
  const utf8proc_ssize_t n =
      utf8proc_map(reinterpret_cast<const utf8proc_uint8_t*>(s.data()),
                   utf8proc_ssize_t(s.size()),
                   &out,
                   static_cast<utf8proc_option_t>(UTF8PROC_STABLE | UTF8PROC_DECOMPOSE | UTF8PROC_COMPAT));
  if (n < 0 || !out) {
    if (out)
      free(out);
    throw std::runtime_error(std::string("bip39: NFKD normalization failed (invalid UTF-8?): ") +
                             utf8proc_errmsg(n < 0 ? n : 0));
  }
  std::string r(reinterpret_cast<char*>(out), size_t(n));
  sodium_memzero(out, size_t(n));
  free(out);
  return r;
}

// Derives the 64-byte BIP39 seed from a mnemonic and optional passphrase.
std::array<uint8_t, 64> bip39_to_seed(const std::string& mnemonic, const std::string& passphrase) {
  std::string mn = nfkd(mnemonic);
  std::string pw = nfkd(passphrase);
  struct Wipe {
    std::string& a;
    std::string& b;
    std::vector<uint8_t>& c;
    ~Wipe() {
      sodium_memzero(a.data(), a.size());
      sodium_memzero(b.data(), b.size());
      sodium_memzero(c.data(), c.size());
    }
  };
  std::vector<uint8_t> salt;
  static const char kPrefix[] = "mnemonic";
  salt.insert(salt.end(), kPrefix, kPrefix + 8);
  salt.insert(salt.end(), pw.begin(), pw.end());
  Wipe _w{mn, pw, salt};
  return pbkdf2_hmac_sha512_1block(reinterpret_cast<const uint8_t*>(mn.data()), mn.size(), salt, 2048);
}

// Generates a fresh random mnemonic with 128 to 256 bits of entropy.
std::string bip39_generate(int entropy_bits) {
  if (entropy_bits != 128 && entropy_bits != 160 && entropy_bits != 192 && entropy_bits != 224 && entropy_bits != 256)
    throw std::invalid_argument("bip39: entropy_bits must be 128/160/192/224/256");
  if (sodium_init() < 0)
    throw std::runtime_error("bip39: sodium_init failed");
  std::vector<uint8_t> entropy(entropy_bits / 8);
  randombytes_buf(entropy.data(), entropy.size());
  auto m = bip39_from_entropy(entropy);
  sodium_memzero(entropy.data(), entropy.size());
  return m;
}

}
