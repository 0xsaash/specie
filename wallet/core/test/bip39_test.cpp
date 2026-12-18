// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the BIP39 mnemonic code against the canonical Trezor test vectors (passphrase "TREZOR").
// Covers entropy-to-mnemonic round trips and the PBKDF2-HMAC-SHA512 seed derivation. A wrong seed
// derives wrong keys and loses funds. Also checks that bad checksums and words outside the wordlist
// are rejected, and that generate() output round-trips.

#include <array>
#include <string>
#include <vector>

#include "test_util.h"
#include "specie/wallet/bip39.h"
#include "specie/wallet/sha256.h"

using namespace specie::wallet;

namespace {
std::vector<uint8_t> unhex(const std::string& h) {
  auto nib = [](char c) { return c <= '9' ? c - '0' : (c | 32) - 'a' + 10; };
  std::vector<uint8_t> b;
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    b.push_back(uint8_t(nib(h[i]) * 16 + nib(h[i + 1])));
  return b;
}
std::string tohex(const uint8_t* p, size_t n) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (size_t i = 0; i < n; i++) {
    s += d[p[i] >> 4];
    s += d[p[i] & 15];
  }
  return s;
}

struct Vec {
  const char* entropy;
  const char* mnemonic;
  const char* seed;
};
const Vec VECTORS[] = {
    {"00000000000000000000000000000000",
     "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about",
     "c55257c360c07c72029aebc1b53c05ed0362ada38ead3e3e9efa3708e53495531f09a6987599d18264c1e1c92f2cf141630c7a3c4ab7c81b2f001698e7463b04"},
    {"41400000000000000000000000000000",
     "donor abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon accuse",
     "1b3b1837b848e6e6a766f09a568dd22aab1b7dfe018834778066fbc2ea7f5c176d60c19da41c7757d499edd2300cc74fe808ae83f20b209389929c593be32fbf"},
    {"7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f",
     "legal winner thank year wave sausage worth useful legal winner thank yellow",
     "2e8905819b8723fe2c1d161860e5ee1830318dbf49a83bd451cfb8440c28bd6fa457fe1296106559a3c80937a1c1069be3a3a5bd381ee6260e8d9739fce1f607"},
    {"80808080808080808080808080808080",
     "letter advice cage absurd amount doctor acoustic avoid letter advice cage above",
     "d71de856f81a8acc65e6fc851a38d4d7ec216fd0796d0a6827a3ad6ed5511a30fa280f12eb2e47ed2ac03b5c462a0358d18d69fe4f985ec81778c1b370b652a8"},
    {"ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
     "zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo vote",
     "dd48c104698c30cfe2b6142103248622fb7bb0ff692eebb00089b32d22484e1613912f0a5b694407be899ffd31ed3992c456cdf60f5d4564b8ba3f05a69890ad"},
};
}

int main() {
  // Hash the compiled table in the upstream bip-0039/english.txt format, including its final LF.
  std::string english;
  for (const char* word : BIP39_WORDLIST) {
    CHECK(word && *word);
    if (!word || !*word)
      continue;
    const std::string entry(word);
    CHECK(entry.find_first_not_of("abcdefghijklmnopqrstuvwxyz") == std::string::npos);
    english += entry + '\n';
  }
  const auto list_hash = sha256(reinterpret_cast<const uint8_t*>(english.data()), english.size());
  CHECK(tohex(list_hash.data(), list_hash.size()) ==
        "2f5eed53a4727b4bf8880d8f3f199efc90e58503646d9ff8eff3a2ed3b24dbda");

  for (const auto& v : VECTORS) {
    const auto entropy = unhex(v.entropy);
    CHECK_MSG(bip39_from_entropy(entropy) == v.mnemonic, v.mnemonic);
    auto back = bip39_to_entropy(v.mnemonic);
    CHECK(back.has_value());
    CHECK(back && tohex(back->data(), back->size()) == v.entropy);
    CHECK(bip39_validate(v.mnemonic));
    auto seed = bip39_to_seed(v.mnemonic, "TREZOR");
    CHECK_MSG(tohex(seed.data(), seed.size()) == v.seed, "seed derivation");
  }

  CHECK(!bip39_validate(
      "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon"));
  CHECK(!bip39_validate("notaword winner thank year wave sausage worth useful legal winner thank yellow"));
  CHECK(!bip39_validate("abandon abandon about"));

  auto m = bip39_generate(256);
  CHECK(bip39_validate(m));
  auto e = bip39_to_entropy(m);
  CHECK(e.has_value() && e->size() == 32);
  auto m12 = bip39_generate(128);
  CHECK(bip39_validate(m12));

  {
    const std::string mn = VECTORS[0].mnemonic;
    const std::string pw_pre = "caf\xC3\xA9";
    const std::string pw_dec = "cafe\xCC\x81";
    CHECK_MSG(pw_pre != pw_dec, "sanity: the two encodings really are different bytes");
    const auto s_pre = bip39_to_seed(mn, pw_pre);
    CHECK_MSG(s_pre == bip39_to_seed(mn, pw_dec),
              "NFKD: precomposed vs decomposed passphrase derive the SAME seed (cross-platform restore)");
    CHECK_MSG(s_pre != bip39_to_seed(mn, "cafe"),
              "control: a genuinely different passphrase still derives a different seed");
  }

  TU_DONE();
}
