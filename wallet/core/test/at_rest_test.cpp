// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests passphrase-based authenticated encryption of wallet data at rest.
// Covers round-trip, wrong passphrase, tampering with ciphertext and header, junk input,
// randomized output across seals, and empty plaintext. Also asserts the production key-derivation
// write preset is the sensitive one.

#include "specie/wallet/at_rest.h"

#include <sodium.h>
#include <unistd.h>

#include <cstdio>
#include <filesystem>
#include <string>

namespace fs = std::filesystem;

using namespace specie::wallet;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

int main() {
  const std::string PW = "correct horse battery staple";
  const std::vector<uint8_t> secret = {0xDE, 0xAD, 0xBE, 0xEF, 0, 1, 2, 3, 4, 5, 250, 251};

  const auto blob = at_rest_seal(PW, secret);
  Check(blob.size() > secret.size(), "blob larger than plaintext (header + tag)");

  const auto ok = at_rest_open(PW, blob);
  Check(ok.has_value() && *ok == secret, "round-trip with correct passphrase");

  Check(!at_rest_open("wrong passphrase", blob).has_value(), "wrong passphrase -> rejected");

  auto ct_tamper = blob;
  ct_tamper.back() ^= 0xFF;
  Check(!at_rest_open(PW, ct_tamper).has_value(), "ciphertext/tag tamper -> rejected");

  auto cost_tamper = blob;
  cost_tamper[12] ^= 0xFF;
  Check(!at_rest_open(PW, cost_tamper).has_value(), "tampered KDF cost -> rejected (bound, no DoS)");

  auto salt_tamper = blob;
  salt_tamper[30] ^= 0xFF;
  Check(!at_rest_open(PW, salt_tamper).has_value(), "tampered salt -> rejected (AEAD additional data)");

  Check(!at_rest_open(PW, std::vector<uint8_t>(20, 0xAB)).has_value(), "junk / bad magic -> rejected");

  Check(at_rest_seal(PW, secret) != at_rest_seal(PW, secret), "randomized: two seals of the same input differ");

  const auto empty_blob = at_rest_seal(PW, {});
  const auto empty_open = at_rest_open(PW, empty_blob);
  Check(empty_open.has_value() && empty_open->empty(), "empty plaintext round-trips");

  const fs::path dir = fs::temp_directory_path() / ("ucw_atrest_" + std::to_string(::getpid()));
  fs::create_directories(dir);
  const std::string fpath = (dir / "seed.enc").string();

  Check(!at_rest_read(fpath, PW).has_value(), "read of missing file -> nullopt");
  at_rest_write(fpath, PW, secret);
  const auto fok = at_rest_read(fpath, PW);
  Check(fok.has_value() && *fok == secret, "file round-trip with correct passphrase");
  Check(!at_rest_read(fpath, "wrong").has_value(), "file wrong passphrase -> nullopt");

  {
    std::vector<uint8_t> raw;
    FILE* f = std::fopen(fpath.c_str(), "rb");
    if (f) {
      std::fseek(f, 0, SEEK_END);
      long n = std::ftell(f);
      std::fseek(f, 0, SEEK_SET);
      raw.resize(n);
      size_t rd = std::fread(raw.data(), 1, n, f);
      (void)rd;
      std::fclose(f);
    }
    if (!raw.empty())
      raw.back() ^= 0xFF;
    FILE* w = std::fopen(fpath.c_str(), "wb");
    if (w) {
      std::fwrite(raw.data(), 1, raw.size(), w);
      std::fclose(w);
    }
  }
  Check(!at_rest_read(fpath, PW).has_value(), "on-disk tamper -> nullopt");
  fs::remove_all(dir);

  {
    ::unsetenv("SPECIE_AT_REST_FAST_KDF");
    const auto sblob = at_rest_seal(PW, secret);
    uint64_t ops = 0;
    for (int i = 0; i < 8; i++)
      ops |= uint64_t(sblob[9 + i]) << (8 * i);
    Check(ops == crypto_pwhash_OPSLIMIT_SENSITIVE, "production at-rest write preset is SENSITIVE");
    ::setenv("SPECIE_AT_REST_FAST_KDF", "1", 1);
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
