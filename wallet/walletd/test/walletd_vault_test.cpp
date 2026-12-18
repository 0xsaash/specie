// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test of the vault key against the frozen conformance vector, using the real ABI hash.
// The wallet-core vault test derives the key with a mock h2 (structure only); walletd links the real
// ABI (specie_hash_h2), so here derive_vault_key must equal the vault_key in the frozen
// conformance/wallet_kats.json for bip39_seed = 0x11 repeated 64 times. This catches drift in the
// vendored h2 or in the big-endian-per-limb serialization.
// It also checks that the key depends on the second half of the seed, and that a vault seals and
// opens under that key while a wrong key or a tampered blob fails authenticated decryption.

#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

#include "specie/wallet/abi.h"
#include "specie/wallet/binding.h"
#include "specie/wallet/vault.h"

using namespace specie::wallet;

static std::string kat_field(const char* key) {
  std::FILE* f = std::fopen(SPECIE_WALLET_KATS, "rb");
  if (!f) {
    std::fprintf(stderr, "wallet_kats.json not readable at %s\n", SPECIE_WALLET_KATS);
    std::exit(1);
  }
  std::string js;
  char buf[4096];
  size_t n;
  while ((n = std::fread(buf, 1, sizeof buf, f)) > 0)
    js.append(buf, n);
  std::fclose(f);
  const std::string pat = std::string("\"") + key + "\"";
  const size_t p = js.find(pat);
  if (p == std::string::npos) {
    std::fprintf(stderr, "wallet_kats.json: no field %s\n", key);
    std::exit(1);
  }
  const size_t colon = js.find(':', p + pat.size());
  const size_t a = js.find('"', colon) + 1;
  return js.substr(a, js.find('"', a) - a);
}
static std::array<uint8_t, 48> hex48(const std::string& h) {
  assert(h.size() == 96);
  auto nib = [](char c) -> int { return c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10; };
  std::array<uint8_t, 48> o{};
  for (int i = 0; i < 48; i++)
    o[i] = uint8_t((nib(h[2 * i]) << 4) | nib(h[2 * i + 1]));
  return o;
}
static std::array<uint8_t, 48> mk48(uint8_t b) {
  std::array<uint8_t, 48> o{};
  o.fill(b);
  return o;
}

int main() {
  std::array<uint8_t, 64> seed{};
  seed.fill(0x11);
  const std::array<uint8_t, 48> vk = derive_vault_key(seed);
  const std::array<uint8_t, 48> want = hex48(kat_field("vault_key"));
  if (vk != want) {
    std::fprintf(stderr, "vault_key real-h2 KAT MISMATCH — vendored h2 or serialization drifted\n got:  ");
    for (auto b : vk)
      std::fprintf(stderr, "%02x", b);
    std::fprintf(stderr, "\n");
    return 1;
  }
  std::array<uint8_t, 48> aseed{};
  specie_derive_seed(seed.data(), 0, 0, 0, aseed.data());
  assert(aseed == hex48(kat_field("address_seed_hex")));

  std::array<uint8_t, 64> seed2 = seed;
  seed2[32] ^= 0x01;
  assert(derive_vault_key(seed2) != vk && "vault_key must depend on bip39[32:64]");

  const VaultScope scope{seed_fingerprint(seed), Network::Regtest, 0};
  VaultContent vc;

  vc.writer = VaultWriter{"test-writer", 1};
  Binding b;
  b.dig = mk48(0x5a);
  b.replay.version = 1;
  b.replay.fee_max = 100;
  b.replay.inputs.push_back(mk48(0x2a));
  TxOut o;
  o.owner = mk48(0x3b);
  o.salt = mk48(0x4c);
  b.replay.outputs.push_back(o);
  vc.bindings[Path{0, 3}] = b;

  const std::vector<uint8_t> blob = Vault::seal(vk, scope, vc);
  auto got = Vault::open(vk, scope, blob);
  assert(got && got->bindings.size() == 1 && "seal/open round-trips under the real vault key");
  assert(got->bindings.at(Path{0, 3}).dig == b.dig);

  std::array<uint8_t, 48> vk_wrong = vk;
  vk_wrong[0] ^= 0x01;
  assert(!Vault::open(vk_wrong, scope, blob) && "wrong key must fail AEAD open");

  std::vector<uint8_t> tampered = blob;
  tampered[tampered.size() / 2] ^= 0x01;
  assert(!Vault::open(vk, scope, tampered) && "tampered blob must fail AEAD open");

  std::printf("OK\n");
  return 0;
}
