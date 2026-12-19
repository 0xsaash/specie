// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the canonical wallet-level keyed MAC (spec §6).
// Appending then verify-stripping round-trips; a wrong seed, tampered body, flipped MAC byte or
// truncation fails verification, and on failure the buffer is left untouched so the caller can
// take a distinct error path. Every safety-critical wallet file relies on this primitive, so a
// regression here weakens the whole anti-forgery layer.

#include "specie/wallet/wallet_mac.h"

#include "specie/wallet/binding.h"
#include "specie/wallet/signer.h"
#include "specie/wallet/secure_wipe.h"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <stdexcept>
#include <vector>

using namespace specie::wallet;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

static Seed seed_a(const Path& p) {
  Seed s{};
  s.fill(0x11);
  s[0] = uint8_t(p.change + p.index + p.leaf);
  return s;
}
static Seed seed_b(const Path& p) {
  Seed s{};
  s.fill(0x22);
  s[0] = uint8_t(p.change + p.index + p.leaf);
  return s;
}

int main() {
  std::function<Seed(const Path&)> A = seed_a, B = seed_b;

  {
    std::vector<uint8_t> body = {'h', 'e', 'l', 'l', 'o', 0, 1, 2, 3, 4};
    const std::vector<uint8_t> original = body;
    wallet_mac_append(body, A);
    Check(body.size() == original.size() + WALLET_MAC_LEN, "append adds exactly WALLET_MAC_LEN bytes");
    const bool ok = wallet_mac_verify_strip(body, A);
    Check(ok, "verify_strip accepts a MAC made with the same seed");
    Check(body == original, "verify_strip restores the exact original body");
  }

  {
    std::vector<uint8_t> body = {9, 8, 7, 6, 5};
    wallet_mac_append(body, A);
    const std::vector<uint8_t> before = body;
    const bool ok = wallet_mac_verify_strip(body, B);
    Check(!ok, "verify_strip REJECTS a wrong-seed MAC");
    Check(body == before, "on failure the buffer is left UNTOUCHED (not stripped)");
  }

  {
    std::vector<uint8_t> body = {0, 0, 0, 0, 0, 0, 0, 0};
    wallet_mac_append(body, A);
    body[3] ^= 0x01;
    Check(!wallet_mac_verify_strip(body, A), "verify_strip REJECTS a tampered body");
  }

  {
    std::vector<uint8_t> body = {42};
    wallet_mac_append(body, A);
    body.back() ^= 0x80;
    Check(!wallet_mac_verify_strip(body, A), "verify_strip REJECTS a flipped MAC byte");
  }

  {
    std::vector<uint8_t> body = {1, 2, 3, 4, 5, 6};
    wallet_mac_append(body, A);
    body.pop_back();
    Check(!wallet_mac_verify_strip(body, A), "verify_strip REJECTS a truncated frame");
  }

  {
    std::vector<uint8_t> tiny(WALLET_MAC_LEN - 1, 0xAB);
    const std::vector<uint8_t> before = tiny;
    Check(!wallet_mac_verify_strip(tiny, A), "verify_strip REJECTS a buffer shorter than the MAC");
    Check(tiny == before, "sub-MAC buffer left untouched");
  }

  {
    std::vector<uint8_t> body;
    wallet_mac_append(body, A);
    Check(body.size() == WALLET_MAC_LEN, "append over empty body = just the MAC");
    const bool ok = wallet_mac_verify_strip(body, A);
    Check(ok && body.empty(), "verify_strip of a MAC-only frame returns an empty body");
  }

  Check(wallet_mac_key(A) == wallet_mac_key(A), "wallet_mac_key is deterministic per seed");
  Check(wallet_mac_key(A) != wallet_mac_key(B), "distinct seeds derive distinct keys");

  {
    std::array<uint8_t, 48> scratch;
    scratch.fill(0x5a);
    try {
      ScopeWipe guard(scratch);
      throw std::runtime_error("interrupted operation");
    } catch (const std::runtime_error&) {
      Check(std::all_of(scratch.begin(), scratch.end(), [](auto byte) { return byte == 0; }),
            "the scope guard clears secret bytes during exception unwinding");
    }
  }

  {
    // Fixed records for seed_a and plaintext {1, 2, 3, 4} pin the on-disk derivation labels.
    const std::vector<uint8_t> plaintext{1, 2, 3, 4};
    std::vector<uint8_t> authenticated{0x01, 0x02, 0x03, 0x04, 0x5d, 0x12, 0x00, 0xb5, 0x50, 0xbb, 0x2e, 0xae,
                                       0xa4, 0xd3, 0xd7, 0xf5, 0xc9, 0x30, 0x73, 0xcd, 0xf3, 0x9b, 0x35, 0xe2,
                                       0x18, 0xe9, 0xe7, 0x60, 0xa1, 0x8c, 0x55, 0x30, 0x97, 0x1a, 0x71, 0xb0};
    Check(wallet_mac_verify_strip(authenticated, A) && authenticated == plaintext, "open the fixed wallet MAC record");
    const std::vector<uint8_t> sealed{0xc3, 0x41, 0xa3, 0x6b, 0xe8, 0x9c, 0xc9, 0x4b, 0xad, 0x86, 0xd1,
                                      0xbc, 0x30, 0xf3, 0x52, 0xb7, 0x96, 0x5c, 0x4a, 0xf8, 0x2a, 0xd4,
                                      0xf5, 0x8b, 0xcc, 0x5e, 0x0b, 0xbc, 0x4e, 0x71, 0x80, 0x2d, 0x8c,
                                      0x8f, 0xba, 0xa3, 0xaa, 0xa5, 0x26, 0x03, 0x7a, 0x73, 0xf0, 0x9d};
    std::vector<uint8_t> journal_header{'S', 'P', 'C', 'B', 'I', 'N', 'D', 'E'};
    journal_header.resize(40, 0x33);
    Check(wallet_open(sealed, A, journal_header) == plaintext, "open the fixed journal seal");
    std::vector<uint8_t> tree_header{'S', 'P', 'C', 'T', 'R', 'E', 'E', 'F'};
    tree_header.resize(40, 0x33);
    tree_header.resize(48, 0);  // Address (0,0), little-endian.
    Check(!wallet_open(sealed, A, tree_header), "the tree context rejects a journal seal");
    Check(!wallet_open(wallet_seal(plaintext, A, tree_header), A, journal_header),
          "the journal context rejects a tree seal");
  }

  auto contains = [](const std::vector<uint8_t>& hay, const std::vector<uint8_t>& needle) {
    if (needle.empty() || hay.size() < needle.size())
      return false;
    for (size_t i = 0; i + needle.size() <= hay.size(); i++)
      if (std::equal(needle.begin(), needle.end(), hay.begin() + i))
        return true;
    return false;
  };
  {
    std::vector<uint8_t> secret = {'S', 'P', 'X', 'B'};
    for (int i = 0; i < 64; i++)
      secret.push_back(uint8_t(0xE0 + (i & 0x1f)));
    const std::vector<uint8_t> sealed = wallet_seal(secret, A);

    auto opened = wallet_open(sealed, A);
    Check(opened.has_value() && *opened == secret, "wallet_seal/open round-trips the exact plaintext");
    Check(!contains(sealed, secret), "the sealed blob does NOT contain the plaintext secret (encrypted)");
    Check(!contains(sealed, {'S', 'P', 'X', 'B'}), "not even the state's 'SPXB' marker leaks into the seal");
    Check(sealed.size() > secret.size(), "sealed is nonce(24)+tag(16) larger than the plaintext");
    Check(!wallet_open(sealed, B).has_value(), "wallet_open REJECTS a blob sealed under a different seed");
    {
      std::vector<uint8_t> t = sealed;
      t.back() ^= 0x01;
      Check(!wallet_open(t, A).has_value(), "wallet_open REJECTS a tampered ciphertext");
    }
    Check(!wallet_open(secret, A).has_value(), "wallet_open REJECTS a cleartext (unsealed / pre-encryption) body");
    Check(wallet_seal(secret, A) != sealed, "each seal uses a fresh nonce (ciphertexts differ)");
  }

  {
    const std::vector<uint8_t> pt = {1, 2, 3, 4, 5, 6, 7, 8};
    const std::vector<uint8_t> aadA = {'a', 'a', 'd', 0, 0, 0, 0};
    const std::vector<uint8_t> aadB = {'a', 'a', 'd', 1, 0, 0, 0};
    const std::vector<uint8_t> sealed = wallet_seal(pt, A, aadA);
    auto ok = wallet_open(sealed, A, aadA);
    Check(ok.has_value() && *ok == pt, "seal/open round-trips WITH the matching AAD");
    Check(!wallet_open(sealed, A, aadB).has_value(), "AAD mismatch -> open FAILS (body bound to its context)");
    Check(!wallet_open(sealed, A).has_value(), "no AAD when one was sealed in -> open FAILS");
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
