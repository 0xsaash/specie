// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Gate for the native C++ wallet signer (specie_signer) through its C ABI.
// The production scheme is XMSS-root with a 7192-byte signature wire; one-time WOTS+ is its leaf
// primitive. Both run under rulesVersion 1, which identifies the consensus ruleset, not the scheme.
// Two parts:
//   (a) specie_wots_verify reproduces the frozen WOTS+ leaf vector in
//       conformance/xmss_signature_kats.json: one positive case and five named negatives.
//   (b) signer round trip: keygen gives the owner root, sign gives a 7192-byte wire, verify
//       accepts it; signing is deterministic; tampered or wrong-owner signatures are rejected.
// The conformance vector is not seed-derived, so signer correctness is gated by the round trip
// through the node's own verifier.

#include "specie/wallet/specie_wallet.h"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {

constexpr size_t WOTS_LEAF_BYTES = 6404;
constexpr size_t XMSS_SIG_BYTES = 7192;

std::string slurp(const char* path) {
  std::ifstream f(path);
  if (!f) {
    std::fprintf(stderr, "FATAL: cannot open %s\n", path);
    std::exit(2);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}

std::string json_str(const std::string& doc, const std::string& key) {
  auto k = doc.find("\"" + key + "\"");
  if (k == std::string::npos) {
    std::fprintf(stderr, "FATAL: key %s missing\n", key.c_str());
    std::exit(2);
  }
  auto colon = doc.find(':', k);
  auto q1 = doc.find('"', colon + 1);
  auto q2 = doc.find('"', q1 + 1);
  return doc.substr(q1 + 1, q2 - q1 - 1);
}

std::vector<uint8_t> unhex(const std::string& h) {
  std::vector<uint8_t> b;
  b.reserve(h.size() / 2);
  auto nib = [](char c) -> int {
    if (c >= '0' && c <= '9')
      return c - '0';
    if (c >= 'a' && c <= 'f')
      return c - 'a' + 10;
    if (c >= 'A' && c <= 'F')
      return c - 'A' + 10;
    return -1;
  };
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    b.push_back(uint8_t(nib(h[i]) * 16 + nib(h[i + 1])));
  return b;
}

int failures = 0;
void check(bool ok, const char* what) {
  std::printf("  [%s] %s\n", ok ? "PASS" : "FAIL", what);
  if (!ok)
    ++failures;
}

}

int main() {
  const std::string all_signatures = slurp(SIGNATURE_KAT_JSON);
  const size_t section = all_signatures.find("\"wots_leaf\"");
  if (section == std::string::npos) {
    std::fprintf(stderr, "wots_leaf section missing\n");
    return 1;
  }
  const std::string doc = all_signatures.substr(section);

  {
    uint8_t a[48]{}, b[48]{}, o1[48]{}, o2[48]{}, c[48]{};
    a[0] = 1;
    b[0] = 2;
    check(specie_hash_h2(a, b, o1) == 1 && specie_hash_h2(a, b, o2) == 1 && std::memcmp(o1, o2, 48) == 0,
          "specie_hash_h2 deterministic");
    check(specie_hash_h2(b, a, c) == 1 && std::memcmp(o1, c, 48) != 0, "specie_hash_h2 order matters");
    uint8_t owner[48]{}, salt[48]{}, com[48]{}, com2[48]{};
    owner[0] = 0x20;
    salt[0] = 0x55;
    check(specie_commit(100, owner, salt, com) == 1, "specie_commit rc == 1");
    check(specie_commit(101, owner, salt, com2) == 1 && std::memcmp(com, com2, 48) != 0, "specie_commit binds amount");
    uint8_t bip39[64];
    for (int i = 0; i < 64; ++i)
      bip39[i] = uint8_t(i + 1);
    uint8_t s00a[48], s00b[48], s01[48];
    check(specie_derive_seed(bip39, 0, 0, 0, s00a) == 1 && specie_derive_seed(bip39, 0, 0, 0, s00b) == 1 &&
              std::memcmp(s00a, s00b, 48) == 0,
          "derive_seed deterministic");
    check(specie_derive_seed(bip39, 0, 0, 1, s01) == 1 && std::memcmp(s00a, s01, 48) != 0,
          "derive_seed distinct per address index");
  }

  const auto owner = unhex(json_str(doc, "owner_wire_hex"));
  const auto msg = unhex(json_str(doc, "message_wire_hex"));
  const auto sig = unhex(json_str(doc, "sig_wire_hex"));
  check(owner.size() == 48 && msg.size() == 48, "vector owner/message are 48 B Words");
  check(sig.size() == WOTS_LEAF_BYTES, "vector sig is 6404 B (sigma[133] + kp[5])");
  check(specie_wots_verify(owner.data(), msg.data(), sig.data(), sig.size()) == 1,
        "specie_wots_verify accepts the conformance vector");
  {
    auto s = sig;
    s[500] ^= 1;
    check(specie_wots_verify(owner.data(), msg.data(), s.data(), s.size()) != 1, "flip sig byte 500 -> reject");
  }
  {
    auto o = owner;
    o[0] ^= 1;
    check(specie_wots_verify(o.data(), msg.data(), sig.data(), sig.size()) != 1, "wrong owner -> reject");
  }
  {
    auto m = msg;
    m[0] ^= 1;
    check(specie_wots_verify(owner.data(), m.data(), sig.data(), sig.size()) != 1, "wrong message -> reject");
  }
  {
    auto s = sig;
    s[6390] ^= 1;
    check(specie_wots_verify(owner.data(), msg.data(), s.data(), s.size()) != 1, "tamper kp_seed -> reject");
  }
  {
    auto s = sig;
    s.pop_back();
    check(specie_wots_verify(owner.data(), msg.data(), s.data(), s.size()) != 1, "truncated -> reject (length)");
  }

  {
    uint8_t seed[48];
    for (int i = 0; i < 48; ++i)
      seed[i] = uint8_t(i * 7 + 1);
    uint8_t m[48]{};
    m[0] = 0x2a;
    uint8_t ow[48]{}, ow2[48]{};
    check(specie_sig_keygen(seed, ow) == 1, "specie_sig_keygen rc == 1");
    check(specie_sig_keygen(seed, ow2) == 1 && std::memcmp(ow, ow2, 48) == 0, "keygen deterministic");
    size_t n = 0;
    check(specie_sig_sign(seed, m, nullptr, &n) == 1 && n == XMSS_SIG_BYTES, "sign sizing -> 7192");
    std::vector<uint8_t> s(n);
    size_t n2 = n;
    check(specie_sig_sign(seed, m, s.data(), &n2) == 1 && n2 == XMSS_SIG_BYTES, "sign rc == 1, len 7192");
    std::vector<uint8_t> s2(n);
    size_t n3 = n;
    check(specie_sig_sign(seed, m, s2.data(), &n3) == 1 && s == s2, "sign deterministic (stateless)");
    check(specie_sig_verify(ow, m, s.data(), s.size()) == 1, "round-trip: own signature verifies (XMSS root)");
    auto bad = s;
    bad[100] ^= 1;
    check(specie_sig_verify(ow, m, bad.data(), bad.size()) != 1, "round-trip: tampered own signature rejected");
  }

  std::printf(failures ? "\nWALLET-SIGNER KAT: %d FAIL\n" : "\nWALLET-SIGNER KAT OK (0 failures)\n", failures);
  return failures ? 1 : 0;
}
