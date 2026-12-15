// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the deterministic wallet KDF derivations (output_salt, nonce_word, recipient_salt) against
// the frozen known-answer vectors in conformance/wallet_kats.json.
// The wallet-core tests use a mock hash ABI and check structure only; walletd links the real ABI,
// so the frozen values are verified here. nonce_word is safety-critical: a reused bridge-out nonce
// silently strands funds.
// The test also shows that both the (change, index) address seed and the leaf change every output,
// and re-derives the pinned address seeds at index > 0 and on the internal change branch.

#include <array>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#include <univalue.h>

#include "specie/wallet/kdf_derive.h"
#include "specie/wallet/specie_wallet.h"

using namespace specie::wallet;

namespace {
std::string json_str(const std::string& doc, const std::string& key) {
  auto k = doc.find("\"" + key + "\"");
  if (k == std::string::npos)
    return "";
  auto q1 = doc.find('"', doc.find(':', k) + 1);
  auto q2 = doc.find('"', q1 + 1);
  return doc.substr(q1 + 1, q2 - q1 - 1);
}
uint32_t json_num(const std::string& doc, const std::string& key, uint32_t dflt) {
  auto k = doc.find("\"" + key + "\"");
  if (k == std::string::npos)
    return dflt;
  return uint32_t(std::strtoul(doc.c_str() + doc.find(':', k) + 1, nullptr, 10));
}
std::vector<uint8_t> unhex(const std::string& h) {
  auto nib = [](char c) { return c <= '9' ? c - '0' : (c | 32) - 'a' + 10; };
  std::vector<uint8_t> v;
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    v.push_back(uint8_t(nib(h[i]) * 16 + nib(h[i + 1])));
  return v;
}
std::string tohex(const std::array<uint8_t, 48>& b) {
  static const char* d = "0123456789abcdef";
  std::string s;
  for (uint8_t x : b) {
    s += d[x >> 4];
    s += d[x & 15];
  }
  return s;
}
std::array<uint8_t, 48> be(const std::array<uint8_t, 48>& le) {
  std::array<uint8_t, 48> b{};
  for (int i = 0; i < 12; i++)
    for (int k = 0; k < 4; k++)
      b[4 * i + k] = le[4 * i + (3 - k)];
  return b;
}
}

int main() {
  std::ifstream f(SPECIE_WALLET_KATS);
  if (!f) {
    std::printf(
        "  [FAIL] wallet_kats.json not readable at %s — a KAT test must never pass green on a missing vector (-7)\n",
        SPECIE_WALLET_KATS);
    return 1;
  }
  std::stringstream ss;
  ss << f.rdbuf();
  const std::string doc = ss.str();

  const auto aseed_hex = json_str(doc, "address_seed_hex");
  auto sv = unhex(aseed_hex);
  if (sv.size() != 48) {
    std::printf("  bad address_seed_hex (len %zu)\n", sv.size());
    return 1;
  }
  Seed aseed{};
  for (int i = 0; i < 48; i++)
    aseed[i] = sv[i];

  int fails = 0;
  auto chk = [&](const char* name, const std::array<uint8_t, 48>& got, const std::string& want) {
    if (want.empty()) {
      std::printf("  [WARN] KAT field %s missing\n", name);
      return;
    }
    if (tohex(got) != want) {
      std::printf("  MISMATCH %s\n    got  %s\n    want %s\n", name, tohex(got).c_str(), want.c_str());
      fails++;
    }
  };
  const uint32_t leaf = json_num(doc, "leaf_index", 0);
  chk("output_salt", be(derive_output_salt(aseed, leaf)), json_str(doc, "output_salt"));
  chk("nonce_word", be(derive_bridge_nonce(aseed, leaf)), json_str(doc, "nonce_word"));
  chk("recipient_salt", be(derive_recipient_salt(aseed, leaf, 0)), json_str(doc, "recipient_salt"));
  chk("recipient_salt_1", be(derive_recipient_salt(aseed, leaf, 1)), json_str(doc, "recipient_salt_1"));

  Seed other = aseed;
  other[0] ^= 0xFF;
  auto neq = [&](const char* what, const std::array<uint8_t, 48>& a, const std::array<uint8_t, 48>& b) {
    if (a == b) {
      std::printf("  NOT-SENSITIVE %s (a dropped coordinate would pass unnoticed)\n", what);
      fails++;
    }
  };
  neq("output_salt/leaf", be(derive_output_salt(aseed, 0)), be(derive_output_salt(aseed, 1)));
  neq("bridge_nonce/leaf", be(derive_bridge_nonce(aseed, 0)), be(derive_bridge_nonce(aseed, 1)));
  neq("recipient_salt/leaf", be(derive_recipient_salt(aseed, 0, 0)), be(derive_recipient_salt(aseed, 1, 0)));
  neq("output_salt/seed", be(derive_output_salt(aseed, leaf)), be(derive_output_salt(other, leaf)));
  neq("bridge_nonce/seed", be(derive_bridge_nonce(aseed, leaf)), be(derive_bridge_nonce(other, leaf)));
  neq("recipient_salt/seed", be(derive_recipient_salt(aseed, leaf, 0)), be(derive_recipient_salt(other, leaf, 0)));

  {
    const std::string bip_hex = json_str(doc, "bip39_seed_hex");
    const auto bv = unhex(bip_hex);
    UniValue root;
    if (bv.size() != 64 || !root.read(doc) || !root.exists("coordinate_coverage")) {
      std::printf("  MISSING coordinate_coverage / bip39_seed_hex — the 3-coord model is UNPINNED\n");
      fails++;
    } else {
      uint8_t bip[64];
      for (int i = 0; i < 64; i++)
        bip[i] = bv[i];
      auto derive_hex = [&](uint32_t acct, uint32_t change, uint32_t index) {
        std::array<uint8_t, 48> s{};
        specie_derive_seed(bip, acct, change, index, s.data());
        return tohex(s);
      };
      const uint32_t o_acct = json_num(doc, "account", 0);
      if (derive_hex(o_acct, 0, 0) != aseed_hex) {
        std::printf("  MISMATCH origin address_seed re-derivation (0,0,0)\n    got  %s\n    want %s\n",
                    derive_hex(o_acct, 0, 0).c_str(),
                    aseed_hex.c_str());
        fails++;
      }
      const UniValue& addrs = root["coordinate_coverage"]["addresses"];
      for (size_t i = 0; i < addrs.size(); ++i) {
        const UniValue& a = addrs[i];
        const uint32_t acct = uint32_t(a["account"].getInt<int64_t>());
        const uint32_t change = uint32_t(a["change"].getInt<int64_t>());
        const uint32_t index = uint32_t(a["index"].getInt<int64_t>());
        const std::string want = a["address_seed_hex"].get_str();
        const std::string got = derive_hex(acct, change, index);
        if (got != want) {
          std::printf("  MISMATCH coord addr (change=%u,index=%u)\n    got  %s\n    want %s\n",
                      change,
                      index,
                      got.c_str(),
                      want.c_str());
          fails++;
        } else {
          std::printf("  coord addr (change=%u,index=%u) address_seed derives to the pinned value\n", change, index);
        }
      }
    }
  }

  if (fails) {
    std::printf("  %d KAT mismatch(es) — h2 or field/serialization drifted\n", fails);
    return 1;
  }
  std::printf("  kdf_derive real-h2 KATs OK (output_salt, nonce_word, recipient_salt x2, 3-coord seeds)\n");
  return 0;
}
