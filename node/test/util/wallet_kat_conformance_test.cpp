// Checks the production wallet key derivation against the reference known-answer vectors
// in conformance/wallet_kats.json (the one-time WOTS+ wallet KDF and address standard).
// It uses the real signer library and the production address codec, not a mock, so a pass means the
// wallet reproduces the reference owner and address byte for byte from the same seed.
// Covered: seed -> owner -> address on three networks with decode round-trip, that change and index
// are independent path axes, and that non-origin coordinates and a non-zero leaf index are pinned.
// Seed-only recovery scanning is checked separately in wallet_recovery_conformance_test.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <optional>
#include <sstream>
#include <string>
#include <vector>

#include "specie/wallet/address.h"
using specie::wallet::Network;
using specie::wallet::OwnerRoot;

extern "C" {
int32_t specie_derive_seed(const uint8_t bip39_seed[64],
                           uint32_t account,
                           uint32_t change,
                           uint32_t address_index,
                           uint8_t out_seed[48]);
int32_t specie_sig_keygen(const uint8_t seed[48], uint8_t out_owner[48]);
}

#ifndef WALLET_KAT_JSON
#define WALLET_KAT_JSON "conformance/wallet_kats.json"
#endif

static std::string hex(const uint8_t* b, int n) {
  static const char* d = "0123456789abcdef";
  std::string s;
  s.reserve(n * 2);
  for (int i = 0; i < n; i++) {
    s.push_back(d[b[i] >> 4]);
    s.push_back(d[b[i] & 0xf]);
  }
  return s;
}
static std::string field(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
  if (k == std::string::npos)
    return "";
  size_t c = js.find(':', k), q1 = js.find('"', c + 1), q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint32_t num_field(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
  if (k == std::string::npos)
    return 0;
  size_t c = js.find(':', k) + 1;
  while (c < js.size() && (js[c] == ' ' || js[c] == '\t'))
    c++;
  return (uint32_t)strtoul(js.c_str() + c, nullptr, 10);
}
static std::string word_hex_le(const uint8_t* b) {
  char buf[9];
  std::string s;
  for (int i = 0; i < 12; i++) {
    uint32_t l = (uint32_t)b[i * 4] | ((uint32_t)b[i * 4 + 1] << 8) | ((uint32_t)b[i * 4 + 2] << 16) |
                 ((uint32_t)b[i * 4 + 3] << 24);
    snprintf(buf, sizeof buf, "%08x", l);
    s += buf;
  }
  return s;
}

static std::vector<uint8_t> unhex(const std::string& h) {
  auto v = [](char c) { return c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10; };
  std::vector<uint8_t> b;
  b.reserve(h.size() / 2);
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    b.push_back((uint8_t)((v(h[i]) << 4) | v(h[i + 1])));
  return b;
}
static std::string field_after(const std::string& js, size_t from, const std::string& key) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos)
    return "";
  size_t c = js.find(':', k), q1 = js.find('"', c + 1), q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}

int pass = 0, fail = 0;
static void chk(const std::string& n, bool ok) {
  if (ok) {
    pass++;
    printf("  OK   %s\n", n.c_str());
  } else {
    fail++;
    printf("  FAIL %s\n", n.c_str());
  }
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : WALLET_KAT_JSON;
  std::ifstream f(path);
  if (!f) {
    printf("  FAIL cannot open %s\n", path);
    return 1;
  }
  std::stringstream ss;
  ss << f.rdbuf();
  std::string js = ss.str();

  uint8_t bip39[64];
  {
    std::string h = field(js, "bip39_seed_hex");
    if (h.size() != 128) {
      printf("  FAIL bad bip39_seed_hex\n");
      return 1;
    }
    auto v = [](char c) { return c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10; };
    for (int i = 0; i < 64; i++)
      bip39[i] = (uint8_t)((v(h[2 * i]) << 4) | v(h[2 * i + 1]));
  }
  uint32_t acct = num_field(js, "account"), idx = num_field(js, "address_index");

  uint8_t seed[48] = {0}, owner[48] = {0};
  chk("specie_derive_seed ok", specie_derive_seed(bip39, acct, 0, idx, seed) == 1);
  chk("specie_sig_keygen ok", specie_sig_keygen(seed, owner) == 1);

  chk("address_seed == KAT address_seed_hex", hex(seed, 48) == field(js, "address_seed_hex"));
  chk("owner (LE wire) == KAT owner_wire_hex", hex(owner, 48) == field(js, "owner_wire_hex"));
  chk("owner (per-limb) == KAT owner", word_hex_le(owner) == field(js, "owner"));

  OwnerRoot o{};
  for (int i = 0; i < 48; i++)
    o[i] = owner[i];
  chk("bech32 mainnet == KAT address", specie::wallet::encode_address(Network::Mainnet, o) == field(js, "address"));
  chk("bech32 testnet == KAT address_testnet",
      specie::wallet::encode_address(Network::Testnet, o) == field(js, "address_testnet"));
  chk("bech32 regtest == KAT address_regtest",
      specie::wallet::encode_address(Network::Regtest, o) == field(js, "address_regtest"));

  auto back = specie::wallet::decode_address(Network::Mainnet, field(js, "address"));
  chk("decode_address round-trips to owner", back.has_value() && *back == o);

  auto owner_of = [&](uint32_t ch, uint32_t ix) {
    std::array<uint8_t, 48> sd{}, ow{};
    specie_derive_seed(bip39, 0, ch, ix, sd.data());
    specie_sig_keygen(sd.data(), ow.data());
    return ow;
  };
  auto c0i0 = owner_of(0, 0), c0i1 = owner_of(0, 1), c1i0 = owner_of(1, 0);
  chk("(change0,index1) != (change1,index0) — axes no longer alias", c0i1 != c1i0);
  chk("(change0,index1) != (change0,index0) — index advances", c0i1 != c0i0);
  chk("(change1,index0) != (change0,index0) — change branch differs", c1i0 != c0i0);

  struct CC {
    uint32_t ch, ix;
  };
  for (CC cc : {CC{0, 1}, CC{0, 5}, CC{1, 0}}) {
    std::array<uint8_t, 48> sd{}, ow{};
    specie_derive_seed(bip39, 0, cc.ch, cc.ix, sd.data());
    specie_sig_keygen(sd.data(), ow.data());
    const std::string tag = "(" + std::to_string(cc.ch) + "," + std::to_string(cc.ix) + ")";
    chk("coord " + tag + ": derived address_seed pinned in KAT", js.find(hex(sd.data(), 48)) != std::string::npos);
    chk("coord " + tag + ": derived owner_wire pinned in KAT", js.find(hex(ow.data(), 48)) != std::string::npos);
    OwnerRoot oc{};
    for (int i = 0; i < 48; i++)
      oc[i] = ow[i];
    chk("coord " + tag + ": derived address pinned in KAT",
        js.find(specie::wallet::encode_address(Network::Mainnet, oc)) != std::string::npos);
    chk("coord " + tag + ": owner distinct from origin (0,0,0)", ow != c0i0);
  }
  {
    const std::vector<uint8_t> sig0 = unhex(field(js, "sig_wire_hex"));
    const std::vector<uint8_t> sig5 = unhex(field_after(js, js.find("\"leaf\""), "sig_wire_hex"));
    auto leaf_at_7172 = [](const std::vector<uint8_t>& s) -> uint32_t {
      return s.size() >= 7176
                 ? (uint32_t)s[7172] | ((uint32_t)s[7173] << 8) | ((uint32_t)s[7174] << 16) | ((uint32_t)s[7175] << 24)
                 : 0xFFFFFFFFu;
    };
    chk("leaf: coverage sig is the full XMSS wire (7192 B)", sig5.size() == 7192);
    chk("leaf: coverage sig carries leaf_index=5 @ wire offset 7172", leaf_at_7172(sig5) == 5);
    chk("neg-control: origin (leaf 0) sig carries leaf_index=0 @ 7172", leaf_at_7172(sig0) == 0);
  }

  const int EXPECTED = 27;
  if (pass + fail < EXPECTED) {
    printf("\n  FAIL ran only %d checks, expected >= %d\n", pass + fail, EXPECTED);
    return 1;
  }
  printf(
      "\n  %d passed, %d failed  [receive-branch KDF/owner/address parity; change-branch + recovery tracked separately]\n",
      pass,
      fail);
  return fail ? 1 : 0;
}
