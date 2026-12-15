// Differential check of the C++ one-time WOTS+ verifier (wots.hpp) against
// conformance/xmss_signature_kats.json#wots_leaf.
// The test rebuilds the deterministic keypair used by the Rust conformance generator, then requires
// keygen to reproduce the pinned owner and sign to reproduce the pinned wire signature byte for byte.
// It checks that verify accepts, that tampered owner, message, signature, seed and truncated inputs
// are rejected, and that a non-canonical limb (>= p) is rejected at parse time.
// It also checks sign/verify on arbitrary keypairs and the limb canonicalization rule of
// word_from_bytes_checked. The KAT is read at run time, so a regeneration needs no edit here.
//
//   c++ -std=c++17 -O2 check_wots.cpp -o /tmp/check_v3_wots && /tmp/check_v3_wots
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#include "wots.hpp"
#include "wallet_abi.hpp"
using namespace specie_wots;

static std::string hex(const std::vector<uint8_t>& b) {
  static const char* d = "0123456789abcdef";
  std::string s;
  s.reserve(b.size() * 2);
  for (uint8_t x : b) {
    s.push_back(d[x >> 4]);
    s.push_back(d[x & 0xf]);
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
static std::string field(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
  if (k == std::string::npos)
    return "";
  size_t c = js.find(':', k), q1 = js.find('"', c + 1), q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
// spec: def:word
static std::vector<uint8_t> word_le(const W12& w) {
  std::vector<uint8_t> b;
  for (int i = 0; i < 12; i++)
    for (int k = 0; k < 4; k++)
      b.push_back((uint8_t)(w[i] >> (8 * k)));
  return b;
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/xmss_signature_kats.json";
  std::ifstream f(path);
  if (!f) {
    printf("  FAIL cannot open KAT %s\n", path);
    return 1;
  }
  std::stringstream ss;
  ss << f.rdbuf();
  std::string js = ss.str();
  const size_t section = js.find("\"wots_leaf\"");
  if (section == std::string::npos) {
    printf("  FAIL wots_leaf section missing\n");
    return 1;
  }
  js = js.substr(section);

  std::string owner_hex = field(js, "owner_wire_hex");
  std::string msg_hex = field(js, "message_wire_hex");
  std::string sig_hex = field(js, "sig_wire_hex");
  if (owner_hex.size() != 96 || msg_hex.size() != 96 || sig_hex.size() != (size_t)(CHAINS * 48 + KP * 4) * 2) {
    printf("  FAIL KAT missing/short fields (owner=%zu msg=%zu sig=%zu)\n",
           owner_hex.size(),
           msg_hex.size(),
           sig_hex.size());
    return 1;
  }
  std::vector<uint8_t> owner_b = unhex(owner_hex), msg_b = unhex(msg_hex);

  int pass = 0, fail = 0;
  auto chk = [&](const char* n, bool ok) {
    if (ok) {
      pass++;
      printf("  OK   %s\n", n);
    } else {
      fail++;
      printf("  FAIL %s\n", n);
    }
  };

  std::array<W12, CHAINS> sk;
  for (int i = 0; i < CHAINS; i++)
    for (int j = 0; j < 12; j++)
      sk[i][j] = (uint32_t)i * 131u + (uint32_t)j * 17u + 1u;
  KpSeed kp;
  for (int i = 0; i < KP; i++)
    kp[i] = (uint32_t)i * 7u + 3u;
  Keypair kpr = keygen(sk, kp);

  W12 msg_w;
  for (int i = 0; i < 12; i++)
    msg_w[i] = (uint32_t)i * 13u + 7u;
  chk("message Word LE == KAT message_wire_hex", hex(word_le(msg_w)) == msg_hex);

  chk("keygen owner == KAT owner_wire_hex", hex(word_le(kpr.owner)) == owner_hex);

  auto digits = message_digits(msg_w);
  Signature sig = sign(kpr, digits);
  std::vector<uint8_t> sig_wire = serialize(sig);
  chk("sign wire length == 6404", sig_wire.size() == (size_t)(CHAINS * 48 + KP * 4));
  chk("sign wire-sig == KAT sig_wire_hex (byte-identical)", hex(sig_wire) == sig_hex);

  auto verify_wire =
      [&](const std::vector<uint8_t>& wire, const std::vector<uint8_t>& owner32, const std::vector<uint8_t>& msg32) {
        Signature s;
        if (!deserialize(wire, s))
          return false;
        W12 owner{};
        for (int i = 0; i < 12; i++) {
          uint32_t v = 0;
          for (int k = 0; k < 4; k++)
            v |= (uint32_t)owner32[4 * i + k] << (8 * k);
          owner[i] = v;
        }
        W12 seed{};
        for (int i = 0; i < 12; i++) {
          uint32_t v = 0;
          for (int k = 0; k < 4; k++)
            v |= (uint32_t)msg32[4 * i + k] << (8 * k);
          seed[i] = v;
        }
        return verify(owner, s, message_digits(seed));
      };
  chk("verify(owner, msg, sig) accepts", verify_wire(sig_wire, owner_b, msg_b));

  {
    auto s = sig_wire;
    s[500] ^= 1;
    chk("flip_sig_byte_500 -> reject", !verify_wire(s, owner_b, msg_b));
  }
  {
    auto o = owner_b;
    o[0] ^= 1;
    chk("wrong_owner (compression binding) -> reject", !verify_wire(sig_wire, o, msg_b));
  }
  {
    auto m = msg_b;
    m[0] ^= 1;
    chk("wrong_message -> reject", !verify_wire(sig_wire, owner_b, m));
  }
  {
    auto s = sig_wire;
    s[CHAINS * 48] ^= 1;
    chk("tamper_kp_seed (kp_seed[0] limb0) -> reject", !verify_wire(s, owner_b, msg_b));
  }
  {
    auto s = sig_wire;
    s.pop_back();
    chk("truncated_sig -> reject", !verify_wire(s, owner_b, msg_b));
  }
  {
    auto s = sig_wire;
    const uint32_t P = specie_core::KB::P;
    for (int b = 0; b < 4; b++)
      s[b] = (uint8_t)(P >> (8 * b));
    Signature t;
    chk("non_canonical_limb -> reject AT PARSE", !deserialize(s, t));
  }
  {
    auto s = sig_wire;
    const uint32_t P = specie_core::KB::P;
    for (int b = 0; b < 4; b++)
      s[CHAINS * 48 + b] = (uint8_t)(P >> (8 * b));
    Signature t;
    chk("non_canonical kp_seed limb -> reject AT PARSE", !deserialize(s, t));
  }
  {
    auto s = sig_wire;
    s.push_back(0);
    Signature t;
    chk("over-long sig (size + 1) -> reject AT PARSE", !deserialize(s, t));
  }

  bool rnd_ok = true;
  for (uint32_t t = 1; t <= 4; t++) {
    std::array<W12, CHAINS> sk2;
    for (int i = 0; i < CHAINS; i++)
      for (int j = 0; j < 12; j++)
        sk2[i][j] = t * 977u + (uint32_t)i * 41u + (uint32_t)j * 3u + 1u;
    KpSeed kp2;
    for (int i = 0; i < KP; i++)
      kp2[i] = t * 19u + (uint32_t)i + 1u;
    Keypair k2 = keygen(sk2, kp2);
    W12 m{};
    for (int i = 0; i < 12; i++)
      m[i] = t * 23u + (uint32_t)i;
    auto d2 = message_digits(m);
    Signature s2 = sign(k2, d2);
    if (!verify(k2.owner, s2, d2))
      rnd_ok = false;
    Signature bad = s2;
    bad.sigma[7][0] ^= 1u;
    if (verify(k2.owner, bad, d2))
      rnd_ok = false;
  }
  chk("random-keypair keygen/sign/verify self-consistent + tamper fails", rnd_ok);

  {
    using specie_wallet_abi::KB_P;
    bool canon_ok = true;
    uint8_t canon[48] = {0};
    uint32_t cl[12] = {0, 1, 2, KB_P - 1, 7, 8, 9, 10, 11, 12, 13, 14};
    for (int i = 0; i < 12; i++)
      for (int b = 0; b < 4; b++)
        canon[4 * i + b] = (uint8_t)(cl[i] >> (8 * b));
    specie_wallet_abi::W12 w;
    if (!specie_wallet_abi::word_from_bytes_checked(canon, w))
      canon_ok = false;
    for (uint32_t badlimb : {KB_P, KB_P + 1u, 0xffffffffu}) {
      uint8_t bad[48] = {0};
      for (int b = 0; b < 4; b++)
        bad[b] = (uint8_t)(badlimb >> (8 * b));
      specie_wallet_abi::W12 o;
      if (specie_wallet_abi::word_from_bytes_checked(bad, o))
        canon_ok = false;
    }
    {
      uint8_t bad[48] = {0};
      for (int b = 0; b < 4; b++)
        bad[4 * 11 + b] = (uint8_t)(KB_P >> (8 * b));
      specie_wallet_abi::W12 o;
      if (specie_wallet_abi::word_from_bytes_checked(bad, o))
        canon_ok = false;
    }
    chk("word_from_bytes_checked accepts canonical, rejects limb >= p (matches Rust)", canon_ok);
  }

  printf("==== wots.hpp (one-time WOTS+) vs conformance/xmss_signature_kats.json#wots_leaf: %d ok, %d fail ====\n",
         pass,
         fail);
  return fail == 0 ? 0 : 1;
}
