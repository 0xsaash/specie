// Wallet key derivation for one-time WOTS+ keys (not consensus), the recovery standard.
// The verifier only sees the owner (the address) and the public kp_seed; how a wallet derives them
// from a BIP39 seed is an interoperability convention pinned by the wallet conformance vectors.
// Every wallet restoring the same seed must reproduce the same keys, so the map is frozen.
//
// Two stages over the consensus width-24 Poseidon2/KoalaBear hash:
//   BIP39 seed (+ account, change, index) --DOM_DRV--> address_seed (48 bytes, a canonical Word)
//   address_seed --DOM_WSK/DOM_WKP--> (sk_seed, kp_tree) --> owner root
// Per-leaf WOTS parameters come from specie_xmss::wots_kp_for_leaf, not from this derivation.
// Also derives deterministic salts, bridge nonces and the vault key, and encodes bech32m addresses.
#pragma once
#include <array>
#include <cassert>
#include <cstdint>
#include <string>
#include <vector>

#include "koalabear.hpp"
#include "wots.hpp"
#include "xmss_w24.hpp"

namespace specie_wots {
namespace wallet {

constexpr uint32_t DOM_WSK = 0x57534b30u;
constexpr uint32_t DOM_WKP = 0x574b5030u;
constexpr uint32_t DOM_DRV = 0x53445256u;
constexpr uint32_t DOM_SALT = 0x57534c30u;
constexpr uint32_t DOM_BNCE = 0x424e4345u;
constexpr uint32_t DOM_RSALT = 0x52534c30u;
constexpr uint32_t DOM_VLT = 0x564c5430u;

constexpr uint32_t CHANGE_RECEIVE = 0;
constexpr uint32_t CHANGE_INTERNAL = 1;

// Domain-tag Word: limb 0 is the tag mod p, other limbs zero.
inline W12 dom_word(uint32_t tag) {
  return W12{tag % specie_core::KB::P, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
}

// Reads 48 secret bytes as 12 little-endian limbs each reduced mod p.
inline W12 bytes_to_field_word(const std::array<uint8_t, 48>& b) {
  W12 w{};
  for (int i = 0; i < 12; i++) {
    uint32_t v = (uint32_t)b[4 * i] | ((uint32_t)b[4 * i + 1] << 8) | ((uint32_t)b[4 * i + 2] << 16) |
                 ((uint32_t)b[4 * i + 3] << 24);
    w[i] = v % specie_core::KB::P;
  }
  return w;
}

// Reads a 32-byte BIP39 seed half as 8 reduced limbs with the top 4 limbs zero.
inline W12 bip39_half_to_field_word(const std::array<uint8_t, 32>& b) {
  W12 w{};
  for (int i = 0; i < 8; i++) {
    uint32_t v = (uint32_t)b[4 * i] | ((uint32_t)b[4 * i + 1] << 8) | ((uint32_t)b[4 * i + 2] << 16) |
                 ((uint32_t)b[4 * i + 3] << 24);
    w[i] = v % specie_core::KB::P;
  }
  return w;
}

inline std::array<uint8_t, 48> word_to_bytes(const W12& w) {
  std::array<uint8_t, 48> b{};
  for (int i = 0; i < 12; i++)
    for (int k = 0; k < 4; k++)
      b[4 * i + k] = (uint8_t)(w[i] >> (8 * k));
  return b;
}

// Expands an address seed into the 133 WOTS secret chains and the 5-limb kp_seed.
inline void expand_seed(const std::array<uint8_t, 48>& address_seed, std::array<W12, CHAINS>& sk, KpSeed& kp) {
  W12 base = bytes_to_field_word(address_seed);
  W12 sk_seed = h2(base, dom_word(DOM_WSK));
  for (int i = 0; i < CHAINS; i++)
    sk[i] = h2(sk_seed, W12{(uint32_t)i, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0});
  W12 kpw = h2(base, dom_word(DOM_WKP));
  for (int i = 0; i < KP; i++)
    kp[i] = kpw[i];
}

// Derives the XMSS tree's secret seed and its 4-limb public kp_tree from an address seed.
inline void expand_seed_xmss(const std::array<uint8_t, 48>& address_seed, W12& sk_seed, specie_xmss::KpSeed& kp_tree) {
  W12 base = bytes_to_field_word(address_seed);
  sk_seed = h2(base, dom_word(DOM_WSK));
  W12 kpw = h2(base, dom_word(DOM_WKP));
  for (int i = 0; i < specie_xmss::XKP; i++)
    kp_tree[i] = kpw[i];
}

// Derives an address seed from a BIP39 seed and the path (account, change, index).
inline std::array<uint8_t, 48> derive_address_seed(const std::array<uint8_t, 64>& bip39_seed,
                                                   uint32_t account,
                                                   uint32_t change,
                                                   uint32_t address_index) {
  // Always-on checks: assert() compiles out under NDEBUG, and out-of-range
  // indices would alias two paths onto one seed.
  SPECIE_ENSURE(account < specie_core::KB::P, "derive_address_seed: account must be < p (field modulus)");
  SPECIE_ENSURE(address_index < specie_core::KB::P, "derive_address_seed: address_index must be < p");
  SPECIE_ENSURE(change <= 1, "derive_address_seed: change must be 0 (receive) or 1 (internal)");
  std::array<uint8_t, 32> lo{}, hi{};
  for (int i = 0; i < 32; i++) {
    lo[i] = bip39_seed[i];
    hi[i] = bip39_seed[32 + i];
  }
  W12 master = h2(bip39_half_to_field_word(lo), bip39_half_to_field_word(hi));
  W12 path{DOM_DRV, account, change, address_index, 0, 0, 0, 0, 0, 0, 0, 0};
  return word_to_bytes(h2(master, path));
}

// Deterministic commitment salt for an output sent to one of the wallet's own addresses.
inline W12 derive_salt(const std::array<uint8_t, 48>& address_seed, uint32_t leaf) {
  W12 base = h2(bytes_to_field_word(address_seed), dom_word(DOM_SALT));
  W12 idx{};
  idx[0] = leaf % specie_core::KB::P;
  return h2(base, idx);
}

// The leaf must be mixed in: an address is reused across leaves, and a repeated nonce
// strands the second lock's value.
// Deterministic hiding nonce for a bridge lock, unique per spent leaf.
inline W12 derive_bridge_nonce(const std::array<uint8_t, 48>& address_seed, uint32_t leaf) {
  W12 base = h2(bytes_to_field_word(address_seed), dom_word(DOM_BNCE));
  W12 idx{};
  idx[0] = leaf % specie_core::KB::P;
  return h2(base, idx);
}

// Deterministic salt for an output paid to another address, from the first input's seed and leaf.
inline W12 derive_recipient_salt(const std::array<uint8_t, 48>& address_seed_0,
                                 uint32_t leaf_0,
                                 uint32_t output_index) {
  W12 seed = h2(bytes_to_field_word(address_seed_0), dom_word(DOM_RSALT));
  W12 idx{};
  idx[0] = output_index % specie_core::KB::P;
  idx[1] = leaf_0 % specie_core::KB::P;
  return h2(seed, idx);
}

// Derives the wallet-global vault encryption key from the second half of the BIP39 seed.
inline W12 derive_vault_key(const std::array<uint8_t, 64>& bip39) {
  std::array<uint8_t, 32> half{};
  for (int i = 0; i < 32; i++)
    half[i] = bip39[32 + i];
  return h2(bip39_half_to_field_word(half), dom_word(DOM_VLT));
}

// Full one-time WOTS keypair, including owner, from an address seed.
inline Keypair keypair_from_seed(const std::array<uint8_t, 48>& address_seed) {
  std::array<W12, CHAINS> sk;
  KpSeed kp;
  expand_seed(address_seed, sk, kp);
  return keygen(sk, kp);
}

// Signs the transaction digest under the one-time key derived from address_seed.
inline Signature sign_from_seed(const std::array<uint8_t, 48>& address_seed, const W12& dig) {
  Keypair kpr = keypair_from_seed(address_seed);
  return sign(kpr, message_digits(dig));
}

constexpr char HRP_MAINNET[] = "spc";
constexpr char HRP_TESTNET[] = "tspc";
constexpr char HRP_REGTEST[] = "rspc";

inline uint32_t bech32_polymod(const std::vector<uint8_t>& values) {
  static const uint32_t GEN[5] = {0x3b6a57b2u, 0x26508e6du, 0x1ea119fau, 0x3d4233ddu, 0x2a1462b3u};
  uint32_t chk = 1;
  for (uint8_t v : values) {
    uint32_t top = chk >> 25;
    chk = ((chk & 0x01ffffffu) << 5) ^ (uint32_t)v;
    for (int i = 0; i < 5; i++)
      if ((top >> i) & 1)
        chk ^= GEN[i];
  }
  return chk;
}

inline std::vector<uint8_t> bech32_hrp_expand(const std::string& hrp) {
  std::vector<uint8_t> v;
  for (char c : hrp)
    v.push_back((uint8_t)((uint8_t)c >> 5));
  v.push_back(0);
  for (char c : hrp)
    v.push_back((uint8_t)((uint8_t)c & 31));
  return v;
}

// Encodes the owner Word's 48 bytes as a bech32m address under the given prefix.
inline std::string encode_address(const W12& owner, const std::string& hrp) {
  static const char* CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";
  auto bytes = word_to_bytes(owner);
  std::vector<uint8_t> data;
  uint32_t acc = 0;
  int bits = 0;
  for (uint8_t b : bytes) {
    acc = (acc << 8) | b;
    bits += 8;
    while (bits >= 5) {
      bits -= 5;
      data.push_back((acc >> bits) & 31);
    }
  }
  if (bits > 0)
    data.push_back((acc << (5 - bits)) & 31);
  std::vector<uint8_t> values = bech32_hrp_expand(hrp);
  values.insert(values.end(), data.begin(), data.end());
  for (int i = 0; i < 6; i++)
    values.push_back(0);
  uint32_t pm = bech32_polymod(values) ^ 0x2bc830a3u;
  std::string out = hrp + "1";
  for (uint8_t d : data)
    out.push_back(CHARSET[d]);
  for (int i = 0; i < 6; i++)
    out.push_back(CHARSET[(pm >> (5 * (5 - i))) & 31]);
  return out;
}

}
}
