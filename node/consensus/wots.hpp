// One-time WOTS+ signature primitive (native C++ verifier, keygen and signer), a byte-identical
// port of the Rust reference. This is the leaf primitive of the signature scheme.
//
// The coin owner is the XMSS root over 2^H leaves (see xmss_w24.hpp), not a bare WOTS public key;
// each leaf is bare WOTS with its own kp_seed, so an address can be reused without a fund-loss cliff.
//
// Signatures are verified on the hot path: the node rejects an invalid signature before any proving
// work. It uses the frozen width-24 Poseidon2-KoalaBear hash (hash_two_n12, permute24).
// Tweaks (12-limb, the Poseidon2 capacity half):
//   chain step: [DOM_CHAIN, chain_index, step_index, kp_seed(5)]; pk tag: [DOM_PK, kp_seed(5), 0^6]
#pragma once
#include <array>
#include <vector>
#include <cstdint>
#include "poseidon2_w24.hpp"

namespace specie_wots {

using specie_core::W12;

using specie_core::W12_BYTES;
using specie_core::W12_LIMBS;

using KpSeed = std::array<uint32_t, 5>;

constexpr int WW = 4;
constexpr int L = WW - 1;
constexpr int CHAINS = 133;
constexpr int KP = 5;

constexpr uint32_t DOM_CHAIN = 0x574f4348;
constexpr uint32_t DOM_PK = 0x574f504b;
constexpr uint32_t DOM_DIGEST = 0x53505458;

inline W12 h2(const W12& a, const W12& b) {
  W12 o;
  specie_core::hash_two_n12(a.data(), b.data(), o.data());
  return o;
}

inline W12 chain_tweak(const KpSeed& kp, uint32_t chain_i, uint32_t step_j) {
  W12 t{};
  t[0] = DOM_CHAIN;
  t[1] = chain_i;
  t[2] = step_j;
  for (int k = 0; k < KP; k++)
    t[3 + k] = kp[k];
  return t;
}
inline W12 chain_step(const W12& x, const KpSeed& kp, uint32_t chain_i, uint32_t step_j) {
  return h2(x, chain_tweak(kp, chain_i, step_j));
}
inline W12 chain(W12 x, const KpSeed& kp, uint32_t chain_i, uint32_t from, uint32_t to) {
  for (uint32_t j = from; j < to; j++)
    x = chain_step(x, kp, chain_i, j);
  return x;
}

inline W12 pk_tag(const KpSeed& kp) {
  W12 t{};
  t[0] = DOM_PK;
  for (int k = 0; k < KP; k++)
    t[1 + k] = kp[k];
  return t;
}
inline W12 compress_pk(const std::array<W12, CHAINS>& ends, const KpSeed& kp) {
  W12 acc = ends[0];
  for (int i = 1; i < CHAINS; i++)
    acc = h2(acc, ends[i]);
  return h2(acc, pk_tag(kp));
}

// Expands a digest Word into 16 message words of 16 bits each via one permutation.
inline std::array<uint32_t, 16> expand_seed_to_message(const W12& seed) {
  uint32_t s[24] = {0};
  for (size_t i = 0; i < W12_LIMBS; i++)
    s[i] = seed[i];
  s[12] = DOM_DIGEST;
  specie_core::permute24(s);
  std::array<uint32_t, 16> msg{};
  for (int i = 0; i < 16; i++)
    msg[i] = s[i] & 0xFFFF;
  return msg;
}
// Encodes a 256-bit message as 128 base-4 digits plus a 5-digit checksum (133 chain digits).
inline std::array<uint32_t, CHAINS> digits_from_message(const std::array<uint32_t, 16>& msg) {
  constexpr int NMSG = 128, NCS = 5;
  bool bits[256];
  for (int w = 0; w < 16; w++)
    for (int b = 0; b < 16; b++)
      bits[w * 16 + b] = (msg[w] >> b) & 1;
  std::array<uint32_t, CHAINS> d{};
  uint32_t sum = 0;
  for (int i = 0; i < NMSG; i++) {
    d[i] = (uint32_t)bits[2 * i] + 2u * (uint32_t)bits[2 * i + 1];
    sum += d[i];
  }
  uint32_t cs = (uint32_t)NMSG * 3 - sum;
  for (int j = 0; j < NCS; j++) {
    d[NMSG + j] = cs % 4;
    cs /= 4;
  }
  return d;
}
inline std::array<uint32_t, CHAINS> message_digits(const W12& seed) {
  return digits_from_message(expand_seed_to_message(seed));
}

struct Signature {
  std::array<W12, CHAINS> sigma;
  KpSeed kp;
};

// This is a leaf-level check, not the consensus owner check; coin owners are XMSS roots,
// so use specie_xmss::verify for spends.
// Checks that sig compresses to the given WOTS leaf public key (not the coin owner root).
inline bool verify(const W12& leaf_pk, const Signature& sig, const std::array<uint32_t, CHAINS>& digits) {
  std::array<W12, CHAINS> ends;
  for (int i = 0; i < CHAINS; i++)
    ends[i] = chain(sig.sigma[i], sig.kp, (uint32_t)i, digits[i], (uint32_t)L);
  return compress_pk(ends, sig.kp) == leaf_pk;
}

struct Keypair {
  std::array<W12, CHAINS> sk;
  std::array<W12, CHAINS> ends;
  W12 owner;
  KpSeed kp;
};

inline Keypair keygen(const std::array<W12, CHAINS>& sk, const KpSeed& kp) {
  Keypair kpr;
  kpr.sk = sk;
  kpr.kp = kp;
  for (int i = 0; i < CHAINS; i++)
    kpr.ends[i] = chain(sk[i], kp, (uint32_t)i, 0, (uint32_t)L);
  kpr.owner = compress_pk(kpr.ends, kp);
  return kpr;
}
inline Signature sign(const Keypair& kpr, const std::array<uint32_t, CHAINS>& digits) {
  Signature s;
  s.kp = kpr.kp;
  for (int i = 0; i < CHAINS; i++)
    s.sigma[i] = chain(kpr.sk[i], kpr.kp, (uint32_t)i, 0, digits[i]);
  return s;
}

// Encodes sigma (133 Words of 48 bytes) then kp_seed (5 limbs), 6404 bytes.
inline std::vector<uint8_t> serialize(const Signature& sig) {
  std::vector<uint8_t> out;
  out.reserve(CHAINS * 48 + KP * 4);
  auto put_w = [&](const W12& w) {
    for (size_t i = 0; i < W12_LIMBS; i++)
      for (int b = 0; b < 4; b++)
        out.push_back((uint8_t)(w[i] >> (8 * b)));
  };
  for (const auto& w : sig.sigma)
    put_w(w);
  for (int k = 0; k < KP; k++)
    for (int b = 0; b < 4; b++)
      out.push_back((uint8_t)(sig.kp[k] >> (8 * b)));
  return out;
}
// Strict parse of the 6404-byte encoding; false on wrong length or a non-canonical limb.
inline bool deserialize(const std::vector<uint8_t>& buf, Signature& out) {
  if (buf.size() != (size_t)(CHAINS * 48 + KP * 4))
    return false;
  size_t p = 0;
  bool ok = true;
  auto get_w = [&]() {
    W12 w{};
    for (size_t i = 0; i < W12_LIMBS; i++) {
      uint32_t v = 0;
      for (int b = 0; b < 4; b++)
        v |= (uint32_t)buf[p++] << (8 * b);
      if (v >= specie_core::KB::P)
        ok = false;
      w[i] = v;
    }
    return w;
  };
  for (int i = 0; i < CHAINS; i++)
    out.sigma[i] = get_w();
  for (int k = 0; k < KP; k++) {
    uint32_t v = 0;
    for (int b = 0; b < 4; b++)
      v |= (uint32_t)buf[p++] << (8 * b);
    if (v >= specie_core::KB::P)
      ok = false;
    out.kp[k] = v;
  }
  return ok;
}

}
