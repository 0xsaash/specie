// SHA-256 helpers and 256-bit work arithmetic for the header Merkle mountain range.
// Provides a self-contained SHA-256 wrapper plus big-endian 256-bit add/sub/divide used to
// turn a PoW target into per-block work and to accumulate cumulative work (def:pow).

#pragma once
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include "vendor/picosha2.h"

namespace specie_mmr {

using Hash = std::array<uint8_t, 32>;

inline Hash sha256(const uint8_t* p, size_t n) {
  Hash o;
  picosha2::hash256(p, p + n, o.begin(), o.end());
  return o;
}
inline Hash sha256(const std::vector<uint8_t>& v) {
  return sha256(v.data(), v.size());
}

// spec: def:pow

namespace u256d {
inline void from_be(const Hash& b, uint64_t o[4]) {
  for (int i = 0; i < 4; i++) {
    uint64_t v = 0;
    for (int k = 0; k < 8; k++)
      v = (v << 8) | b[24 - i * 8 + k];
    o[i] = v;
  }
}
inline Hash to_be(const uint64_t x[4]) {
  Hash o{};
  for (int i = 0; i < 4; i++) {
    uint64_t v = x[i];
    for (int k = 0; k < 8; k++)
      o[24 - i * 8 + 7 - k] = (uint8_t)(v >> (8 * k));
  }
  return o;
}
inline void add(const uint64_t a[4], const uint64_t b[4], uint64_t o[4]) {
  unsigned __int128 c = 0;
  for (int i = 0; i < 4; i++) {
    unsigned __int128 s = (unsigned __int128)a[i] + b[i] + c;
    o[i] = (uint64_t)s;
    c = s >> 64;
  }
}
inline bool is_zero(const uint64_t a[4]) {
  return !a[0] && !a[1] && !a[2] && !a[3];
}
inline bool ge(const uint64_t a[4], const uint64_t b[4]) {
  for (int i = 3; i >= 0; i--) {
    if (a[i] != b[i])
      return a[i] > b[i];
  }
  return true;
}
inline void sub(const uint64_t a[4], const uint64_t b[4], uint64_t o[4]) {
  __int128 br = 0;
  for (int i = 0; i < 4; i++) {
    __int128 d = (__int128)a[i] - b[i] - br;
    if (d < 0) {
      o[i] = (uint64_t)(d + ((__int128)1 << 64));
      br = 1;
    } else {
      o[i] = (uint64_t)d;
      br = 0;
    }
  }
}
inline int bit(const uint64_t a[4], int i) {
  return (int)((a[i / 64] >> (i % 64)) & 1);
}
inline void divq(const uint64_t num[4], const uint64_t den[4], uint64_t q[4]) {
  uint64_t rem[4] = {0, 0, 0, 0};
  for (int i = 0; i < 4; i++)
    q[i] = 0;
  for (int i = 255; i >= 0; i--) {
    uint64_t carry = 0;
    for (int j = 0; j < 4; j++) {
      uint64_t nc = rem[j] >> 63;
      rem[j] = (rem[j] << 1) | carry;
      carry = nc;
    }
    rem[0] |= (uint64_t)bit(num, i);
    if (ge(rem, den)) {
      uint64_t t[4];
      sub(rem, den, t);
      for (int j = 0; j < 4; j++)
        rem[j] = t[j];
      q[i / 64] |= (uint64_t)1 << (i % 64);
    }
  }
}
}
// Work of a block for a big-endian target: floor(2^256 / (target + 1)); zero for target 0.
inline Hash work_from_target(const Hash& target_be) {
  uint64_t t[4];
  u256d::from_be(target_be, t);
  if (u256d::is_zero(t)) {
    Hash z{};
    return z;
  }
  uint64_t one[4] = {1, 0, 0, 0}, denom[4];
  u256d::add(t, one, denom);
  uint64_t nt[4];
  for (int i = 0; i < 4; i++)
    nt[i] = ~t[i];
  uint64_t q[4];
  u256d::divq(nt, denom, q);
  uint64_t w[4];
  u256d::add(q, one, w);
  return u256d::to_be(w);
}
// Adds two big-endian 256-bit work values (wrapping at 2^256).
inline Hash add_work(const Hash& cum, const Hash& work) {
  uint64_t a[4], b[4], o[4];
  u256d::from_be(cum, a);
  u256d::from_be(work, b);
  u256d::add(a, b, o);
  return u256d::to_be(o);
}

}
