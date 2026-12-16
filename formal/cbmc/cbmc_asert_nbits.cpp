// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// CBMC bounded model-checking proofs over verbatim C++ ASERT exponent/cubic-factor arithmetic
// extracted from `node/src/chainstate/pow.cpp` and verbatim `SetCompact` logic extracted from
// `node/src/bitcoin_shell/arith_uint256.cpp` + `node/src/chainstate/pow.cpp`.
//
// Proves zero UB/overflow and conformance of C++ to the stated ASERT and nBits decoding rules.
// Direct C++ <-> Rust equivalence across all 2^32 nBits values (without any hand-copied Rust
// model) is checked by `node/test/equivalence/diff_consensus/run.sh --exhaustive-nbits`.

#include "extracted_asert_nbits.hpp"

#include <cassert>
#include <cstdint>
#include <cstring>

extern "C" {
int64_t nondet_i64();
uint32_t nondet_u32();
uint16_t nondet_u16();
}

// Stated nBits compact-target decoding rule for exp <= 32 (big-endian 32-byte target).
static bool stated_nbits_rule(uint32_t n_bits, uint8_t out[32]) {
  uint32_t exp = n_bits >> 24;
  uint32_t mant = n_bits & 0x007fffffu;
  if ((n_bits & 0x00800000u) != 0 || mant == 0 || exp > 32)
    return false;
  for (int i = 0; i < 32; ++i)
    out[i] = 0;
  if (exp <= 3) {
    uint32_t shifted = mant >> (8u * (3u - exp));
    if (shifted == 0)
      return false;
    out[31] = (uint8_t)(shifted & 0xffu);
    out[30] = (uint8_t)((shifted >> 8) & 0xffu);
    out[29] = (uint8_t)((shifted >> 16) & 0xffu);
  } else {
    uint32_t byte_pos = 32u - exp;
    if (byte_pos < 32u)
      out[byte_pos] = (uint8_t)((mant >> 16) & 0xffu);
    if (byte_pos + 1u < 32u)
      out[byte_pos + 1u] = (uint8_t)((mant >> 8) & 0xffu);
    if (byte_pos + 2u < 32u)
      out[byte_pos + 2u] = (uint8_t)(mant & 0xffu);
  }
  return true;
}

void proof_asert_exponent_split() {
  int64_t exponent = nondet_i64();
  __CPROVER_assume(exponent >= -(1ll << 60) && exponent <= (1ll << 60));
  int64_t shifts = 0;
  uint16_t frac = 0;
  cpp_asert_exponent_split(exponent, shifts, frac);
  assert((__int128)shifts * 65536 + (__int128)frac == (__int128)exponent);
}

void proof_asert_cubic_factor() {
  // Cubic factor across all 65,536 uint16_t values: zero u64 overflow, range [65536, 131072],
  // and exact values at f = 0, 32768, 65535.
  uint16_t f = nondet_u16();
  uint32_t y = cpp_asert_cubic_factor(f);
  assert(y >= 65536u && y <= 131072u);
  if (f == 0)
    assert(y == 65536u);
  if (f == 32768u)
    assert(y == 92674u);
  if (f == 65535u)
    assert(y == 131071u);
}

void proof_setcompact_nbits_rule() {
  uint32_t nbits = nondet_u32();
  uint32_t exp = nbits >> 24;

  uint8_t cpp_be[32];
  bool cpp_ok = cpp_get_target_from_bits_be(nbits, cpp_be);

  uint8_t rule_be[32];
  bool rule_ok = stated_nbits_rule(nbits, rule_be);

  // For all exp <= 32, C++ SetCompact + GetTargetFromBits satisfies the stated nBits rule.
  if (exp <= 32) {
    assert(cpp_ok == rule_ok);
    if (cpp_ok) {
      for (int i = 0; i < 32; ++i)
        assert(cpp_be[i] == rule_be[i]);
    }
  } else {
    // Any non-zero C++ target with exp > 32 is >= 2^240, exceeding every powLimit (<= 2^232).
    assert(!rule_ok);
    if (cpp_ok) {
      assert(cpp_be[0] != 0 || cpp_be[1] != 0);
    }
  }
}
