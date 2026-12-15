// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Coverage-guided differential fuzzer for the hash primitives.
// Each input is reduced to canonical field elements and hashed two ways: the C++ implementation
// (specie_core::hash_two_n12, commitment_12) and the prover C ABI (specie_hash_h2, specie_commit).
// Any byte difference aborts, and libFuzzer minimizes it to the smallest divergent input.
// Built and run by ci/derust_fuzz.sh with a libFuzzer-capable clang; it links both implementations.

#include <consensus/poseidon2_w24.hpp>
#include <consensus/poseidon2.hpp>

extern "C" {
int32_t specie_hash_h2(const uint8_t* x, const uint8_t* y, uint8_t* out);
int32_t specie_commit(uint64_t amount, const uint8_t* owner, const uint8_t* salt, uint8_t* out);
}

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

namespace {
constexpr uint32_t P = specie_core::KB::P;
void LimbsToBytes(const uint32_t* w, uint8_t* p) {
  for (int i = 0; i < 12; ++i) {
    const uint32_t v = w[i];
    p[4 * i] = v & 0xff;
    p[4 * i + 1] = (v >> 8) & 0xff;
    p[4 * i + 2] = (v >> 16) & 0xff;
    p[4 * i + 3] = (uint8_t)((v >> 24) & 0xff);
  }
}
void BytesToLimbs(const uint8_t* p, uint32_t* w) {
  for (int i = 0; i < 12; ++i)
    w[i] = (uint32_t)p[4 * i] | ((uint32_t)p[4 * i + 1] << 8) | ((uint32_t)p[4 * i + 2] << 16) |
           ((uint32_t)p[4 * i + 3] << 24);
}
// Reduces each of 12 little-endian 32-bit limbs mod p, giving a canonical word.
void CanonWord(const uint8_t* in, uint8_t* out) {
  uint32_t w[12];
  for (int i = 0; i < 12; ++i) {
    uint32_t v = (uint32_t)in[4 * i] | ((uint32_t)in[4 * i + 1] << 8) | ((uint32_t)in[4 * i + 2] << 16) |
                 ((uint32_t)in[4 * i + 3] << 24);
    w[i] = v % P;
  }
  LimbsToBytes(w, out);
}
}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
  if (size < 104)
    return 0;
  uint8_t a[48], b[48];
  CanonWord(data + 8, a);
  CanonWord(data + 56, b);

  uint32_t la[12], lb[12], lo[12];
  BytesToLimbs(a, la);
  BytesToLimbs(b, lb);
  uint8_t cpp_h[48], rust_h[48];
  specie_core::hash_two_n12(la, lb, lo);
  LimbsToBytes(lo, cpp_h);
  specie_hash_h2(a, b, rust_h);
  if (std::memcmp(cpp_h, rust_h, 48) != 0) {
    std::fprintf(stderr, "DIVERGENCE: h2 C++ != Rust prover\n");
    std::abort();
  }

  uint64_t amt;
  std::memcpy(&amt, data, 8);
  amt &= 0xFFFFFFFFull;
  uint32_t ow[12], sw[12], oc[12];
  BytesToLimbs(a, ow);
  BytesToLimbs(b, sw);
  uint8_t cpp_c[48], rust_c[48];
  specie_core::commitment_12(amt, ow, sw, oc);
  LimbsToBytes(oc, cpp_c);
  specie_commit(amt, a, b, rust_c);
  if (std::memcmp(cpp_c, rust_c, 48) != 0) {
    std::fprintf(stderr, "DIVERGENCE: commit C++ != Rust prover (amt=%llu)\n", (unsigned long long)amt);
    std::abort();
  }

  return 0;
}
