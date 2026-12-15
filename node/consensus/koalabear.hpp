// KoalaBear field arithmetic (p = 2^31 - 2^24 + 1) on canonical u32 residues.
// Reference implementation used by the C++ ledger and hashing code; canonical values equal
// Plonky3's as_canonical_u32(), so results are independent of any Montgomery representation.
#pragma once
#include <cstdint>
namespace specie_core {
// Static KoalaBear operations; inputs and outputs are canonical residues below P.
struct KB {
  static constexpr uint32_t P = 0x7F000001u;
  static inline uint32_t add(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return s >= P ? s - P : s;
  }
  static inline uint32_t sub(uint32_t a, uint32_t b) { return a >= b ? a - b : (uint32_t)(a + P - b); }
  static inline uint32_t mul(uint32_t a, uint32_t b) { return (uint32_t)(((uint64_t)a * b) % P); }
  static inline uint32_t dbl(uint32_t a) { return add(a, a); }
  static inline uint32_t inv2() { return (P + 1) / 2; }
  static inline uint32_t halve(uint32_t a) { return mul(a, inv2()); }
  // Returns a * 2^{-k} in the field.
  static inline uint32_t div2exp(uint32_t a, unsigned k) {
    uint32_t f = 1, b = inv2();
    for (unsigned i = 0; i < k; i++)
      f = mul(f, b);
    return mul(a, f);
  }
  static inline uint32_t cube(uint32_t a) { return mul(mul(a, a), a); }
};
}
