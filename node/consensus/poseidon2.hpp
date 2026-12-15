// Width-16 Poseidon2 over KoalaBear (x^3 S-box, 8 full rounds, 20 partial rounds).
// It reproduces the Plonky3 permutation with the frozen round constants. The external layer is
// MDSMat4 on 4-blocks plus circulant sums; the internal layer is the diagonal-vector update.
// This width is legacy: it exists only as a frozen golden reference (permute, hash_two,
// amount_word, commitment) pinned by the Poseidon2 known-answer test, plus the width-independent
// A_MAX. Every live consensus surface uses the width-24 functions in poseidon2_w24.hpp.
#pragma once
#include "koalabear.hpp"
#include "poseidon2_constants.hpp"
namespace specie_core {
using F = KB;

static inline void apply_mat4(uint32_t* x) {
  uint32_t t01 = F::add(x[0], x[1]), t23 = F::add(x[2], x[3]);
  uint32_t t0123 = F::add(t01, t23), t01123 = F::add(t0123, x[1]), t01233 = F::add(t0123, x[3]);
  uint32_t nx3 = F::add(t01233, F::dbl(x[0]));
  uint32_t nx1 = F::add(t01123, F::dbl(x[2]));
  uint32_t nx0 = F::add(t01123, t01);
  uint32_t nx2 = F::add(t01233, t23);
  x[0] = nx0;
  x[1] = nx1;
  x[2] = nx2;
  x[3] = nx3;
}
static inline void external_linear_layer(uint32_t* s) {
  for (int b = 0; b < 16; b += 4)
    apply_mat4(s + b);
  uint32_t sums[4];
  for (int k = 0; k < 4; k++)
    sums[k] = F::add(F::add(s[k], s[4 + k]), F::add(s[8 + k], s[12 + k]));
  for (int i = 0; i < 16; i++)
    s[i] = F::add(s[i], sums[i % 4]);
}
static inline void internal_linear_layer(uint32_t* s) {
  uint32_t part = 0;
  for (int i = 1; i < 16; i++)
    part = F::add(part, s[i]);
  uint32_t full = F::add(part, s[0]);
  s[0] = F::sub(part, s[0]);
  uint32_t z = full;
  s[1] = F::add(s[1], z);
  s[2] = F::add(F::dbl(s[2]), z);
  s[3] = F::add(F::halve(s[3]), z);
  s[4] = F::add(F::add(z, F::dbl(s[4])), s[4]);
  s[5] = F::add(z, F::dbl(F::dbl(s[5])));
  s[6] = F::sub(z, F::halve(s[6]));
  s[7] = F::sub(z, F::add(F::dbl(s[7]), s[7]));
  s[8] = F::sub(z, F::dbl(F::dbl(s[8])));
  s[9] = F::add(F::div2exp(s[9], 8), z);
  s[10] = F::add(F::div2exp(s[10], 3), z);
  s[11] = F::add(F::div2exp(s[11], 24), z);
  s[12] = F::sub(z, F::div2exp(s[12], 8));
  s[13] = F::sub(z, F::div2exp(s[13], 3));
  s[14] = F::sub(z, F::div2exp(s[14], 4));
  s[15] = F::sub(z, F::div2exp(s[15], 24));
}
// In-place width-16 Poseidon2 permutation.
static inline void permute(uint32_t* s) {
  external_linear_layer(s);
  for (int k = 0; k < 4; k++) {
    for (int i = 0; i < 16; i++)
      s[i] = F::cube(F::add(s[i], RC_BEG[k][i]));
    external_linear_layer(s);
  }
  for (int k = 0; k < 20; k++) {
    s[0] = F::cube(F::add(s[0], RC_PART[k]));
    internal_linear_layer(s);
  }
  for (int k = 0; k < 4; k++) {
    for (int i = 0; i < 16; i++)
      s[i] = F::cube(F::add(s[i], RC_END[k][i]));
    external_linear_layer(s);
  }
}

static inline void hash_two(const uint32_t* a, const uint32_t* b, uint32_t* out) {
  uint32_t s[16];
  for (int i = 0; i < 8; i++) {
    s[i] = a[i];
    s[8 + i] = b[i];
  }
  permute(s);
  for (int i = 0; i < 8; i++)
    out[i] = s[i];
}
// Consensus upper bound on a single amount, 2^32-1.
static const uint64_t A_MAX = (1ull << 32) - 1;
// Legacy golden only: it masks amounts above A_MAX. The live encoder
// amount_word_12 in poseidon2_w24.hpp aborts instead.
// Legacy width-16 two-limb amount encoding; masks out-of-range amounts, so reference-only.
static inline void amount_word(uint64_t amount, uint32_t* w) {
  for (int i = 0; i < 8; i++)
    w[i] = 0;
  w[0] = (uint32_t)(amount & 0xFFFF);
  w[1] = (uint32_t)((amount >> 16) & 0xFFFF);
}
static inline void commitment(uint64_t amount, const uint32_t* owner, const uint32_t* salt, uint32_t* out) {
  uint32_t aw[8], inner[8];
  amount_word(amount, aw);
  hash_two(aw, owner, inner);
  hash_two(inner, salt, out);
}
}
