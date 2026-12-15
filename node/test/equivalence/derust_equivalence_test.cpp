// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Lockstep test: the C++ consensus hash must equal the Rust prover's hash, byte for byte.
//
// The C++ ledger is the consensus authority, while the Rust prover library generates proofs over
// the same hashing. A single disagreement would make the prover prove a state the validator
// rejects, causing a chain split or dead proofs. specie_hash_h2 is the only primitive the Rust ABI
// exposes and every consensus hash composes it, so equality of h2 over canonical inputs (each limb
// below p) covers the whole hash surface. Coverage is structured: per-limb sweeps over the
// KoalaBear boundary values, symmetric all-limb edges, amount-packing boundaries for commit, and a
// large deterministic random battery (SPECIE_DERUST_N sets its size). Only canonical limbs are fed,
// because consensus deserialization rejects non-canonical words.

#include <consensus/poseidon2_w24.hpp>
#include <consensus/poseidon2.hpp>
extern "C" {
int32_t specie_hash_h2(const uint8_t* x, const uint8_t* y, uint8_t* out);
int32_t specie_commit(uint64_t amount, const uint8_t* owner, const uint8_t* salt, uint8_t* out);
}

#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

namespace {
using Word = std::array<uint8_t, 48>;
constexpr uint32_t P = specie_core::KB::P;
int g_fail = 0;
long g_checks = 0;
void Fail(const char* what) {
  std::printf("  [FAIL] %s\n", what);
  ++g_fail;
}

constexpr uint32_t kEdge[] = {0u, 1u, 2u, 0x00FFFFFFu, 0x01000000u, 0x01000001u, P - 2u, P - 1u};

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
Word FromLimbs(const uint32_t* w) {
  Word b{};
  LimbsToBytes(w, b.data());
  return b;
}

uint64_t g_state = 0x9E3779B97F4A7C15ull;
uint32_t Next() {
  g_state = g_state * 6364136223846793005ull + 1442695040888963407ull;
  return (uint32_t)(g_state >> 32);
}
uint32_t CanonLimb() {
  return Next() % P;
}
Word CanonWord() {
  uint32_t w[12];
  for (int i = 0; i < 12; ++i)
    w[i] = CanonLimb();
  return FromLimbs(w);
}

Word CppH2(const Word& a, const Word& b) {
  uint32_t la[12], lb[12], lo[12];
  BytesToLimbs(a.data(), la);
  BytesToLimbs(b.data(), lb);
  specie_core::hash_two_n12(la, lb, lo);
  return FromLimbs(lo);
}
Word RustH2(const Word& a, const Word& b) {
  Word o{};
  specie_hash_h2(a.data(), b.data(), o.data());
  return o;
}
Word CppCommit(uint64_t amt, const Word& owner, const Word& salt) {
  uint32_t ow[12], sw[12], o[12];
  BytesToLimbs(owner.data(), ow);
  BytesToLimbs(salt.data(), sw);
  specie_core::commitment_12(amt, ow, sw, o);
  return FromLimbs(o);
}
Word RustCommit(uint64_t amt, const Word& owner, const Word& salt) {
  Word o{};
  specie_commit(amt, owner.data(), salt.data(), o.data());
  return o;
}

bool Eq(const Word& a, const Word& b) {
  return std::memcmp(a.data(), b.data(), 48) == 0;
}

bool H2Eq(const Word& a, const Word& b) {
  ++g_checks;
  if (Eq(CppH2(a, b), RustH2(a, b)))
    return true;
  char m[64];
  std::snprintf(m,
                sizeof m,
                "h2 divergence (a[0]=%08x b[0]=%08x)",
                (unsigned)(a[0] | (a[1] << 8) | (a[2] << 16) | ((uint32_t)a[3] << 24)),
                (unsigned)(b[0] | (b[1] << 8) | (b[2] << 16) | ((uint32_t)b[3] << 24)));
  Fail(m);
  return false;
}
bool CommitEq(uint64_t amt, const Word& o, const Word& s) {
  ++g_checks;
  if (Eq(CppCommit(amt, o, s), RustCommit(amt, o, s)))
    return true;
  char m[64];
  std::snprintf(m, sizeof m, "commit divergence (amt=%llu)", (unsigned long long)amt);
  Fail(m);
  return false;
}
}

int main() {
  const Word zero{};
  Word allP1{};
  {
    uint32_t w[12];
    for (int i = 0; i < 12; ++i)
      w[i] = P - 1;
    allP1 = FromLimbs(w);
  }
  const Word rndA = CanonWord(), rndB = CanonWord();
  const std::array<Word, 4> operands = {zero, allP1, rndA, rndB};

  std::printf("== per-limb field-edge enumeration (24 limbs x %zu edges x %zu operands) ==\n",
              sizeof(kEdge) / sizeof(*kEdge),
              operands.size());
  for (int side = 0; side < 2; ++side) {
    for (int limb = 0; limb < 12; ++limb) {
      for (uint32_t e : kEdge) {
        uint32_t w[12] = {};
        w[limb] = e;
        const Word edged = FromLimbs(w);
        for (const Word& other : operands)
          if (!(side == 0 ? H2Eq(edged, other) : H2Eq(other, edged)))
            goto done;
      }
    }
  }
  std::printf("== symmetric all-limb edges ==\n");
  for (uint32_t e : kEdge) {
    uint32_t w[12];
    for (int i = 0; i < 12; ++i)
      w[i] = e;
    const Word all = FromLimbs(w);
    if (!H2Eq(all, all))
      goto done;
    if (!H2Eq(all, zero))
      goto done;
    if (!H2Eq(zero, all))
      goto done;
  }
  std::printf("== amount-packing boundary sweep ==\n");
  {
    const uint64_t A_MAX = (1ull << 32) - 1;
    const uint64_t amts[] = {0, 1, 2, 0xFFFF, 0x10000, 0x10001, 0xFFFF0000ull, A_MAX - 1, A_MAX};
    for (uint64_t amt : amts)
      for (const Word& o : operands)
        for (const Word& s : operands)
          if (!CommitEq(amt, o, s))
            goto done;
  }
  {
    const uint64_t A_MAX = (1ull << 32) - 1;
    const int N = std::getenv("SPECIE_DERUST_N") ? atoi(std::getenv("SPECIE_DERUST_N")) : 300000;
    std::printf("== %d random canonical h2 + commit pairs ==\n", N);
    for (int i = 0; i < N; ++i) {
      if (!H2Eq(CanonWord(), CanonWord()))
        goto done;
      if (!CommitEq(((uint64_t)Next()) & A_MAX, CanonWord(), CanonWord()))
        goto done;
    }
  }

done:
  std::printf("\nderust_equivalence: %ld comparisons, %d failure(s)\n", g_checks, g_fail);
  std::printf("%s: C++ ledger %s the Rust prover hash surface\n",
              g_fail ? "FAILED" : "OK",
              g_fail ? "DIVERGES FROM" : "is byte-identical to");
  return g_fail ? 1 : 0;
}
