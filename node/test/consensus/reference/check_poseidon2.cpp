// Known-answer test for the C++ Poseidon2-KoalaBear (width 16) permutation and its users.
// Reproduces the frozen golden vectors bit-for-bit for the permutation, hash_two and the coin
// commitment. A failure means the C++ port has diverged from the Plonky3/Rust implementation.
#include <cstdio>
#include "poseidon2.hpp"
using namespace specie_core;
int main() {
  int pass = 0, fail = 0;
  if (N_VEC < 4 || N_HT < 1 || N_CM < 1) {
    printf("  FAIL golden vector counts too small: N_VEC=%d (need >= 4) N_HT=%d (need >= 1) N_CM=%d (need >= 1)\n",
           N_VEC,
           N_HT,
           N_CM);
    fail++;
  }
  for (int v = 0; v < N_VEC; v++) {
    uint32_t s[16];
    for (int i = 0; i < 16; i++)
      s[i] = VEC_IN[v][i];
    permute(s);
    bool ok = true;
    for (int i = 0; i < 16; i++)
      if (s[i] != VEC_OUT[v][i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   %s\n", VEC_NAME[v]);
    } else {
      fail++;
      printf("  FAIL %s\n    got[0..3]: %08X %08X %08X\n    exp[0..3]: %08X %08X %08X\n",
             VEC_NAME[v],
             s[0],
             s[1],
             s[2],
             VEC_OUT[v][0],
             VEC_OUT[v][1],
             VEC_OUT[v][2]);
    }
  }

  for (int v = 0; v < N_HT; v++) {
    uint32_t o[8];
    hash_two(HT_A[v], HT_B[v], o);
    bool ok = true;
    for (int i = 0; i < 8; i++)
      if (o[i] != HT_OUT[v][i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   hash_two[%d]\n", v);
    } else {
      fail++;
      printf("  FAIL hash_two[%d]\n", v);
    }
  }
  for (int v = 0; v < N_CM; v++) {
    uint32_t o[8];
    commitment(CM_AMOUNT[v], CM_OWNER[v], CM_SALT[v], o);
    bool ok = true;
    for (int i = 0; i < 8; i++)
      if (o[i] != CM_OUT[v][i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   commitment(amount=%llu)\n", (unsigned long long)CM_AMOUNT[v]);
    } else {
      fail++;
      printf("  FAIL commitment(amount=%llu)\n", (unsigned long long)CM_AMOUNT[v]);
    }
  }
  printf("==== C++ Poseidon2-KoalaBear vs frozen golden: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
