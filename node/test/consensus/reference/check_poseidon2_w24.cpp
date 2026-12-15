// Known-answer test for the width-24 Poseidon2-KoalaBear primitives in C++.
// Reproduces the frozen Rust goldens bit-for-bit: the permutation, two-to-one hash, coin commitment,
// chain-separated nullifier leaf, bridge-released coin, mint commitment, Merkle root and WOTS owner.
// Also checks that a non-canonical mint selector (>= p) aborts, and that the coinbase salt reduces
// height and index to 32 bits before the field reduction, as the Rust code does.
// A failure means the C++ width-24 port has diverged from the Rust and in-circuit definitions.
#include <csignal>
#include <cstdio>
#include <sys/wait.h>
#include <unistd.h>
#include "poseidon2_w24.hpp"
using namespace specie_core;

static const uint32_t PERM_KAT[24] = {
    885130441,  546922218, 1175240730, 1935622314, 1062309103, 185816384,  719873187,  360430024,
    2080913049, 17724782,  1535732120, 1956337935, 1819756093, 1719114152, 1782133436, 608942235,
    2077051336, 167663238, 1666477095, 1448920445, 2005354615, 294307515,  1788079828, 94376649,
};
static const uint32_t W24_HT_OUT[12] = {
    885130441,
    546922218,
    1175240730,
    1935622314,
    1062309103,
    185816384,
    719873187,
    360430024,
    2080913049,
    17724782,
    1535732120,
    1956337935,
};
static const uint32_t W24_CM_OUT[12] = {
    1712046531,
    287636024,
    109958539,
    1899226788,
    188453300,
    31514205,
    1817079550,
    1482184612,
    1060181199,
    1830127990,
    1231815520,
    1191518435,
};
static const uint32_t W24_NF_V[12] = {
    1512341043,
    369038659,
    1863758731,
    832404845,
    622977394,
    1498777114,
    953209826,
    1079021428,
    1191588821,
    450387453,
    149807241,
    1302986728,
};
static const uint32_t W24_NF_LEAF[12] = {
    120327903,
    1384400196,
    1201335058,
    79091028,
    2062297106,
    1001881374,
    144550489,
    1696881505,
    2004612061,
    1099362222,
    751649538,
    1808130075,
};
static const uint32_t W24_BRIDGE_COIN[12] = {
    1376700273,
    1285905597,
    390219403,
    152452069,
    1552979675,
    450534285,
    271200644,
    1241490635,
    251814798,
    1167277231,
    780560532,
    498825604,
};
static const uint32_t W24_MINT_C[12] = {
    1830015105,
    983797749,
    2027130240,
    1110266628,
    602419691,
    578183375,
    2065679337,
    262166617,
    1067644919,
    1652251290,
    208073269,
    40888701,
};
static const uint32_t W24_MEMB_ROOT[12] = {
    497309831,
    993051955,
    1875588986,
    1008605401,
    537271915,
    183875659,
    1579937108,
    139523183,
    1174386186,
    1241296767,
    226517235,
    127540923,
};
static const uint32_t W24_WOTS_OWNER[12] = {
    1751380524,
    1111214239,
    286619999,
    1270668057,
    2027150322,
    1100295174,
    1495109337,
    1678343268,
    594406982,
    1768973762,
    1648184415,
    523344889,
};

int main() {
  int pass = 0, fail = 0;

  {
    uint32_t s[24];
    for (int i = 0; i < 24; i++)
      s[i] = (uint32_t)(i + 1);
    permute24(s);
    bool ok = true;
    for (int i = 0; i < 24; i++)
      if (s[i] != PERM_KAT[i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   permute24[1..24]\n");
    } else {
      fail++;
      printf("  FAIL permute24[1..24]\n    got[0..3]: %u %u %u\n    exp[0..3]: %u %u %u\n",
             s[0],
             s[1],
             s[2],
             PERM_KAT[0],
             PERM_KAT[1],
             PERM_KAT[2]);
    }
  }

  {
    uint32_t a[12], b[12], o[12];
    for (int i = 0; i < 12; i++) {
      a[i] = (uint32_t)(i + 1);
      b[i] = (uint32_t)(i + 13);
    }
    hash_two_n12(a, b, o);
    bool ok = true;
    for (int i = 0; i < 12; i++)
      if (o[i] != W24_HT_OUT[i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   hash_two_n12\n");
    } else {
      fail++;
      printf("  FAIL hash_two_n12\n");
    }
  }

  {
    uint32_t owner[12], salt[12], o[12];
    for (int i = 0; i < 12; i++) {
      owner[i] = (uint32_t)(i + 1);
      salt[i] = (uint32_t)(i + 13);
    }
    commitment_12(1234567ull, owner, salt, o);
    bool ok = true;
    for (int i = 0; i < 12; i++)
      if (o[i] != W24_CM_OUT[i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   commitment_12(amount=1234567)\n");
    } else {
      fail++;
      printf("  FAIL commitment_12\n");
    }
  }

  {
    uint32_t chain_id[12], nf[12], next_value[12], v[12], leaf[12];
    for (int i = 0; i < 12; i++) {
      chain_id[i] = (uint32_t)(0xC0DE + i);
      nf[i] = (uint32_t)(i + 1);
      next_value[i] = (uint32_t)(i + 13);
    }
    nf_key_12(chain_id, nf, v);
    nullifier_leaf_12(v, next_value, 7, leaf);
    bool ok = true;
    for (int i = 0; i < 12; i++)
      if (v[i] != W24_NF_V[i] || leaf[i] != W24_NF_LEAF[i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   nullifier_leaf_12\n");
    } else {
      fail++;
      printf("  FAIL nullifier_leaf_12\n");
    }
  }

  {
    uint32_t dest[12], nf[12], coin[12];
    for (int i = 0; i < 12; i++) {
      dest[i] = (uint32_t)(i + 1);
      nf[i] = (uint32_t)(i + 13);
    }
    bridge_released_coin_12(1000000ull, dest, nf, coin);
    bool ok = true;
    for (int i = 0; i < 12; i++)
      if (coin[i] != W24_BRIDGE_COIN[i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   bridge_released_coin_12\n");
    } else {
      fail++;
      printf("  FAIL bridge_released_coin_12\n");
    }
  }

  {
    uint32_t chain[12], dest[12], nonce[12], o[12];
    for (int i = 0; i < 12; i++) {
      chain[i] = (uint32_t)(i + 42);
      dest[i] = (uint32_t)(i + 1);
      nonce[i] = (uint32_t)(i + 13);
    }
    mint_commitment_12(chain, 7u, dest, nonce, o);
    bool ok = true;
    for (int i = 0; i < 12; i++)
      if (o[i] != W24_MINT_C[i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   mint_commitment_12\n");
    } else {
      fail++;
      printf("  FAIL mint_commitment_12\n");
    }

    mint_commitment_12(chain, KB::P - 1u, dest, nonce, o);
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
      uint32_t z[12];
      mint_commitment_12(chain, KB::P, dest, nonce, z);
      _exit(0);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    bool aborted = WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT;
    if (aborted) {
      pass++;
      printf("  OK   mint_commitment_12 rejects mint_selector >= p (SIGABRT)\n");
    } else {
      fail++;
      printf("  FAIL mint_commitment_12 accepted mint_selector >= p (no abort)\n");
    }
  }

  {
    uint32_t a[12], b[12], c[12];
    coinbase_salt_12(5ull, 3ull, a);
    coinbase_salt_12(5ull + (1ull << 32), 3ull, b);
    coinbase_salt_12(5ull, 3ull + (1ull << 32), c);
    bool ok = true;
    for (int i = 0; i < 12; i++)
      if (a[i] != b[i] || a[i] != c[i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   coinbase_salt_12 truncates height/index to u32 (Rust parity >= 2^32)\n");
    } else {
      fail++;
      printf("  FAIL coinbase_salt_12 diverges from Rust at height/index >= 2^32\n");
    }
  }

  {
    uint32_t leaf[12], sibs[4][12], root[12];
    for (int i = 0; i < 12; i++)
      leaf[i] = (uint32_t)(i + 1);
    for (int r = 0; r < 4; r++)
      for (int i = 0; i < 12; i++)
        sibs[r][i] = (uint32_t)(100 * r + i + 1);
    bool bits[4] = {false, true, true, false};
    merkle_root_12(leaf, sibs, bits, 4, root);
    bool ok = true;
    for (int i = 0; i < 12; i++)
      if (root[i] != W24_MEMB_ROOT[i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   merkle_root_12\n");
    } else {
      fail++;
      printf("  FAIL merkle_root_12\n");
    }
  }

  {
    uint32_t sk[133][12], kp[5], owner[12];
    for (int i = 0; i < 133; i++)
      for (int j = 0; j < 12; j++)
        sk[i][j] = (uint32_t)(13 * i + j + 1);
    for (int k = 0; k < 5; k++)
      kp[k] = (uint32_t)(7 * k + 3);
    wots_owner_12(sk, kp, owner);
    bool ok = true;
    for (int i = 0; i < 12; i++)
      if (owner[i] != W24_WOTS_OWNER[i])
        ok = false;
    if (ok) {
      pass++;
      printf("  OK   wots_owner_12\n");
    } else {
      fail++;
      printf("  FAIL wots_owner_12\n");
    }
  }

  printf("==== C++ Poseidon2-KoalaBear width-24 vs frozen Rust golden: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
