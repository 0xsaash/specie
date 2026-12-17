// Width-24 Poseidon2 over KoalaBear (x^3 S-box, 8 full rounds, 23 partial rounds) and the
// hash-derived consensus helpers built on it. It is the C++ mirror of the Rust prover's
// width-24 implementation and must match it bit for bit; known-answer tests pin the goldens.
// Digests are 12-limb words (372 bits). Arithmetic is canonical u32 over KB, so consensus does
// not depend on any internal field representation.
// It also defines the SPECIE_ENSURE always-on abort and refuses to compile under NDEBUG, since
// consensus integrity and I/O checks must stay live in production.
#pragma once
#include <array>
#include <cstddef>
#include <cstdio>
#include <cstdlib>

#include "koalabear.hpp"
#include "poseidon2.hpp"

#if defined(NDEBUG) && !defined(SPECIE_ALLOW_NDEBUG)
#error                                                                                                                 \
    "Specie consensus headers must not be compiled with NDEBUG: assertions are load-bearing (integrity + leveldb I/O checks). Define SPECIE_ALLOW_NDEBUG to override; SPECIE_ENSURE still guards the critical paths."
#endif

#ifndef SPECIE_ENSURE
// Always-on hard abort: evaluates cond in every build and aborts with msg if it is false.
#define SPECIE_ENSURE(cond, msg)                                                                                       \
  do {                                                                                                                 \
    if (!(cond)) {                                                                                                     \
      std::fprintf(stderr, "specie: FATAL: %s (%s:%d)\n", (msg), __FILE__, __LINE__);                                  \
      std::abort();                                                                                                    \
    }                                                                                                                  \
  } while (0)
#endif

namespace specie_core {

// The canonical 12-limb digest word; other modules alias this type and never redeclare it.
using W12 = std::array<uint32_t, 12>;
inline constexpr size_t W12_LIMBS = std::tuple_size<W12>::value;
inline constexpr size_t W12_BYTES = sizeof(W12);

static const uint32_t RC_BEG24[4][24] = {
    {149982203,  704414938,  1392344226, 1491294829, 197688581, 899311491,  1056162890, 764723777,
     449808672,  1084903689, 171434081,  1641662408, 655935650, 1228113479, 1508774146, 1421170583,
     1274387589, 403072570,  1601967553, 1752628859, 39886939,  2011156828, 27642459,   208322461},
    {2080282783, 836237753,  763905965,  1984915582, 565126060, 1782274063, 2038996442, 1721684758,
     544756088,  815114208,  2065774539, 1228994480, 491926639, 1319383600, 1898187379, 180331270,
     1723031861, 1400175095, 397994274,  49971757,   306272827, 1831912802, 468535188,  1544568889},
    {1114243593, 1410646647, 1032561517, 343087019,  1817069394, 1629401981, 1037947417, 1451211528,
     1719077331, 1008116199, 734732114,  1925215432, 1767196516, 317664581,  1162076651, 714677,
     782036973,  428695191,  166795905,  251324149,  1103635030, 783239254,  2122012652, 1204190581},
    {1366222545, 1944129258, 1481028382, 1490120284, 927634381,  1304512256, 527518981,  871185958,
     1388426043, 651902213,  164257100,  579720568,  1072663191, 495166891,  1948505502, 455511753,
     1491155752, 1540891214, 78341207,   592039221,  1411255569, 1510245508, 501808767,  480067908},
};
static const uint32_t RC_END24[4][24] = {
    {1327703114, 1757388607, 84722148,  2116982772, 1456644483, 395103279,  2099510668, 1579956393,
     1124496440, 344620540,  564154863, 505995716,  1783534630, 1452085293, 478537061,  497166395,
     590069616,  941298206,  121360795, 1710918950, 58295855,   1966656716, 823903742,  46772869},
    {2008800701, 1933724967, 547645206,  2084431637, 404710466,  690580977,  1142837322, 1086691669,
     720145094,  266900184,  2102775952, 887192108,  1763870627, 480187560,  324128881,  1537830600,
     1924419105, 589108367,  697206274,  1954012515, 314288859,  1339645712, 1276967891, 2115334499},
    {1239850264, 250968678, 1057884600, 161806160,  1843058192, 530796905,  1176208999, 869853041,
     589419483,  993129614, 187245783,  1247582504, 1082674459, 1081297823, 2125883299, 1754113479,
     1409813241, 38283386,  657125044,  651327182,  77222010,   771629145,  1230937996, 1673178804},
    {1973291092, 1367328506, 152530862, 1960858500, 1937801510, 1782469632, 562192210,  797204431,
     71145990,   1943544917, 413305647, 453630530,  1387751024, 207418466,  476826975,  831136080,
     1616958391, 1127269632, 864278847, 1589448247, 344003410,  859186698,  1194280755, 53810370},
};
static const uint32_t RC_PART24[23] = {
    1475309711, 1604913442, 85068631,   1444129279, 1414889795, 653614125,  1182643810, 1388372356,
    1946013790, 268183366,  686147078,  2043777806, 729291779,  1169374074, 1584014400, 1759655381,
    866044459,  182405952,  1590589192, 1891900223, 1966378364, 678570106,  1655410529,
};
static const uint32_t SUM_COEFF24 = 1057030144u;
static const uint32_t DIAG24[24] = {
    16646145u,   1057030144u, 2114060288u, 2097414143u, 2064121853u, 1997537273u, 1864368113u, 1598029793u,
    1065353153u, 2130706306u, 2130706179u, 2130705925u, 2130705417u, 2130704401u, 2130702369u, 2130698305u,
    2130690177u, 2130673921u, 2130641409u, 2130576385u, 2130446337u, 2130186241u, 2129666049u, 2126544897u,
};

static inline void external_linear_layer_24(uint32_t* s) {
  for (int b = 0; b < 24; b += 4)
    apply_mat4(s + b);
  uint32_t sums[4];
  for (int k = 0; k < 4; k++) {
    uint32_t a = 0;
    for (int j = 0; j < 24; j += 4)
      a = F::add(a, s[j + k]);
    sums[k] = a;
  }
  for (int i = 0; i < 24; i++)
    s[i] = F::add(s[i], sums[i % 4]);
}
static inline void internal_linear_layer_24(uint32_t* s) {
  uint32_t full = 0;
  for (int i = 0; i < 24; i++)
    full = F::add(full, s[i]);
  const uint32_t scaled_full = F::mul(full, SUM_COEFF24);
  for (int i = 0; i < 24; i++)
    s[i] = F::add(scaled_full, F::mul(s[i], DIAG24[i]));
}
// In-place width-24 Poseidon2 permutation; every input limb must be a canonical residue < P.
static inline void permute24(uint32_t* s) {
  for (int i = 0; i < 24; i++)
    SPECIE_ENSURE(s[i] < KB::P, "permute24: non-canonical limb (>= p) -- consensus input violation");
  external_linear_layer_24(s);
  for (int k = 0; k < 4; k++) {
    for (int i = 0; i < 24; i++)
      s[i] = F::cube(F::add(s[i], RC_BEG24[k][i]));
    external_linear_layer_24(s);
  }
  for (int k = 0; k < 23; k++) {
    s[0] = F::cube(F::add(s[0], RC_PART24[k]));
    internal_linear_layer_24(s);
  }
  for (int k = 0; k < 4; k++) {
    for (int i = 0; i < 24; i++)
      s[i] = F::cube(F::add(s[i], RC_END24[k][i]));
    external_linear_layer_24(s);
  }
}

// Hashes two 12-limb words into one by permuting their concatenation.
static inline void hash_two_n12(const uint32_t* a, const uint32_t* b, uint32_t* out) {
  uint32_t s[24];
  for (int i = 0; i < 12; i++) {
    s[i] = a[i];
    s[12 + i] = b[i];
  }
  permute24(s);
  for (int i = 0; i < 12; i++)
    out[i] = s[i];
}
// Encodes an amount as a two-limb word; aborts if amount exceeds A_MAX.
static inline void amount_word_12(uint64_t amount, uint32_t* w) {
  // spec: def:amounts
  SPECIE_ENSURE(
      amount <= A_MAX,
      "amount_word_12: amount exceeds A_MAX (2^32-1); out-of-range amounts have no valid 2-limb encoding -- fail closed, never mask");
  for (int i = 0; i < 12; i++)
    w[i] = 0;
  w[0] = (uint32_t)(amount & 0xFFFF);
  w[1] = (uint32_t)((amount >> 16) & 0xFFFF);
}
// Coin commitment: hash(hash(amount_word, owner), salt).
static inline void commitment_12(uint64_t amount, const uint32_t* owner, const uint32_t* salt, uint32_t* out) {
  uint32_t aw[12], inner[12];
  amount_word_12(amount, aw);
  hash_two_n12(aw, owner, inner);
  hash_two_n12(inner, salt, out);
}

// Consensus coinbase salt, hash of the height word and the index word.
static inline void coinbase_salt_12(uint64_t height, uint64_t index, uint32_t* out) {
  uint32_t h[12] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, i[12] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
  // Truncate to u32 first, then reduce mod p, as the Rust prover does.
  h[0] = (uint32_t)((uint32_t)height % KB::P);
  i[0] = (uint32_t)((uint32_t)index % KB::P);
  hash_two_n12(h, i, out);
}

// spec: def:nullifierset
static const uint32_t DOM_NULLIFIER_W24 = 0x4E554C4Cu;
// Nullifier-tree key, separated by source chain id so a foreign chain cannot front-run it.
static inline void nf_key_12(const uint32_t* chain_id, const uint32_t* nf, uint32_t* out) {
  uint32_t d[12] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, inner[12];
  d[0] = DOM_NULLIFIER_W24;
  hash_two_n12(nf, d, inner);
  hash_two_n12(chain_id, inner, out);
}
// Nullifier-tree leaf: hash(v, hash(next_value, next_index word)).
static inline void nullifier_leaf_12(const uint32_t* v,
                                     const uint32_t* next_value,
                                     uint32_t next_index,
                                     uint32_t* out) {
  uint32_t ptr_r[12] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, ptr[12];
  ptr_r[0] = next_index % KB::P;
  hash_two_n12(next_value, ptr_r, ptr);
  hash_two_n12(v, ptr, out);
}

static const uint32_t DOM_BRIDGE_SALT_W24 = 0x42534C54u;
static const uint32_t DOM_BRIDGE_COIN_W24 = 0x42434F4Eu;
// Salt of a bridged-in coin, derived from the nullifier under a domain tag.
static inline void bridge_derived_salt_12(const uint32_t* nf, uint32_t* out) {
  uint32_t d[12] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
  d[0] = DOM_BRIDGE_SALT_W24;
  hash_two_n12(nf, d, out);
}
// Commitment of a bridge-released coin, an ordinary commitment over the derived salt.
static inline void bridge_released_coin_12(uint64_t net, const uint32_t* dest, const uint32_t* nf, uint32_t* out) {
  uint32_t s[12];
  bridge_derived_salt_12(nf, s);
  commitment_12(net, dest, s, out);
}

static const uint32_t DOM_BRIDGE_MINT_W24 = 0x424D4E54u;
// spec: def:registry
// chain_id is a full 12-limb word; the ten zero limbs of token_struct block cheap inversion.
// Bridge-out mint commitment over chain id, mint selector, destination and nonce.
static inline void mint_commitment_12(const uint32_t* chain_id,
                                      uint32_t mint_selector,
                                      const uint32_t* dest,
                                      const uint32_t* nonce,
                                      uint32_t* out) {
  // spec: def:word
  SPECIE_ENSURE(
      mint_selector < KB::P,
      "mint_commitment: mint_selector must be < p (a mint_selector >= p is a non-canonical Word, spec-rejected)");
  uint32_t ts[12] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, tw[12], inner[12];
  ts[0] = DOM_BRIDGE_MINT_W24;
  ts[1] = mint_selector;
  hash_two_n12(ts, chain_id, tw);
  hash_two_n12(tw, dest, inner);
  hash_two_n12(inner, nonce, out);
}

// Folds a leaf up a Merkle path of siblings and direction bits to the root.
static inline void merkle_root_12(const uint32_t* leaf,
                                  const uint32_t sibs[][12],
                                  const bool* bits,
                                  int depth,
                                  uint32_t* out) {
  uint32_t node[12];
  for (int i = 0; i < 12; i++)
    node[i] = leaf[i];
  for (int r = 0; r < depth; r++) {
    uint32_t l[12], rr[12], nxt[12];
    if (bits[r]) {
      for (int i = 0; i < 12; i++) {
        l[i] = sibs[r][i];
        rr[i] = node[i];
      }
    } else {
      for (int i = 0; i < 12; i++) {
        l[i] = node[i];
        rr[i] = sibs[r][i];
      }
    }
    hash_two_n12(l, rr, nxt);
    for (int i = 0; i < 12; i++)
      node[i] = nxt[i];
  }
  for (int i = 0; i < 12; i++)
    out[i] = node[i];
}

static const uint32_t DOM_CHAIN_W24 = 0x574F4348u;
static const uint32_t DOM_PK_W24 = 0x574F504Bu;
// One tweaked WOTS+ hash-chain step for chain ci at step sj.
static inline void wots_chain_step_12(const uint32_t* x, const uint32_t* kp, uint32_t ci, uint32_t sj, uint32_t* out) {
  uint32_t t[12] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
  t[0] = DOM_CHAIN_W24;
  t[1] = ci;
  t[2] = sj;
  for (int k = 0; k < 5; k++)
    t[3 + k] = kp[k];
  uint32_t s[24];
  for (int i = 0; i < 12; i++) {
    s[i] = x[i];
    s[12 + i] = t[i];
  }
  permute24(s);
  for (int i = 0; i < 12; i++)
    out[i] = s[i];
}
// Applies WOTS+ chain steps from index from up to (not including) to.
static inline void wots_chain_12(const uint32_t* x,
                                 const uint32_t* kp,
                                 uint32_t ci,
                                 uint32_t from,
                                 uint32_t to,
                                 uint32_t* out) {
  uint32_t cur[12];
  for (int i = 0; i < 12; i++)
    cur[i] = x[i];
  for (uint32_t j = from; j < to; j++) {
    uint32_t nx[12];
    wots_chain_step_12(cur, kp, ci, j, nx);
    for (int i = 0; i < 12; i++)
      cur[i] = nx[i];
  }
  for (int i = 0; i < 12; i++)
    out[i] = cur[i];
}
// Computes the WOTS+ owner word by compressing the 133 chain ends of sk under key pair kp.
static inline void wots_owner_12(const uint32_t sk[133][12], const uint32_t* kp, uint32_t* owner) {
  uint32_t ends[133][12];
  for (int i = 0; i < 133; i++)
    wots_chain_12(sk[i], kp, (uint32_t)i, 0u, 3u, ends[i]);
  uint32_t acc[12];
  for (int i = 0; i < 12; i++)
    acc[i] = ends[0][i];
  for (int i = 1; i < 133; i++) {
    uint32_t nx[12];
    hash_two_n12(acc, ends[i], nx);
    for (int j = 0; j < 12; j++)
      acc[j] = nx[j];
  }
  uint32_t tag[12] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
  tag[0] = DOM_PK_W24;
  for (int k = 0; k < 5; k++)
    tag[1 + k] = kp[k];
  hash_two_n12(acc, tag, owner);
}
}
