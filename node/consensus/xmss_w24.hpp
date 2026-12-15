// XMSS-over-WOTS+ authority (native C++, width 24): the tree layer above the WOTS leaf primitive.
// The coin owner is the XMSS root, so one static address can receive forever and each coin is spent
// with a different leaf; WOTS's one-time limit never binds. Byte-identical to the Rust reference.
//
// Leaves are bare WOTS (wots.hpp); this file adds only the tree. Each leaf gets its own WOTS
// kp_seed (wots_kp_for_leaf) for domain separation. Includes the 7192-byte wire codec, verify_wire
// (the consensus check, run on the hot path), sign_wire, and a stateful BDS signer (Bds).
//   per-leaf wots kp: first KP limbs of h2([kp_tree(4), 0...], [leaf, 0...])
//   wots sk: sk[i] = h2(sk_seed, [leaf, i, 0...])
//   tree node: h2(h2(left, right), [DOM_TREE, height, index, kp_tree(4), 0...])
#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <utility>
#include <vector>

#include "poseidon2_w24.hpp"
#include "wots.hpp"

#ifndef SPECIE_ENSURE
// Always-on fatal check that logs and aborts, never compiled out.
#define SPECIE_ENSURE(cond, msg)                                                                                       \
  do {                                                                                                                 \
    if (!(cond)) {                                                                                                     \
      std::fprintf(stderr, "specie: FATAL: %s (%s:%d)\n", (msg), __FILE__, __LINE__);                                  \
      std::abort();                                                                                                    \
    }                                                                                                                  \
  } while (0)
#endif

namespace specie_xmss {

using specie_core::W12;
using specie_wots::CHAINS;

using KpSeed = std::array<uint32_t, 4>;
constexpr int XKP = 4;
constexpr int H = 16;
constexpr uint32_t DOM_TREE = 0x584d5353;

inline W12 h2(const W12& a, const W12& b) {
  W12 o;
  specie_core::hash_two_n12(a.data(), b.data(), o.data());
  return o;
}

// Per-leaf WOTS randomizer, giving each leaf distinct domain separation.
inline specie_wots::KpSeed wots_kp_for_leaf(const KpSeed& kp, uint32_t leaf) {
  W12 seed{}, idx{};
  for (int i = 0; i < XKP; ++i)
    seed[i] = kp[i];
  idx[0] = leaf % specie_core::KB::P;
  const W12 h = h2(seed, idx);
  specie_wots::KpSeed out{};
  for (int i = 0; i < specie_wots::KP; ++i)
    out[i] = h[i];
  return out;
}

// WOTS chain secrets for a leaf: sk[i] = h2(sk_seed, [leaf, i, 0...]).
inline std::array<W12, CHAINS> wots_sk(const W12& sk_seed, uint32_t leaf) {
  std::array<W12, CHAINS> sk{};
  for (int i = 0; i < CHAINS; ++i) {
    W12 idx{};
    idx[0] = leaf % specie_core::KB::P;
    idx[1] = static_cast<uint32_t>(i);
    sk[i] = h2(sk_seed, idx);
  }
  return sk;
}

// The Merkle leaf value: WOTS chain ends compressed into a public key.
inline W12 wots_leaf_pk(const W12& sk_seed, const KpSeed& kp, uint32_t leaf) {
  const auto sk = wots_sk(sk_seed, leaf);
  const auto wkp = wots_kp_for_leaf(kp, leaf);
  std::array<W12, CHAINS> ends{};
  for (int i = 0; i < CHAINS; ++i)
    ends[i] = specie_wots::chain(sk[i], wkp, static_cast<uint32_t>(i), 0, specie_wots::L);
  return specie_wots::compress_pk(ends, wkp);
}

// Tree-node tweak block [DOM_TREE, height, index, kp_tree(4), 0...].
inline W12 tree_tweak(const KpSeed& kp, uint32_t height, uint32_t index) {
  W12 t{};
  t[0] = DOM_TREE;
  t[1] = height;
  t[2] = index;
  for (int i = 0; i < XKP; ++i)
    t[3 + i] = kp[i];
  return t;
}

// One tree node, costing two permutations.
inline W12 tree_node(const W12& l, const W12& r, const KpSeed& kp, uint32_t height, uint32_t index) {
  return h2(h2(l, r), tree_tweak(kp, height, index));
}

inline void fill_leaves_parallel(std::vector<W12>& leaves, size_t n, const W12& sk_seed, const KpSeed& kp) {
  unsigned nt = std::thread::hardware_concurrency();
  if (nt < 2 || n < 1024) {
    for (size_t i = 0; i < n; ++i)
      leaves[i] = wots_leaf_pk(sk_seed, kp, static_cast<uint32_t>(i));
    return;
  }
  if (static_cast<size_t>(nt) > n)
    nt = static_cast<unsigned>(n);
  const size_t chunk = (n + nt - 1) / nt;
  std::vector<std::thread> pool;
  pool.reserve(nt);
  for (unsigned t = 0; t < nt; ++t) {
    const size_t lo = static_cast<size_t>(t) * chunk, hi = std::min(lo + chunk, n);
    if (lo >= hi)
      break;
    pool.emplace_back([&leaves, lo, hi, &sk_seed, &kp]() {
      for (size_t i = lo; i < hi; ++i)
        leaves[i] = wots_leaf_pk(sk_seed, kp, static_cast<uint32_t>(i));
    });
  }
  for (auto& th : pool)
    th.join();
}

// Builds the full height-h tree; returns (leaves, root). O(2^h), a one-time setup.
inline std::pair<std::vector<W12>, W12> keygen(int h, const W12& sk_seed, const KpSeed& kp) {
  SPECIE_ENSURE(h >= 0 && h <= 32,
                "keygen: tree height h must be in [0,32] (1<<h leaves) — guards shift-UB/OOM on a bad h");
  const size_t n = static_cast<size_t>(1) << h;
  std::vector<W12> leaves(n);
  fill_leaves_parallel(leaves, n, sk_seed, kp);
  std::vector<W12> level = leaves;
  for (int ht = 0; ht < h; ++ht) {
    std::vector<W12> next(level.size() / 2);
    for (size_t i = 0; i < next.size(); ++i)
      next[i] = tree_node(level[2 * i], level[2 * i + 1], kp, static_cast<uint32_t>(ht), static_cast<uint32_t>(i));
    level = std::move(next);
  }
  return {std::move(leaves), level[0]};
}

// Authentication path for a leaf, computed from the materialized leaf set.
inline std::vector<W12> auth_path(int h, const std::vector<W12>& leaves, const KpSeed& kp, uint32_t leaf) {
  SPECIE_ENSURE(leaves.size() == ((size_t)1 << h) && (uint64_t)leaf < ((uint64_t)1 << h),
                "auth_path: leaf index >= 2^h or wrong leaf-set size");
  std::vector<W12> auth;
  auth.reserve(static_cast<size_t>(h));
  std::vector<W12> level = leaves;
  size_t i = leaf;
  for (int ht = 0; ht < h; ++ht) {
    auth.push_back(level[i ^ 1]);
    std::vector<W12> next(level.size() / 2);
    for (size_t k = 0; k < next.size(); ++k)
      next[k] = tree_node(level[2 * k], level[2 * k + 1], kp, static_cast<uint32_t>(ht), static_cast<uint32_t>(k));
    level = std::move(next);
    i >>= 1;
  }
  return auth;
}

// Verifies a signature against the owner root by recomputing the leaf then folding the auth path.
inline bool verify(const W12& root,
                   const std::array<W12, CHAINS>& sigma,
                   const specie_wots::KpSeed& wots_kp,
                   const std::vector<W12>& auth,
                   const KpSeed& kp_tree,
                   uint32_t leaf,
                   const std::array<uint32_t, CHAINS>& digits) {
  std::array<W12, CHAINS> ends{};
  for (int i = 0; i < CHAINS; ++i)
    ends[i] = specie_wots::chain(sigma[i], wots_kp, static_cast<uint32_t>(i), digits[i], specie_wots::L);
  W12 node = specie_wots::compress_pk(ends, wots_kp);
  size_t i = leaf;
  for (size_t ht = 0; ht < auth.size(); ++ht) {
    const uint32_t pidx = static_cast<uint32_t>(i >> 1);
    node = (i & 1) == 0 ? tree_node(node, auth[ht], kp_tree, static_cast<uint32_t>(ht), pidx)
                        : tree_node(auth[ht], node, kp_tree, static_cast<uint32_t>(ht), pidx);
    i >>= 1;
  }
  return node == root;
}

constexpr size_t WOTS_PREFIX_BYTES = (size_t)CHAINS * 48 + (size_t)specie_wots::KP * 4;
constexpr size_t AUTH_BYTES = (size_t)H * 48;
constexpr size_t KP_TREE_BYTES = (size_t)XKP * 4;
constexpr size_t XMSS_SIG_BYTES = WOTS_PREFIX_BYTES + AUTH_BYTES + 4 + KP_TREE_BYTES;

struct WireSignature {
  specie_wots::Signature wots;
  std::vector<W12> auth;
  uint32_t leaf_index = 0;
  KpSeed kp_tree{};
};

inline std::vector<uint8_t> serialize(const WireSignature& sig) {
  SPECIE_ENSURE(sig.auth.size() == (size_t)H, "xmss serialize: auth path must have exactly H siblings");
  std::vector<uint8_t> out;
  out.reserve(XMSS_SIG_BYTES);
  auto put_w = [&](const W12& w) {
    for (size_t i = 0; i < specie_core::W12_LIMBS; i++)
      for (int b = 0; b < 4; b++)
        out.push_back((uint8_t)(w[i] >> (8 * b)));
  };
  auto put_u32 = [&](uint32_t v) {
    for (int b = 0; b < 4; b++)
      out.push_back((uint8_t)(v >> (8 * b)));
  };
  for (const auto& w : sig.wots.sigma)
    put_w(w);
  for (int k = 0; k < specie_wots::KP; k++)
    put_u32(sig.wots.kp[k]);
  for (const auto& a : sig.auth)
    put_w(a);
  put_u32(sig.leaf_index);
  for (int k = 0; k < XKP; k++)
    put_u32(sig.kp_tree[k]);
  return out;
}

// Strict parse: exact length, canonical limbs, leaf_index below 2^H; false otherwise.
inline bool deserialize(const std::vector<uint8_t>& buf, WireSignature& out) {
  if (buf.size() != XMSS_SIG_BYTES)
    return false;
  size_t p = 0;
  bool ok = true;
  auto get_u32 = [&]() {
    uint32_t v = 0;
    for (int b = 0; b < 4; b++)
      v |= (uint32_t)buf[p++] << (8 * b);
    return v;
  };
  auto get_w = [&]() {
    W12 w{};
    for (size_t i = 0; i < specie_core::W12_LIMBS; i++) {
      uint32_t v = get_u32();
      if (v >= specie_core::KB::P)
        ok = false;
      w[i] = v;
    }
    return w;
  };
  for (int i = 0; i < CHAINS; i++)
    out.wots.sigma[i] = get_w();
  for (int k = 0; k < specie_wots::KP; k++) {
    uint32_t v = get_u32();
    if (v >= specie_core::KB::P)
      ok = false;
    out.wots.kp[k] = v;
  }
  out.auth.assign((size_t)H, W12{});
  for (int j = 0; j < H; j++)
    out.auth[(size_t)j] = get_w();
  out.leaf_index = get_u32();
  if ((uint64_t)out.leaf_index >= ((uint64_t)1 << H))
    ok = false;
  for (int k = 0; k < XKP; k++) {
    uint32_t v = get_u32();
    if (v >= specie_core::KB::P)
      ok = false;
    out.kp_tree[k] = v;
  }
  return ok && p == XMSS_SIG_BYTES;
}

// The consensus verify: does sig authorize digits for a coin owned by root?
inline bool verify_wire(const W12& root, const WireSignature& sig, const std::array<uint32_t, CHAINS>& digits) {
  if (sig.auth.size() != (size_t)H)
    return false;
  if ((uint64_t)sig.leaf_index >= ((uint64_t)1 << H))
    return false;
  return verify(root, sig.wots.sigma, sig.wots.kp, sig.auth, sig.kp_tree, sig.leaf_index, digits);
}

// Signs a message at a leaf, building the full tree to get the auth path (slow, ~seconds).
inline WireSignature sign_wire(const W12& sk_seed, const KpSeed& kp_tree, uint32_t leaf_index, const W12& message) {
  SPECIE_ENSURE((uint64_t)leaf_index < ((uint64_t)1 << H), "sign_wire: leaf_index >= 2^H");
  const std::array<uint32_t, CHAINS> digits = specie_wots::message_digits(message);
  const specie_wots::Keypair leaf =
      specie_wots::keygen(wots_sk(sk_seed, leaf_index), wots_kp_for_leaf(kp_tree, leaf_index));
  WireSignature sig;
  sig.wots = specie_wots::sign(leaf, digits);
  const std::pair<std::vector<W12>, W12> tree = keygen((int)H, sk_seed, kp_tree);
  sig.auth = auth_path((int)H, tree.first, kp_tree, leaf_index);
  sig.leaf_index = leaf_index;
  sig.kp_tree = kp_tree;
  return sig;
}

// All h+1 tree levels from leaves to root, used to seed the BDS state.
inline std::vector<std::vector<W12>> build_levels(int h, const W12& sk_seed, const KpSeed& kp) {
  std::vector<std::vector<W12>> levels;
  levels.reserve((size_t)h + 1);
  const size_t n = (size_t)1 << h;
  std::vector<W12> level(n);
  fill_leaves_parallel(level, n, sk_seed, kp);
  levels.push_back(std::move(level));
  for (int ht = 0; ht < h; ht++) {
    const auto& cur = levels[(size_t)ht];
    std::vector<W12> next(cur.size() / 2);
    for (size_t j = 0; j < next.size(); j++)
      next[j] = tree_node(cur[2 * j], cur[2 * j + 1], kp, (uint32_t)ht, (uint32_t)j);
    levels.push_back(std::move(next));
  }
  return levels;
}

struct TreeHashI {
  uint32_t height = 0;
  uint64_t next_idx = 0;
  bool completed = false;
  uint32_t stackusage = 0;
  W12 node{};
};

// Stateful BDS signer: yields each auth path in O(h) hashes and never reuses a leaf.
class Bds {
public:
  int h = 0, k = 0;
  W12 sk_seed{};
  KpSeed kp{};
  W12 root{};
  uint64_t leaf_idx = 0;
  std::vector<W12> auth;
  std::vector<W12> keep;
  std::vector<TreeHashI> treehash;
  std::vector<W12> retain;
  std::vector<std::pair<W12, uint32_t>> stack;

  Bds() = default;

  Bds(int h_, int k_, const W12& sk_seed_, const KpSeed& kp_) : h(h_), k(k_), sk_seed(sk_seed_), kp(kp_), leaf_idx(0) {
    SPECIE_ENSURE(h_ >= 1 && h_ <= 32 && k_ >= 2 && k_ <= h_ && (h_ - k_) % 2 == 0,
                  "Bds: require 1<=h<=32, 2<=k<=h, and (h-k) even");
    const auto levels = build_levels(h, sk_seed, kp);
    auth.resize((size_t)h);
    for (int i = 0; i < h; i++)
      auth[(size_t)i] = levels[(size_t)i][1];
    keep.assign((size_t)h, W12{});
    treehash.resize((size_t)(h - k));
    for (int i = 0; i < h - k; i++)
      treehash[(size_t)i] = TreeHashI{(uint32_t)i, 0, true, 0, levels[(size_t)i][3]};
    retain.assign(((size_t)1 << k) - (size_t)k - 1, W12{});
    for (int i = h - k; i < h; i++) {
      const size_t off = (((size_t)1 << (h - 1 - i)) + (size_t)i) - (size_t)h;
      const size_t count = (((size_t)1 << (h - i - 1)) >= 1) ? (((size_t)1 << (h - i - 1)) - 1) : 0;
      for (size_t rowidx = 0; rowidx < count; rowidx++)
        retain[off + rowidx] = levels[(size_t)i][2 * rowidx + 3];
    }
    root = levels[(size_t)h][0];
  }

  const std::vector<W12>& current_auth() const { return auth; }
  KpSeed kp_tree() const { return kp; }

  // Signs with the current leaf, then advances the cursor; the leaf is consumed.
  WireSignature sign(const W12& message) {
    SPECIE_ENSURE(leaf_idx < ((uint64_t)1 << h), "Bds::sign: address exhausted (all 2^h leaves used)");
    const uint32_t leaf = (uint32_t)leaf_idx;
    const std::array<uint32_t, CHAINS> digits = specie_wots::message_digits(message);
    const specie_wots::Keypair kpr = specie_wots::keygen(wots_sk(sk_seed, leaf), wots_kp_for_leaf(kp, leaf));
    WireSignature sig;
    sig.wots = specie_wots::sign(kpr, digits);
    sig.auth = auth;
    sig.leaf_index = leaf;
    sig.kp_tree = kp;
    advance();
    return sig;
  }

  // Moves the auth path from leaf_idx to leaf_idx+1 in O(h) hashes.
  void advance() {
    if (leaf_idx >= ((uint64_t)1 << h))
      return;
    const uint64_t phi = leaf_idx;
    leaf_idx += 1;
    if (leaf_idx >= ((uint64_t)1 << h))
      return;
    bds_round(phi);
    bds_treehash_update((size_t)((h - k) / 2));
  }

  // leaf_idx must only move forward: re-signing a consumed leaf leaks its key, and the
  // auth path is public, so every coin at the address would be lost.
  // Forward-only cursor jump that burns the intermediate leaves without signing them.
  void skip_to(uint64_t leaf) {
    SPECIE_ENSURE(leaf > leaf_idx && leaf < ((uint64_t)1 << h),
                  "Bds::skip_to: target must be > cursor and < 2^h (forward-only)");
    while (leaf_idx < leaf)
      advance();
  }

  // Serializes the signer state; contains the secret seed, so protect it like the seed.
  std::vector<uint8_t> save() const {
    std::vector<uint8_t> o;
    auto pu32 = [&](uint32_t v) {
      for (int b = 0; b < 4; b++)
        o.push_back((uint8_t)(v >> (8 * b)));
    };
    auto pu64 = [&](uint64_t v) {
      for (int b = 0; b < 8; b++)
        o.push_back((uint8_t)(v >> (8 * b)));
    };
    auto pw = [&](const W12& w) {
      for (size_t i = 0; i < specie_core::W12_LIMBS; i++)
        for (int b = 0; b < 4; b++)
          o.push_back((uint8_t)(w[i] >> (8 * b)));
    };
    o.push_back('S');
    o.push_back('P');
    o.push_back('X');
    o.push_back('B');
    pu32(1);
    pu32((uint32_t)h);
    pu32((uint32_t)k);
    pu64(leaf_idx);
    pw(sk_seed);
    for (int i = 0; i < XKP; i++)
      pu32(kp[(size_t)i]);
    pw(root);
    for (const auto& w : auth)
      pw(w);
    for (const auto& w : keep)
      pw(w);
    for (const auto& t : treehash) {
      pu32(t.height);
      pu64(t.next_idx);
      o.push_back(t.completed ? 1 : 0);
      pu32(t.stackusage);
      pw(t.node);
    }
    for (const auto& w : retain)
      pw(w);
    pu32((uint32_t)stack.size());
    for (const auto& p : stack) {
      pw(p.first);
      pu32(p.second);
    }
    return o;
  }

  // Strict restore of saved state; false on any deviation, leaving out unchanged.
  static bool load(const std::vector<uint8_t>& b, Bds& out) {
    size_t off = 0;
    bool ok = true;
    auto need = [&](size_t n) {
      if (off + n > b.size())
        ok = false;
      return ok;
    };
    auto gu32 = [&]() -> uint32_t {
      if (!need(4))
        return 0;
      uint32_t v = 0;
      for (int i = 0; i < 4; i++)
        v |= (uint32_t)b[off++] << (8 * i);
      return v;
    };
    auto gu64 = [&]() -> uint64_t {
      if (!need(8))
        return 0;
      uint64_t v = 0;
      for (int i = 0; i < 8; i++)
        v |= (uint64_t)b[off++] << (8 * i);
      return v;
    };
    auto gw = [&]() -> W12 {
      W12 w{};
      for (size_t i = 0; i < specie_core::W12_LIMBS; i++) {
        uint32_t v = gu32();
        if (v >= specie_core::KB::P)
          ok = false;
        w[i] = v;
      }
      return w;
    };
    if (b.size() < 4 || b[0] != 'S' || b[1] != 'P' || b[2] != 'X' || b[3] != 'B')
      return false;
    off = 4;
    if (gu32() != 1)
      return false;
    const int h = (int)gu32();
    const int k = (int)gu32();
    if (!(k >= 2 && k <= h && (h - k) % 2 == 0 && h <= 32))
      return false;
    const uint64_t leaf_idx = gu64();
    if (leaf_idx > ((uint64_t)1 << h))
      return false;
    Bds t;
    t.h = h;
    t.k = k;
    t.leaf_idx = leaf_idx;
    t.sk_seed = gw();
    for (int i = 0; i < XKP; i++) {
      uint32_t v = gu32();
      if (v >= specie_core::KB::P)
        ok = false;
      t.kp[(size_t)i] = v;
    }
    t.root = gw();
    t.auth.assign((size_t)h, W12{});
    for (int i = 0; i < h; i++)
      t.auth[(size_t)i] = gw();
    t.keep.assign((size_t)h, W12{});
    for (int i = 0; i < h; i++)
      t.keep[(size_t)i] = gw();
    t.treehash.assign((size_t)(h - k), TreeHashI{});
    for (int i = 0; i < h - k; i++) {
      TreeHashI ti;
      ti.height = gu32();
      ti.next_idx = gu64();
      if (!need(1))
        return false;
      ti.completed = b[off++] != 0;
      ti.stackusage = gu32();
      ti.node = gw();
      t.treehash[(size_t)i] = ti;
    }
    const size_t nret = ((size_t)1 << k) - (size_t)k - 1;
    // Bounds the allocation by the bytes present; a crafted (h,k) header must not force a huge retain.
    if (!need(nret * specie_core::W12_LIMBS * 4))
      return false;
    t.retain.assign(nret, W12{});
    for (size_t i = 0; i < nret; i++)
      t.retain[i] = gw();
    const uint32_t slen = gu32();
    if (slen > (uint32_t)(2 * h + 2))
      return false;
    uint64_t sum_su = 0;
    for (const auto& ti : t.treehash)
      sum_su += ti.stackusage;
    // Each stack entry belongs to one treehash, so stack usage must sum to the stack length;
    // otherwise advance() reads out of bounds.
    if (ok && sum_su != (uint64_t)slen)
      return false;
    t.stack.clear();
    t.stack.reserve(slen);
    for (uint32_t i = 0; i < slen; i++) {
      W12 w = gw();
      uint32_t ht = gu32();
      t.stack.emplace_back(w, ht);
    }
    if (!ok || off != b.size())
      return false;
    out = std::move(t);
    return true;
  }

private:
  void bds_round(uint64_t li) {
    int tau = h;
    for (int i = 0; i < h; i++) {
      if (((li >> i) & 1) == 0) {
        tau = i;
        break;
      }
    }
    W12 buf_l{}, buf_r{};
    if (tau > 0) {
      buf_l = auth[(size_t)(tau - 1)];
      buf_r = keep[(size_t)((tau - 1) >> 1)];
    }
    if (((li >> (tau + 1)) & 1) == 0 && tau < h - 1)
      keep[(size_t)(tau >> 1)] = auth[(size_t)tau];
    if (tau == 0) {
      auth[0] = wots_leaf_pk(sk_seed, kp, (uint32_t)li);
    } else {
      auth[(size_t)tau] = tree_node(buf_l, buf_r, kp, (uint32_t)(tau - 1), (uint32_t)(li >> tau));
      for (int i = 0; i < tau; i++) {
        if (i < h - k) {
          auth[(size_t)i] = treehash[(size_t)i].node;
        } else {
          const size_t o = (((size_t)1 << (h - 1 - i)) + (size_t)i) - (size_t)h;
          const size_t rowidx = (size_t)((((li >> i) - 1) >> 1));
          auth[(size_t)i] = retain[o + rowidx];
        }
      }
      const int lim = tau < (h - k) ? tau : (h - k);
      for (int i = 0; i < lim; i++) {
        const uint64_t startidx = li + 1 + 3 * ((uint64_t)1 << i);
        if (startidx < ((uint64_t)1 << h)) {
          treehash[(size_t)i].height = (uint32_t)i;
          treehash[(size_t)i].next_idx = startidx;
          treehash[(size_t)i].completed = false;
          treehash[(size_t)i].stackusage = 0;
        }
      }
    }
  }

  size_t treehash_minheight_on_stack(size_t ti) const {
    size_t r = (size_t)h;
    for (uint32_t i = 0; i < treehash[ti].stackusage; i++) {
      const size_t lvl = stack[stack.size() - (size_t)i - 1].second;
      if (lvl < r)
        r = lvl;
    }
    return r;
  }

  void treehash_update(size_t ti) {
    W12 node = wots_leaf_pk(sk_seed, kp, (uint32_t)treehash[ti].next_idx);
    size_t nodeheight = 0;
    while (treehash[ti].stackusage > 0 && stack.back().second == nodeheight) {
      const W12 left = stack.back().first;
      stack.pop_back();
      const uint64_t parent_index = treehash[ti].next_idx >> (nodeheight + 1);
      node = tree_node(left, node, kp, (uint32_t)nodeheight, (uint32_t)parent_index);
      nodeheight += 1;
      treehash[ti].stackusage -= 1;
    }
    if (nodeheight == (size_t)treehash[ti].height) {
      treehash[ti].node = node;
      treehash[ti].completed = true;
    } else {
      stack.emplace_back(node, (uint32_t)nodeheight);
      treehash[ti].stackusage += 1;
      treehash[ti].next_idx += 1;
    }
  }

  void bds_treehash_update(size_t updates) {
    for (size_t u = 0; u < updates; u++) {
      size_t l_min = (size_t)h;
      int level = h - k;
      for (int i = 0; i < h - k; i++) {
        size_t low;
        if (treehash[(size_t)i].completed)
          low = (size_t)h;
        else if (treehash[(size_t)i].stackusage == 0)
          low = (size_t)i;
        else
          low = treehash_minheight_on_stack((size_t)i);
        if (low < l_min) {
          level = i;
          l_min = low;
        }
      }
      if (level == h - k)
        break;
      treehash_update((size_t)level);
    }
  }
};

}
