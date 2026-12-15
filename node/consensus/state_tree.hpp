// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Sparse Merkle tree over the proven Poseidon2-KoalaBear hash: the authoritative C++ coin state tree.
// Leaves are keyed by commitment and a spend deletes the leaf. Path bit l is bit (l mod 31) of
// canonical limb (l / 31), least significant bit first. Roots must match the Rust width-24 tree
// byte for byte.
//
// The root is maintained incrementally by a compact, leaf-compressed radix tree (insert and remove
// are O(depth), root() is about O(1), memory is O(n)). root_full() is the naive rebuild, kept as an
// independent reference so the two algorithms can be checked against each other.
// RadixTree<Key> holds the shared algorithm; StateTree keys it by the 372-bit commitment Word.
#pragma once

#include "koalabear.hpp"
#include "poseidon2_w24.hpp"

#include <array>
#include <cassert>
#include <cstdint>
#include <map>
#include <vector>

namespace specie_core {
static const W12 W12ZERO = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};

static const int LIMB_BITS = 31;
static const int MAX_DEPTH = W12_LIMBS * LIMB_BITS;

static inline bool get_bit(const W12& k, int l) {
  return (k[l / LIMB_BITS] >> (l % LIMB_BITS)) & 1u;
}
static inline bool is_canonical(const W12& w) {
  for (uint32_t x : w)
    if (x >= KB::P)
      return false;
  return true;
}
static inline W12 pkey(const W12& w, int depth) {
  W12 k = w;
  for (int l = depth; l < MAX_DEPTH; l++)
    k[l / LIMB_BITS] &= ~(1u << (l % LIMB_BITS));
  return k;
}
static inline W12 h2(const W12& a, const W12& b) {
  W12 o;
  hash_two_n12(a.data(), b.data(), o.data());
  return o;
}

inline bool tree_bit(const W12& k, int l) {
  return get_bit(k, l);
}
inline bool tree_bit(uint64_t k, int l) {
  return (k >> l) & 1ull;
}

// Compact incremental Merkle radix tree, parameterized on the key (path) type.
template <typename Key> struct RadixTree {
  int depth;
  std::map<Key, W12> occ;
  std::vector<W12> zero;

  struct Node {
    bool leaf;
    int height;
    Key key;
    W12 hash;
    int64_t lo, hi;
  };
  std::vector<Node> arena;
  std::vector<int64_t> freelist;
  int64_t root_idx;

  explicit RadixTree(int d) : depth(d), root_idx(-1) {
    assert(d >= 0);
    zero.assign(depth + 1, W12ZERO);
    for (int k = 1; k <= depth; k++)
      zero[k] = h2(zero[k - 1], zero[k - 1]);
  }

  RadixTree(const RadixTree&) = delete;
  RadixTree& operator=(const RadixTree&) = delete;
  RadixTree(RadixTree&&) = default;
  RadixTree& operator=(RadixTree&&) = default;

  int64_t alloc(const Node& n) {
    if (!freelist.empty()) {
      int64_t i = freelist.back();
      freelist.pop_back();
      arena[i] = n;
      return i;
    }
    arena.push_back(n);
    return (int64_t)arena.size() - 1;
  }
  void release(int64_t i) { freelist.push_back(i); }

  int first_diff_bit(const Key& a, const Key& b) const {
    for (int l = depth - 1; l >= 0; l--)
      if (tree_bit(a, l) != tree_bit(b, l))
        return l;
    return -1;
  }

  W12 extend(int64_t idx, int to_level) const {
    W12 h = arena[idx].hash;
    for (int L = arena[idx].height + 1; L <= to_level; L++) {
      int bit = L - 1;
      h = tree_bit(arena[idx].key, bit) ? h2(zero[L - 1], h) : h2(h, zero[L - 1]);
    }
    return h;
  }
  void rehash(int64_t idx) {
    if (arena[idx].leaf)
      return;
    int H = arena[idx].height;
    arena[idx].hash = h2(extend(arena[idx].lo, H - 1), extend(arena[idx].hi, H - 1));
  }

  void tree_insert(const Key& k, const W12& val) {
    if (root_idx < 0) {
      root_idx = alloc({true, 0, k, val, -1, -1});
      return;
    }
    std::vector<int64_t> path;
    int64_t parent = -1;
    bool pside = false;
    int64_t cur = root_idx;
    while (true) {
      int d = first_diff_bit(k, arena[cur].key);
      bool isleaf = arena[cur].leaf;
      int H = arena[cur].height;
      if (isleaf && d < 0) {
        arena[cur].hash = val;
        break;
      }
      if (!isleaf && d < H) {
        path.push_back(cur);
        parent = cur;
        pside = tree_bit(k, H - 1);
        cur = pside ? arena[cur].hi : arena[cur].lo;
        continue;
      }
      int64_t nl = alloc({true, 0, k, val, -1, -1});
      bool kside = tree_bit(k, d);
      Node br{false, d + 1, k, W12ZERO, -1, -1};
      if (kside) {
        br.hi = nl;
        br.lo = cur;
      } else {
        br.lo = nl;
        br.hi = cur;
      }
      int64_t bi = alloc(br);
      if (parent < 0)
        root_idx = bi;
      else if (pside)
        arena[parent].hi = bi;
      else
        arena[parent].lo = bi;
      rehash(bi);
      break;
    }
    for (int64_t i = (int64_t)path.size() - 1; i >= 0; i--)
      rehash(path[i]);
  }

  void tree_remove(const Key& k) {
    if (root_idx < 0)
      return;
    std::vector<int64_t> path;
    int64_t parent = -1;
    bool pside = false;
    int64_t cur = root_idx;
    while (!arena[cur].leaf) {
      path.push_back(cur);
      parent = cur;
      pside = tree_bit(k, arena[cur].height - 1);
      cur = pside ? arena[cur].hi : arena[cur].lo;
    }
    if (arena[cur].key != k)
      return;
    release(cur);
    if (parent < 0) {
      root_idx = -1;
      return;
    }
    int64_t sib = pside ? arena[parent].lo : arena[parent].hi;
    path.pop_back();
    int64_t gp = path.empty() ? -1 : path.back();
    if (gp < 0)
      root_idx = sib;
    else if (tree_bit(k, arena[gp].height - 1))
      arena[gp].hi = sib;
    else
      arena[gp].lo = sib;
    release(parent);
    for (int64_t i = (int64_t)path.size() - 1; i >= 0; i--)
      rehash(path[i]);
  }

  W12 root_incremental() const { return root_idx < 0 ? zero[depth] : extend(root_idx, depth); }

  W12 root_rec(const std::vector<std::pair<Key, W12>>& items, int level) const {
    if (items.empty())
      return zero[level];
    if (level == 0)
      return items[0].second;
    int bit = level - 1;
    std::vector<std::pair<Key, W12>> z, o;
    for (auto& it : items) {
      if (tree_bit(it.first, bit))
        o.push_back(it);
      else
        z.push_back(it);
    }
    return h2(root_rec(z, level - 1), root_rec(o, level - 1));
  }
  // Reference root computed by a full rebuild from the occupied set.
  W12 root_full() const {
    std::vector<std::pair<Key, W12>> items(occ.begin(), occ.end());
    return root_rec(items, depth);
  }
  // Returns true if the incremental root equals the full-rebuild root.
  bool self_check() const { return root_incremental() == root_full(); }
};

// The coin state tree keyed by canonical commitment Words.
struct StateTree : RadixTree<W12> {
  explicit StateTree(int d) : RadixTree<W12>(d) { assert(d <= MAX_DEPTH); }

  void insert(const W12& c) {
    // Keys are derived from limb bits, so a non-canonical limb would diverge from the Rust oracle.
    assert(is_canonical(c));
    W12 k = pkey(c, depth);
    occ[k] = c;
    tree_insert(k, c);
  }
  void remove(const W12& c) {
    W12 k = pkey(c, depth);
    occ.erase(k);
    tree_remove(k);
  }
  bool contains(const W12& c) const {
    auto it = occ.find(pkey(c, depth));
    return it != occ.end() && it->second == c;
  }
  W12 root() const {
    W12 r = root_incremental();
#ifdef STATE_TREE_SELFCHECK
    assert(r == root_full());
#endif
    return r;
  }
};

// Recomputes a root from a leaf, its path bits and sibling hashes (membership check).
static inline W12 recompute(const W12& leaf, const std::vector<bool>& bits, const std::vector<W12>& path) {
  W12 cur = leaf;
  for (size_t l = 0; l < path.size(); l++)
    cur = bits[l] ? h2(path[l], cur) : h2(cur, path[l]);
  return cur;
}
}
