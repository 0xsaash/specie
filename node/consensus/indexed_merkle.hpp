// Shared math for sorted indexed Merkle trees (spec def:nullifierset / def:registry).
// Provides the leaf-independent core: key ordering, the zero-ladder of empty subtree roots, subtree
// roots, sibling paths and the fold of a path back to a root. The nullifier tree and the registry
// tree reuse it and differ only in their leaf payload.
// Results are byte-identical to the corresponding Rust folds; each tree's root is pinned by the
// conformance known-answer tests.
#pragma once
#include <cstdint>
#include <utility>
#include <vector>
#include "state_tree.hpp"

namespace specie_core::imt {

// Orders keys as 12-limb integers, most significant limb first.
inline bool word_lt(const W12& a, const W12& b) {
  for (int i = 11; i >= 0; i--)
    if (a[i] != b[i])
      return a[i] < b[i];
  return false;
}
// Tells whether a key is the zero word that stands for infinity.
inline bool is_inf(const W12& w) {
  return w == W12ZERO;
}

// Fills z with the roots of empty subtrees at each level, from the zero leaf up.
template <int DEPTH> void zero_ladder(W12 z[DEPTH + 1]) {
  z[0] = W12ZERO;
  for (int k = 0; k < DEPTH; k++)
    z[k + 1] = h2(z[k], z[k]);
}
// Computes the root of a subtree at a level from its occupied leaves.
template <int DEPTH>
W12 subtree_root(const std::vector<std::pair<uint64_t, W12>>& occ, int level, const W12 z[DEPTH + 1]) {
  if (occ.empty())
    return z[level];
  if (level == 0)
    return occ[0].second;
  int bit = level - 1;
  std::vector<std::pair<uint64_t, W12>> lft, rgt;
  for (auto& e : occ)
    (((e.first >> bit) & 1) == 0 ? lft : rgt).push_back(e);
  return h2(subtree_root<DEPTH>(lft, level - 1, z), subtree_root<DEPTH>(rgt, level - 1, z));
}
// Computes the tree root from the occupied (index, leaf) pairs.
template <int DEPTH> W12 root(const std::vector<std::pair<uint64_t, W12>>& occ) {
  W12 z[DEPTH + 1];
  zero_ladder<DEPTH>(z);
  return subtree_root<DEPTH>(occ, DEPTH, z);
}
// Returns the sibling hashes from leaf level to the root for an index.
template <int DEPTH> std::vector<W12> path(uint64_t index, const std::vector<std::pair<uint64_t, W12>>& occ) {
  W12 z[DEPTH + 1];
  zero_ladder<DEPTH>(z);
  std::vector<W12> sibs;
  for (int level = 0; level < DEPTH; level++) {
    uint64_t want_hi = index >> (level + 1);
    uint64_t ibit = (index >> level) & 1;
    std::vector<std::pair<uint64_t, W12>> sib;
    for (auto& e : occ)
      if ((e.first >> (level + 1)) == want_hi && (((e.first >> level) & 1) != ibit))
        sib.push_back(e);
    sibs.push_back(subtree_root<DEPTH>(sib, level, z));
  }
  return sibs;
}
// Folds a leaf up its sibling path to the root implied by the index bits.
inline W12 root_from_path(uint64_t index, const W12& leaf, const std::vector<W12>& p) {
  W12 node = leaf;
  for (int level = 0; level < (int)p.size(); level++)
    node = (((index >> level) & 1) == 0) ? h2(node, p[level]) : h2(p[level], node);
  return node;
}

}
