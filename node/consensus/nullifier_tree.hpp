// Bridge-in nullifier set (def:nullifierset): a sorted indexed Merkle tree.
// Depth 30, keys domain-separated by DOM_NULLIFIER, with a sentinel leaf at index 0 so the genesis
// root differs from the state-tree genesis root. Non-membership is shown by the low leaf whose
// value is below the key and whose next pointer is above it; insertion splices in one new leaf.
// An ordered mutation journal makes a block's inserts exactly revertible on reorg (rule:reorg).
// The C++ side is authoritative; prover/validity/src/nullifier_w24.rs mirrors it and
// conformance/nullifier_kats.json pins both.
#pragma once
#include <array>
#include <cstdint>
#include <map>
#include <vector>
#include "state_tree.hpp"
#include "indexed_merkle.hpp"

namespace specie_core {

// Indexed Merkle tree of spent bridge-in nullifiers with a revertible insertion journal.
struct NullifierTree {
  using W = W12;
  static constexpr int DEPTH = 30;
  static constexpr uint32_t DOM_NULLIFIER = 0x4E554C4Cu;

  struct Leaf {
    W v{};
    uint64_t next_index = 0;
    W next_value{};
  };
  // spec: rule:reorg
  // Journal entry recording the splice needed to undo one insertion.
  struct Undo {
    uint64_t new_index;
    uint64_t low_index;
    uint64_t low_prev_next_index;
    W low_prev_next_value;
  };

  std::map<uint64_t, Leaf> leaves;
  uint64_t H = 1;
  std::vector<Undo> journal;

  NullifierTree() { leaves[0] = Leaf{W12ZERO, 0, W12ZERO}; }

  static W limb0(uint32_t x) {
    W w = W12ZERO;
    w[0] = x % KB::P;
    return w;
  }
  // Tree key of a nullifier, bound to its source chain id.
  static W nf_key(const W& chain_id, const W& nf) { return h2(chain_id, h2(nf, limb0(DOM_NULLIFIER))); }
  static W leaf_hash(const Leaf& l) { return h2(l.v, h2(l.next_value, limb0((uint32_t)l.next_index))); }
  std::vector<std::pair<uint64_t, W>> occupied() const {
    std::vector<std::pair<uint64_t, W>> v;
    for (auto& kv : leaves)
      v.push_back({kv.first, leaf_hash(kv.second)});
    return v;
  }
  W root() const { return imt::root<DEPTH>(occupied()); }
  std::vector<W> path(uint64_t index) const { return imt::path<DEPTH>(index, occupied()); }
  static W root_from_path(uint64_t index, const W& leaf, const std::vector<W>& p) {
    return imt::root_from_path(index, leaf, p);
  }
  // Index of the leaf whose range contains v, or UINT64_MAX if none.
  uint64_t low_leaf(const W& v) const {
    for (auto& kv : leaves) {
      bool below = imt::word_lt(kv.second.v, v);
      bool above = imt::is_inf(kv.second.next_value) || imt::word_lt(v, kv.second.next_value);
      if (below && above)
        return kv.first;
    }
    return UINT64_MAX;
  }
  bool contains_key(const W& v) const {
    for (auto& kv : leaves)
      if (kv.second.v == v)
        return true;
    return false;
  }
  // Inserts a nullifier and returns its leaf index, or UINT64_MAX if present or the tree is full.
  uint64_t insert(const W& chain_id, const W& nf) {
    SPECIE_ENSURE(is_canonical(chain_id),
                  "nullifier insert: non-canonical chain_id limb (>= p) -- consensus input violation");
    SPECIE_ENSURE(is_canonical(nf), "nullifier insert: non-canonical nf limb (>= p) -- consensus input violation");
    W v = nf_key(chain_id, nf);
    if (contains_key(v))
      return UINT64_MAX;
    uint64_t low = low_leaf(v);
    SPECIE_ENSURE(low != UINT64_MAX, "nullifier insert: no low leaf (sentinel missing / unclosed list)");
    Leaf ll = leaves[low];
    if (H >= (1ull << DEPTH))
      return UINT64_MAX;
    uint64_t j = H++;
    leaves[j] = Leaf{v, ll.next_index, ll.next_value};
    leaves[low].next_index = j;
    leaves[low].next_value = v;
    journal.push_back(Undo{j, low, ll.next_index, ll.next_value});
    return j;
  }

  // Returns a journal position that revert_to can roll back to.
  size_t checkpoint() const { return journal.size(); }
  // Undoes the most recent insertion; returns false if the journal is empty.
  bool revert_last() {
    if (journal.empty())
      return false;
    Undo u = journal.back();
    journal.pop_back();
    leaves.erase(u.new_index);
    auto it = leaves.find(u.low_index);
    SPECIE_ENSURE(it != leaves.end(), "nullifier revert_last: journalled low leaf absent");
    it->second.next_index = u.low_prev_next_index;
    it->second.next_value = u.low_prev_next_value;
    H = u.new_index;
    return true;
  }
  // Undoes insertions until the journal is back at checkpoint cp.
  void revert_to(size_t cp) {
    while (journal.size() > cp)
      revert_last();
  }
};

}
