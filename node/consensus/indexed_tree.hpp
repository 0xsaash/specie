// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Index-keyed sparse Merkle tree for the ledger, over the Poseidon2-KoalaBear hash.
// The leaf value is the commitment and the key is a sequential index, whose bits (least significant
// first) are the path; spending deletes the leaf. It is the compact radix tree of the state tree,
// keyed by a depth-bit index instead of a 372-bit commitment word.
// Roots agree byte for byte with the Rust implementation, which serves as the differential oracle.
#pragma once

#include "state_tree.hpp"

#include <cstdint>

namespace specie_core {

// Depth of the ledger tree.
static const int LEDGER_DEPTH = 30;
// Number of leaf slots, 2^LEDGER_DEPTH.
static const uint64_t LEDGER_CAPACITY = (uint64_t)1 << LEDGER_DEPTH;

// Sparse Merkle tree keyed by leaf index with an incremental root.
struct IndexedTree : RadixTree<uint64_t> {
  explicit IndexedTree(int d = LEDGER_DEPTH) : RadixTree<uint64_t>(d) { assert(d <= 63); }

  // Sets the leaf at an index to a canonical commitment.
  void insert_at(uint64_t index, const W12& commitment) {
    assert(is_canonical(commitment));
    // Bound against this instance's depth: the fixed capacity would alias indices in a shallow tree.
    assert(index < ((uint64_t)1 << depth));
    occ[index] = commitment;
    tree_insert(index, commitment);
  }
  // Clears the leaf at an index.
  void remove_at(uint64_t index) {
    occ.erase(index);
    tree_remove(index);
  }
  // Returns the leaf at an index, or zero if empty.
  W12 get(uint64_t index) const {
    auto it = occ.find(index);
    return it == occ.end() ? W12ZERO : it->second;
  }
  // Returns the current root.
  W12 root() const { return root_incremental(); }
};

}
