// Coinbase maturity ring, the C++ mirror of the Rust prover's ring module.
// A per-network Merkle tree of 2^depth slots with root Q. A block's coinbase commitments enter slot
// height % slots instead of the state tree, and join the state tree `slots` blocks later when the slot
// is popped. A slot leaf is h2(c0, c1) with absent lanes ZERO, so an empty slot is h2(ZERO,ZERO).
// Depth is a chain parameter (mainnet RING_DEPTH = 7, 128 slots; regtest 3). The root must match the
// Rust ring root byte for byte at the same depth.
#pragma once
#include <array>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include "state_tree.hpp"
namespace specie_core {

static const int RING_DEPTH = 7;
static const size_t RING_SLOT_LANES = 2;
static const size_t RING_SLOTS = (size_t)1 << RING_DEPTH;

// Per-network coinbase ring: slots of in-flight coinbase commitments with a Merkle root.
struct CoinbaseRing {
  size_t depth;
  std::vector<std::vector<W12>> data;
  CoinbaseRing() : CoinbaseRing((size_t)RING_DEPTH) {}
  // spec: def:ring
  // Aborts unless the ring depth is within the consensus range [1, 32].
  static void require_ring_depth(size_t d) {
    if (d < 1 || d > 32) {
      std::fprintf(stderr, "coinbase-ring depth %zu outside the consensus range [1, 32] (spec def:ring)\n", d);
      std::abort();
    }
  }
  explicit CoinbaseRing(size_t d) : depth((require_ring_depth(d), d)), data((size_t)1 << d) {}

  size_t slots() const { return (size_t)1 << depth; }
  size_t slot_of(uint64_t height) const { return (size_t)(height % (uint64_t)slots()); }

  // Two-lane arity-binding slot leaf h2(c0, c1), absent lanes ZERO; fails closed above two items.
  static W12 leaf_of(const std::vector<W12>& items) {
    SPECIE_ENSURE(items.size() <= RING_SLOT_LANES,
                  "ring slot holds at most RING_SLOT_LANES == MAXCB coinbase commitments");
    const W12 c0 = items.size() > 0 ? items[0] : W12ZERO;
    const W12 c1 = items.size() > 1 ? items[1] : W12ZERO;
    return h2(c0, c1);
  }
  W12 leaf(size_t i) const { return leaf_of(data[i]); }

  void push(size_t i, const std::vector<W12>& coins) { data[i] = coins; }
  std::vector<W12> pop(size_t i) {
    std::vector<W12> v = std::move(data[i]);
    data[i].clear();
    return v;
  }

  W12 root() const {
    std::vector<W12> level(slots());
    for (size_t i = 0; i < slots(); i++)
      level[i] = leaf(i);
    while (level.size() > 1) {
      std::vector<W12> nx(level.size() / 2);
      for (size_t j = 0; j < nx.size(); j++)
        nx[j] = h2(level[2 * j], level[2 * j + 1]);
      level = std::move(nx);
    }
    return level[0];
  }
  std::vector<W12> path(size_t i) const {
    std::vector<W12> level(slots());
    for (size_t j = 0; j < slots(); j++)
      level[j] = leaf(j);
    std::vector<W12> sibs;
    size_t idx = i;
    while (level.size() > 1) {
      sibs.push_back(level[idx ^ 1]);
      std::vector<W12> nx(level.size() / 2);
      for (size_t j = 0; j < nx.size(); j++)
        nx[j] = h2(level[2 * j], level[2 * j + 1]);
      level = std::move(nx);
      idx >>= 1;
    }
    return sibs;
  }
};

// Root of the empty ring at mainnet depth.
inline W12 q_genesis() {
  return CoinbaseRing().root();
}
// Root of the empty ring at the given per-network depth.
inline W12 q_genesis_at(size_t depth) {
  return CoinbaseRing(depth).root();
}

}
