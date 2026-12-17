// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Coinbase-maturity ring: the node-side structure that holds coinbase outputs until they mature.
// A coinbase enters the ring at slot (height mod N) and becomes spendable N blocks later, when its
// slot is popped. N is the slot count and the per-chain maturity (mainnet and testnet 128 = 2^7,
// regtest 8 = 2^3). N must be a power of two.
// The algorithm matches the vendored state-tree ring (leaf = fold of a slot's coinbase commitments,
// root = Merkle root over the N slot leaves) but takes the slot count at runtime; at N = 128 the
// result is byte-identical to the reference ring.
// The ring is a pure function of the last N blocks' coinbase commitments, so the node derives it from
// chain history and keeps no separate durable ring store.
#pragma once

#include <consensus/ring.hpp>
#include <consensus/state_tree.hpp>

#include <array>
#include <cassert>
#include <cstdint>
#include <vector>

#include <ledger/word_codec.h>

namespace specie::chainstate {

using W12 = specie_core::W12;

// Converts 48 raw commitment bytes (per-limb little-endian) to a W12, as the prover folds them.
inline W12 WordToW12(const uint8_t* w) {
  return specie::ledger::WordFromBytes(w);
}

// Converts a W12 to 48 raw bytes (per-limb little-endian); inverse of WordToW12.
inline void W12ToWord(const W12& c, uint8_t* out) {
  specie::ledger::WordToBytes(c, out);
}

// A maturity ring of a power-of-two number of slots, each holding one block's coinbase commitments.
struct CoinbaseMaturityRing {
  std::vector<std::vector<W12>> data;

  explicit CoinbaseMaturityRing(size_t slots) : data(slots) {
    // The Merkle fold halves each level, so a non-power-of-two count would drop a slot and give a
    // wrong root; zero slots would be undefined behavior.
    assert(slots > 0 && (slots & (slots - 1)) == 0 && "coinbase-maturity ring slot count must be a power of two");
  }

  size_t slots() const { return data.size(); }
  size_t slot_of(uint64_t height) const { return (size_t)(height % (uint64_t)data.size()); }

  // The leaf is arity-binding: leaf([]) = h2(0,0), leaf([c0]) = h2(c0,0), leaf([c0,c1]) = h2(c0,c1).
  // Two lanes suffice because a block carries at most two coinbase outputs.
  // Slot leaf: h2 over exactly two lanes, padding missing commitments with zero; fails closed above MAXCB.
  static W12 leaf_of(const std::vector<W12>& items) {
    SPECIE_ENSURE(items.size() <= specie_core::RING_SLOT_LANES,
                  "ring slot holds at most RING_SLOT_LANES == MAXCB coinbase commitments");
    const W12 c0 = items.size() > 0 ? items[0] : specie_core::W12ZERO;
    const W12 c1 = items.size() > 1 ? items[1] : specie_core::W12ZERO;
    return specie_core::h2(c0, c1);
  }
  W12 leaf(size_t i) const { return leaf_of(data[i]); }

  void push(size_t i, const std::vector<W12>& coins) {
    SPECIE_ENSURE(coins.size() <= specie_core::RING_SLOT_LANES,
                  "ring slot holds at most RING_SLOT_LANES == MAXCB coinbase commitments");
    data[i] = coins;
  }
  std::vector<W12> pop(size_t i) {
    std::vector<W12> v = std::move(data[i]);
    data[i].clear();
    return v;
  }

  // Merkle root over the slot leaves; for a single slot it equals that slot's leaf.
  W12 root() const {
    std::vector<W12> level(data.size());
    for (size_t i = 0; i < data.size(); ++i)
      level[i] = leaf(i);
    while (level.size() > 1) {
      std::vector<W12> nx(level.size() / 2);
      for (size_t j = 0; j < nx.size(); ++j)
        nx[j] = specie_core::h2(level[2 * j], level[2 * j + 1]);
      level = std::move(nx);
    }
    return level[0];
  }
};

// Root of an empty ring of the given slot count.
inline W12 RingGenesisRoot(size_t slots) {
  return CoinbaseMaturityRing(slots).root();
}

}
