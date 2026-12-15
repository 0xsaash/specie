// Width-24 history accumulator: an append-only frontier (Merkle mountain range) over block ids.
// Leaves, internal nodes and the final peak bagging are domain-separated Poseidon2 hashes
// (DOM_HIST_LEAF / NODE / BAG). HistFrontier keeps one peak per set bit of the leaf count, appends in
// O(log n), and yields a root that binds the count. It also verifies that a leaf sits at a given
// chronological position using an authentication path inside its covering peak.

#pragma once
#include "poseidon2_w24.hpp"
#include <array>
#include <cstdint>
#include <vector>

namespace specie_core {

static const uint32_t DOM_HIST_LEAF = 0x484C4546u;
static const uint32_t DOM_HIST_NODE = 0x484E4F44u;
static const uint32_t DOM_HIST_BAG = 0x48424147u;
static const int HIST_PEAKS = 24;
static const uint64_t HIST_MAX_COUNT = (1ull << 24) - 1;
static const uint64_t HIST_MAX_HEIGHT = HIST_MAX_COUNT - 1;

// Splits a 32-byte id into 16 little-endian 16-bit groups, the form the fold threads.
inline void hist_id_groups(const uint8_t* id32, uint32_t* g16) {
  for (int g = 0; g < 16; g++)
    g16[g] = (uint32_t)id32[2 * g] | ((uint32_t)id32[2 * g + 1] << 8);
}
inline void hist_leaf_of_groups(const uint32_t* g16, uint32_t* out) {
  uint32_t st[24];
  for (int i = 0; i < 24; i++)
    st[i] = 0;
  st[0] = DOM_HIST_LEAF;
  for (int i = 0; i < 16; i++)
    st[1 + i] = g16[i];
  permute24(st);
  for (int i = 0; i < 12; i++)
    out[i] = st[i];
}
inline void hist_leaf(const uint8_t* id32, uint32_t* out) {
  uint32_t g[16];
  hist_id_groups(id32, g);
  hist_leaf_of_groups(g, out);
}
inline void hist_tagged2(const uint32_t* a, const uint32_t* b, uint32_t tag, uint32_t* out) {
  uint32_t inner[12];
  hash_two_n12(a, b, inner);
  uint32_t dom[12];
  for (int i = 0; i < 12; i++)
    dom[i] = 0;
  dom[0] = tag;
  hash_two_n12(inner, dom, out);
}
inline void hist_node(const uint32_t* l, const uint32_t* r, uint32_t* out) {
  hist_tagged2(l, r, DOM_HIST_NODE, out);
}
inline void hist_bag_step(const uint32_t* pk, const uint32_t* acc, uint32_t* out) {
  hist_tagged2(pk, acc, DOM_HIST_BAG, out);
}

struct HistFrontier {
  W12 peaks[HIST_PEAKS];
  uint64_t count = 0;
  HistFrontier() {
    for (int i = 0; i < HIST_PEAKS; i++)
      peaks[i].fill(0);
  }
  bool occupied(int i) const { return ((count >> i) & 1) == 1; }
  // Appends a leaf; returns false if the frontier is already at capacity.
  bool append(const uint32_t* x) {
    if (count > HIST_MAX_HEIGHT)
      return false;
    bool carry = true;
    W12 carry_val;
    for (int i = 0; i < 12; i++)
      carry_val[i] = x[i];
    for (int i = 0; i < HIST_PEAKS; i++) {
      bool bit = ((count >> i) & 1) == 1;
      W12 merged;
      hist_node(peaks[i].data(), carry_val.data(), merged.data());
      bool do_merge = carry && bit, do_land = carry && !bit;
      if (do_merge)
        peaks[i].fill(0);
      else if (do_land)
        peaks[i] = carry_val;
      if (do_merge)
        carry_val = merged;
      carry = do_merge;
    }
    count += 1;
    return true;
  }
  W12 root() const {
    W12 acc;
    acc.fill(0);
    acc[0] = DOM_HIST_BAG;
    acc[1] = (uint32_t)count;
    for (int i = HIST_PEAKS - 1; i >= 0; i--)
      if (occupied(i)) {
        W12 t;
        hist_bag_step(peaks[i].data(), acc.data(), t.data());
        acc = t;
      }
    return acc;
  }
  // Finds the occupied peak covering leaf h and its start; false if h >= count.
  bool covering_peak(uint64_t h, int& slot, uint64_t& start) const {
    if (h >= count)
      return false;
    start = 0;
    for (int k = HIST_PEAKS - 1; k >= 0; k--) {
      if (!occupied(k))
        continue;
      uint64_t size = 1ull << k;
      if (h < start + size) {
        slot = k;
        return true;
      }
      start += size;
    }
    return false;
  }
  // Checks that leaf_h is at position h of this frontier using the path within its peak.
  bool verify_leaf_at(uint64_t h, const uint32_t* leaf_h, const std::vector<W12>& path) const {
    int k;
    uint64_t start;
    if (!covering_peak(h, k, start))
      return false;
    if ((int)path.size() != k)
      return false;
    uint64_t pos = h - start;
    W12 cur;
    for (int i = 0; i < 12; i++)
      cur[i] = leaf_h[i];
    for (int l = 0; l < k; l++) {
      W12 t;
      if (((pos >> l) & 1) == 0)
        hist_node(cur.data(), path[l].data(), t.data());
      else
        hist_node(path[l].data(), cur.data(), t.data());
      cur = t;
    }
    return cur == peaks[k];
  }
};

}
