// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Reference persistent engine for the index-keyed ledger tree.
// It stores the tree in a node store and writes the allocator (high-water mark and free-set bitmap)
// and the commitment-to-index map as one auxiliary blob in the same atomic checkpoint. Reopen
// recovers root, high-water mark, free-set and map directly, with no O(live) rebuild from the tree.
// The incremental engine in indexed_engine_inc.hpp is the production-shaped form of this design.
#pragma once

#include "indexed_ledger.hpp"
#include "state_engine.hpp"

#include <cstdint>
#include <map>
#include <set>
#include <vector>

namespace specie_core {

// Encodes a ledger index as a tree key held entirely in limb 0.
static inline W12 idx_w8(uint64_t i) {
  W12 w = W12ZERO;
  w[0] = (uint32_t)i;
  return w;
}

// Persistent index-keyed ledger state whose allocator and map ride in one aux blob.
template <class Backend = MemBackend> struct PersistIndexedState {
  PersistTree<Backend> tree;
  LedgerAllocator alloc;
  std::map<W12, std::set<uint64_t>> map;

  explicit PersistIndexedState(int depth = LEDGER_DEPTH) : tree(depth) {
    // Depth above 31 would alias index i and i+2^31 onto one leaf, because idx_w8 fills only limb 0.
    SPECIE_ENSURE(depth <= 31, "PersistIndexedState: depth > 31 — idx_w8 only keys 31 index bits (aliasing)");
  }

  W12 root() const { return tree.root(); }

  // Inserts a commitment at the next allocated index; duplicate values get fresh indices.
  LedgerReject create(const W12& c) {
    if (c == W12ZERO)
      return LedgerReject::CommitmentIsEmpty;
    SPECIE_ENSURE(is_canonical(c), "create: non-canonical commitment limb (>= p) -- consensus input violation");
    uint64_t i;
    bool fresh;
    if (!alloc.allocate(i, fresh))
      return LedgerReject::CapacityExhausted;
    OpDelta d;
    tree.tree_insert(idx_w8(i), c, d);
    map[c].insert(i);
    return LedgerReject::Ok;
  }
  // Removes the smallest-index coin holding this commitment and defers freeing its slot.
  LedgerReject spend(const W12& c) {
    auto it = map.find(c);
    if (it == map.end() || it->second.empty())
      return LedgerReject::InputNotInState;
    uint64_t i = *it->second.begin();
    it->second.erase(i);
    if (it->second.empty())
      map.erase(it);
    OpDelta d;
    tree.tree_remove(idx_w8(i), d);
    alloc.defer_free(i);
    return LedgerReject::Ok;
  }

  // Serializes the high-water mark, free-set bitmap and map into the aux blob.
  std::vector<uint8_t> serialize_aux() const {
    std::vector<uint8_t> o;
    auto put64 = [&](uint64_t x) {
      for (int b = 0; b < 8; b++)
        o.push_back((x >> (8 * b)) & 0xff);
    };
    auto put32 = [&](uint32_t x) {
      for (int b = 0; b < 4; b++)
        o.push_back((x >> (8 * b)) & 0xff);
    };
    put64(alloc.h);
    uint64_t nbytes = (alloc.h + 7) / 8;
    put64(nbytes);
    std::vector<uint8_t> bm(nbytes, 0);
    for (uint64_t f : alloc.free)
      bm[f / 8] |= (uint8_t)(1u << (f % 8));
    o.insert(o.end(), bm.begin(), bm.end());
    uint32_t pairs = 0;
    for (auto& [c, set] : map)
      pairs += (uint32_t)set.size();
    put32(pairs);
    for (auto& [c, set] : map)
      for (uint64_t i : set) {
        for (size_t j = 0; j < W12_LIMBS; j++)
          put32(c[j]);
        put32((uint32_t)i);
      }
    return o;
  }
  // Parses and validates an aux blob; returns false on any truncation or inconsistency.
  [[nodiscard]] bool deserialize_aux(const std::vector<uint8_t>& b) {
    size_t p = 0;
    auto avail = [&](uint64_t n) { return n <= (uint64_t)(b.size() - p); };
    auto g64 = [&](uint64_t& x) {
      if (!avail(8))
        return false;
      x = 0;
      for (int k = 0; k < 8; k++)
        x |= (uint64_t)b[p++] << (8 * k);
      return true;
    };
    auto g32 = [&](uint32_t& x) {
      if (!avail(4))
        return false;
      x = 0;
      for (int k = 0; k < 4; k++)
        x |= (uint32_t)b[p++] << (8 * k);
      return true;
    };
    uint64_t nbytes = 0;
    if (!g64(alloc.h) || !g64(nbytes))
      return false;
    alloc.free.clear();
    alloc.pending.clear();
    if (!avail(nbytes))
      return false;
    for (uint64_t by = 0; by < nbytes; by++) {
      uint8_t byte = b[p++];
      for (int bit = 0; bit < 8; bit++)
        if (byte & (1u << bit)) {
          uint64_t idx = by * 8 + bit;
          if (idx < alloc.h)
            alloc.free.insert(idx);
        }
    }
    map.clear();
    uint32_t pairs = 0;
    if (!g32(pairs))
      return false;
    for (uint32_t k = 0; k < pairs; k++) {
      W12 c;
      for (size_t j = 0; j < W12_LIMBS; j++)
        if (!g32(c[j]))
          return false;
      uint32_t i = 0;
      if (!g32(i))
        return false;
      map[c].insert(i);
    }
    if (p != b.size())
      return false;
    if (alloc.h > LEDGER_CAPACITY)
      return false;
    for (uint64_t f : alloc.free)
      if (f >= alloc.h)
        return false;
    for (auto& [c, idxs] : map)
      for (uint64_t i : idxs)
        if (i >= alloc.h)
          return false;
    return true;
  }

  // Promotes deferred frees, stages the aux blob and checkpoints the tree atomically.
  void commit() {
    alloc.commit_frees();
    tree.store.backend.set_aux(serialize_aux());
    tree.commit();
  }
  // Reloads tree root and aux blob; false means the store must be reindexed from blocks.
  bool reopen() {
    if (!tree.reopen())
      return false;
    if (!deserialize_aux(tree.store.backend.get_aux()))
      return false;
    return check_consistency() == Consistency::Ok;
  }

  enum class Consistency { Ok, FreeIndexOutOfRange, TreeCorrupt, MapCountMismatch, MapTreeMismatch, TreeLeafMismatch };

  // Cheap check that every free index lies below the high-water mark.
  Consistency check_consistency() const {
    for (uint64_t i : alloc.free)
      if (i >= alloc.h)
        return Consistency::FreeIndexOutOfRange;
    return Consistency::Ok;
  }

  // Deep audit of tree hashes and map-to-leaf correspondence; run only on a committed checkpoint.
  Consistency check_consistency_full() const {
    Consistency c = check_consistency();
    if (c != Consistency::Ok)
      return c;
    if (!tree.deep_audit())
      return Consistency::TreeCorrupt;
    uint64_t pairs = 0;
    for (auto& [k, s] : map)
      pairs += (uint64_t)s.size();
    if (pairs != alloc.h - alloc.free.size())
      return Consistency::MapCountMismatch;
    std::map<uint64_t, W12> leaf_val;
    for (const NodeId& id : tree.reachable()) {
      NodeRec n = tree.g(id);
      if (n.leaf)
        leaf_val[(uint64_t)n.key[0]] = n.hash;
    }
    if ((uint64_t)leaf_val.size() != alloc.h - alloc.free.size())
      return Consistency::TreeLeafMismatch;
    for (auto& [c2, idxs] : map)
      for (uint64_t i : idxs) {
        auto it = leaf_val.find(i);
        if (it == leaf_val.end() || !(it->second == c2))
          return Consistency::MapTreeMismatch;
      }
    return Consistency::Ok;
  }
};

}
