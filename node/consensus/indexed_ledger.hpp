// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Reference C++ ledger state machine over the index-keyed tree.
// It holds the deterministic index allocator, the commitment-to-index multimap, block application
// in canonical order with deferred frees, and exact revert. It also holds the consensus applicator
// for explicit placement, where each block records the slot of every input and output and consensus
// validates them, and the reference producer policy that generates such placements.
// The in-memory engine is the differential oracle for the durable engines and agrees with the
// Rust implementation on root, high-water mark, free-set and reject code for every block.
#pragma once

#include "indexed_tree.hpp"

#include <algorithm>
#include <cstdint>
#include <map>
#include <set>
#include <vector>

namespace specie_core {

// spec: def:placement
// Reasons a ledger operation or block is rejected; ordinals are stable and mirrored by the node.
enum class LedgerReject {
  Ok,
  CommitmentIsEmpty,
  InputNotInState,
  CapacityExhausted,
  IndexOutOfRange,
  InputSlotMismatch,
  InputSlotConsumed,
  OutputSlotOccupied
};

// One reversible allocator mutation recorded in an allocator journal.
struct AllocPrim {
  enum Kind { SetH, FreeIns, FreeErase, HoleIns, HoleErase, PendIns, PendErase };
  Kind kind;
  uint64_t a = 0;
  uint64_t b = 0;
};
using AllocJournal = std::vector<AllocPrim>;

// Encodes an allocator journal as a u32le count followed by 17-byte records.
inline std::vector<uint8_t> alloc_journal_encode(const AllocJournal& j) {
  auto put64 = [](std::vector<uint8_t>& o, uint64_t x) {
    for (int b = 0; b < 8; b++)
      o.push_back((uint8_t)((x >> (8 * b)) & 0xff));
  };
  std::vector<uint8_t> out;
  out.reserve(4 + 17 * j.size());
  for (int b = 0; b < 4; b++)
    out.push_back((uint8_t)(((uint32_t)j.size() >> (8 * b)) & 0xff));
  for (const AllocPrim& p : j) {
    out.push_back((uint8_t)p.kind);
    put64(out, p.a);
    put64(out, p.b);
  }
  return out;
}
// Tells whether a primitive's kind and values are individually well-formed.
inline bool alloc_prim_valid(const AllocPrim& p) {
  switch (p.kind) {
  case AllocPrim::HoleIns:
  case AllocPrim::HoleErase:
    return p.a < p.b && p.b <= LEDGER_CAPACITY;
  case AllocPrim::FreeIns:
  case AllocPrim::FreeErase:
  case AllocPrim::PendIns:
  case AllocPrim::PendErase:
    return p.a < LEDGER_CAPACITY && p.b == 0;
  case AllocPrim::SetH:
    return p.a <= LEDGER_CAPACITY && p.b == 0;
  default:
    return false;
  }
}

// Decodes an allocator journal, failing closed on bad length, kind or values.
inline bool alloc_journal_decode(const std::vector<uint8_t>& in, AllocJournal& out) {
  if (in.size() < 4)
    return false;
  auto rd64 = [&](size_t p) {
    uint64_t x = 0;
    for (int b = 0; b < 8; b++)
      x |= (uint64_t)in[p + b] << (8 * b);
    return x;
  };
  uint32_t n = 0;
  for (int b = 0; b < 4; b++)
    n |= (uint32_t)in[b] << (8 * b);
  if (in.size() != (size_t)4 + (size_t)17 * n)
    return false;
  AllocJournal tmp;
  tmp.reserve(n);
  for (uint32_t k = 0; k < n; k++) {
    size_t p = 4 + (size_t)17 * k;
    uint8_t kind = in[p];
    if (kind > (uint8_t)AllocPrim::PendErase)
      return false;
    uint64_t a = rd64(p + 1), b = rd64(p + 9);
    if (!alloc_prim_valid(AllocPrim{(AllocPrim::Kind)kind, a, b}))
      return false;
    tmp.push_back(AllocPrim{(AllocPrim::Kind)kind, a, b});
  }
  out = tmp;
  return true;
}

// Deterministic slot allocator: free-set, then lowest hole, then the high-water mark.
struct LedgerAllocator {
  uint64_t h = 0;
  std::set<uint64_t> free;
  // Deferred frees keep a same-block create from reusing a slot spent in that block.
  std::set<uint64_t> pending;
  std::map<uint64_t, uint64_t> holes;

  static void emit(AllocJournal* j, AllocPrim::Kind k, uint64_t a, uint64_t b = 0) {
    if (j)
      j->push_back(AllocPrim{k, a, b});
  }

  // Picks the lowest empty slot from the pre-block free-set, holes or high-water mark.
  bool allocate(uint64_t& out, bool& is_fresh, AllocJournal* j = nullptr) {
    if (!free.empty() && (holes.empty() || *free.begin() < holes.begin()->first)) {
      out = *free.begin();
      free.erase(free.begin());
      emit(j, AllocPrim::FreeErase, out);
      is_fresh = false;
      return true;
    }
    if (!holes.empty()) {
      auto it = holes.begin();
      uint64_t s = it->first, e = it->second;
      holes.erase(it);
      emit(j, AllocPrim::HoleErase, s, e);
      if (s + 1 < e) {
        holes[s + 1] = e;
        emit(j, AllocPrim::HoleIns, s + 1, e);
      }
      out = s;
      is_fresh = false;
      return true;
    }
    if (h < LEDGER_CAPACITY) {
      emit(j, AllocPrim::SetH, h);
      out = h++;
      is_fresh = true;
      return true;
    }
    return false;
  }
  void free_at(uint64_t i, AllocJournal* j = nullptr) {
    SPECIE_ENSURE(i < h, "free_at: index >= high-water (not a handed-out slot)");
    bool inserted = free.insert(i).second;
    SPECIE_ENSURE(inserted, "free_at: slot already free (double-free, weld 9 hard error)");
    emit(j, AllocPrim::FreeIns, i);
  }
  // Queues a spent slot to become allocatable only at the next block boundary.
  void defer_free(uint64_t i, AllocJournal* j = nullptr) {
    SPECIE_ENSURE(i < h, "defer_free: index >= high-water (not a handed-out slot)");
    SPECIE_ENSURE(free.find(i) == free.end(), "defer_free: slot already committed-free (double-free, weld 9)");
    bool queued = pending.insert(i).second;
    SPECIE_ENSURE(queued, "defer_free: slot already pending (double-free within a block, weld 9 hard error)");
    emit(j, AllocPrim::PendIns, i);
  }
  // Records a write at slot i, turning any skipped range below it into a hole.
  void place_at(uint64_t i, AllocJournal* j = nullptr) {
    SPECIE_ENSURE(i < LEDGER_CAPACITY, "place_at: index >= CAPACITY");
    SPECIE_ENSURE(pending.find(i) == pending.end(), "place_at: slot is pending-free (occupied in the parent state)");
    if (i >= h) {
      if (i > h) {
        holes[h] = i;
        emit(j, AllocPrim::HoleIns, h, i);
      }
      emit(j, AllocPrim::SetH, h);
      h = i + 1;
      return;
    }
    if (free.erase(i)) {
      emit(j, AllocPrim::FreeErase, i);
      return;
    }
    auto it = holes.upper_bound(i);
    SPECIE_ENSURE(it != holes.begin(), "place_at: slot below h is neither free nor in a hole");
    --it;
    uint64_t s = it->first, e = it->second;
    SPECIE_ENSURE(i < e, "place_at: slot below h is occupied per the policy bookkeeping");
    holes.erase(it);
    emit(j, AllocPrim::HoleErase, s, e);
    if (s < i) {
      holes[s] = i;
      emit(j, AllocPrim::HoleIns, s, i);
    }
    if (i + 1 < e) {
      holes[i + 1] = e;
      emit(j, AllocPrim::HoleIns, i + 1, e);
    }
  }
  // Re-derives high-water mark and holes from the live index set; clears free and pending.
  void rebuild_from(const std::map<W12, std::set<uint64_t>>& map) {
    std::vector<uint64_t> live;
    for (auto& kv : map)
      live.insert(live.end(), kv.second.begin(), kv.second.end());
    std::sort(live.begin(), live.end());
    h = 0;
    free.clear();
    pending.clear();
    holes.clear();
    uint64_t expect = 0;
    for (uint64_t i : live) {
      if (i > expect)
        holes[expect] = i;
      expect = i + 1;
    }
    h = expect;
  }
  // Moves deferred frees into the free-set at a block boundary.
  void commit_frees(AllocJournal* j = nullptr) {
    for (uint64_t i : pending) {
      free_at(i, j);
      emit(j, AllocPrim::PendErase, i);
    }
    pending.clear();
  }
  bool unfree(uint64_t i, AllocJournal* j = nullptr) {
    if (pending.erase(i)) {
      emit(j, AllocPrim::PendErase, i);
      return false;
    }
    size_t erased = free.erase(i);
    SPECIE_ENSURE(erased == 1, "unfree: slot not in the committed free-set (journal corruption)");
    emit(j, AllocPrim::FreeErase, i);
    return true;
  }
  // Replays a journal in reverse, restoring the allocator exactly.
  void undo(const AllocJournal& j) {
    for (auto it = j.rbegin(); it != j.rend(); ++it) {
      switch (it->kind) {
      case AllocPrim::SetH:
        h = it->a;
        break;
      case AllocPrim::FreeIns: {
        size_t n = free.erase(it->a);
        SPECIE_ENSURE(n == 1, "undo FreeIns: slot not in the free-set (journal corruption)");
        break;
      }
      case AllocPrim::FreeErase: {
        bool ins = free.insert(it->a).second;
        SPECIE_ENSURE(ins, "undo FreeErase: slot already free (journal corruption)");
        break;
      }
      case AllocPrim::HoleIns: {
        size_t n = holes.erase(it->a);
        SPECIE_ENSURE(n == 1, "undo HoleIns: no hole at that start (journal corruption)");
        break;
      }
      case AllocPrim::HoleErase: {
        bool ins = holes.emplace(it->a, it->b).second;
        SPECIE_ENSURE(ins, "undo HoleErase: a hole already starts there (journal corruption)");
        break;
      }
      case AllocPrim::PendIns: {
        size_t n = pending.erase(it->a);
        SPECIE_ENSURE(
            n == 1,
            "undo PendIns: slot not pending — journal corruption, OR the block was completed/committed outside this journal (so its primitives are spent)");
        break;
      }
      case AllocPrim::PendErase: {
        bool ins = pending.insert(it->a).second;
        SPECIE_ENSURE(ins, "undo PendErase: slot already pending (journal corruption)");
        break;
      }
      }
    }
  }
  bool in_hole(uint64_t i) const {
    auto it = holes.upper_bound(i);
    if (it == holes.begin())
      return false;
    --it;
    return i < it->second;
  }
  uint64_t hole_slots() const {
    uint64_t n = 0;
    for (auto& [s, e] : holes)
      n += e - s;
    return n;
  }
  // Tells whether holes are non-empty, ordered, non-adjacent, below h and disjoint from free.
  bool holes_canonical() const {
    bool first = true;
    uint64_t prev_end = 0;
    for (auto& [s, e] : holes) {
      if (e <= s)
        return false;
      if (e > h)
        return false;
      if (!first && s <= prev_end)
        return false;
      first = false;
      prev_end = e;
    }
    for (uint64_t i : free)
      if (in_hole(i))
        return false;
    return true;
  }
  // Returns the committed free-set joined with deferred frees, for cross-engine comparison.
  std::set<uint64_t> effective_free() const {
    std::set<uint64_t> f = free;
    f.insert(pending.begin(), pending.end());
    return f;
  }
};

// Event recording one create (fresh or recycled slot) or spend, used to revert.
struct LedgerJournal {
  enum Ev { Fresh, Recycled, Freed } ev;
  uint64_t index;
  W12 commitment;
};

// In-memory ledger: index-keyed tree, allocator and commitment-to-index multimap.
struct LedgerState {
  IndexedTree tree;
  LedgerAllocator alloc;
  std::map<W12, std::set<uint64_t>> map;

  explicit LedgerState(int depth = LEDGER_DEPTH) : tree(depth) {}

  W12 root() const { return tree.root(); }

  // Inserts a commitment at an allocated index; duplicate values land at fresh indices.
  LedgerReject create(const W12& c, LedgerJournal& j) {
    if (c == W12ZERO)
      return LedgerReject::CommitmentIsEmpty;
    uint64_t i;
    bool is_fresh;
    if (!alloc.allocate(i, is_fresh))
      return LedgerReject::CapacityExhausted;
    tree.insert_at(i, c);
    map[c].insert(i);
    j = {is_fresh ? LedgerJournal::Fresh : LedgerJournal::Recycled, i, c};
    return LedgerReject::Ok;
  }

  // Spends the smallest-index coin of a value and defers freeing its slot.
  LedgerReject spend(const W12& c, LedgerJournal& j) {
    auto it = map.find(c);
    if (it == map.end() || it->second.empty())
      return LedgerReject::InputNotInState;
    uint64_t i = *it->second.begin();
    it->second.erase(i);
    if (it->second.empty())
      map.erase(it);
    tree.remove_at(i);
    alloc.defer_free(i);
    j = {LedgerJournal::Freed, i, c};
    return LedgerReject::Ok;
  }

  void commit() { alloc.commit_frees(); }
};

struct LedgerBlock {
  std::vector<W12> coinbase_matured;
  struct Tx {
    std::vector<W12> inputs, outputs;
  };
  std::vector<Tx> txs;
};

static inline void map_del(std::map<W12, std::set<uint64_t>>& m, const W12& k, uint64_t idx) {
  auto it = m.find(k);
  if (it != m.end()) {
    it->second.erase(idx);
    if (it->second.empty())
      m.erase(it);
  }
}

// Undoes a partially applied block whose deferred frees were never committed.
inline void ledger_rollback_uncommitted(LedgerState& st, const std::vector<LedgerJournal>& journal) {
  for (auto it = journal.rbegin(); it != journal.rend(); ++it) {
    switch (it->ev) {
    case LedgerJournal::Fresh:
      map_del(st.map, it->commitment, it->index);
      st.tree.remove_at(it->index);
      st.alloc.h = it->index;
      break;
    case LedgerJournal::Recycled:
      map_del(st.map, it->commitment, it->index);
      st.tree.remove_at(it->index);
      st.alloc.free.insert(it->index);
      break;
    case LedgerJournal::Freed:
      st.tree.insert_at(it->index, it->commitment);
      st.map[it->commitment].insert(it->index);
      break;
    }
  }
}

// Reverts a committed block exactly, in reverse order.
inline void ledger_revert(LedgerState& st, const std::vector<LedgerJournal>& journal) {
  for (auto& e : journal)
    if (e.ev == LedgerJournal::Freed)
      st.alloc.unfree(e.index);
  for (auto it = journal.rbegin(); it != journal.rend(); ++it) {
    switch (it->ev) {
    case LedgerJournal::Fresh:
      map_del(st.map, it->commitment, it->index);
      st.tree.remove_at(it->index);
      SPECIE_ENSURE(st.alloc.h == it->index + 1, "revert Fresh: high-water != index+1 (journal corruption)");
      st.alloc.h = it->index;
      break;
    case LedgerJournal::Recycled: {
      map_del(st.map, it->commitment, it->index);
      st.tree.remove_at(it->index);
      bool inserted = st.alloc.free.insert(it->index).second;
      SPECIE_ENSURE(inserted, "revert Recycled: slot already free (double-free / journal corruption)");
      break;
    }
    case LedgerJournal::Freed:
      st.tree.insert_at(it->index, it->commitment);
      st.map[it->commitment].insert(it->index);
      break;
    }
  }
}

// Applies spends, then matured coinbase and tx outputs, then commits frees; rolls back on reject.
inline LedgerReject ledger_apply_block(LedgerState& st, const LedgerBlock& b, std::vector<LedgerJournal>& journal) {
  journal.clear();
  std::vector<uint64_t> freed;
  LedgerJournal j;
  LedgerReject r;
  for (auto& tx : b.txs)
    for (auto& in : tx.inputs) {
      auto it = st.map.find(in);
      if (it == st.map.end() || it->second.empty()) {
        ledger_rollback_uncommitted(st, journal);
        return LedgerReject::InputNotInState;
      }
      uint64_t i = *it->second.begin();
      it->second.erase(i);
      if (it->second.empty())
        st.map.erase(it);
      st.tree.remove_at(i);
      freed.push_back(i);
      journal.push_back({LedgerJournal::Freed, i, in});
    }
  for (auto& cm : b.coinbase_matured) {
    r = st.create(cm, j);
    if (r != LedgerReject::Ok) {
      ledger_rollback_uncommitted(st, journal);
      return r;
    }
    journal.push_back(j);
  }
  for (auto& tx : b.txs)
    for (auto& o : tx.outputs) {
      r = st.create(o, j);
      if (r != LedgerReject::Ok) {
        ledger_rollback_uncommitted(st, journal);
        return r;
      }
      journal.push_back(j);
    }
  for (uint64_t i : freed) {
    bool inserted = st.alloc.free.insert(i).second;
    SPECIE_ENSURE(inserted, "commit_frees: slot already free (double-free, weld 9 hard error)");
  }
  return LedgerReject::Ok;
}

// A block that records the slot of every input and output explicitly.
struct PlacedLedgerBlock {
  struct Tx {
    std::vector<std::pair<W12, uint64_t>> inputs, outputs;
  };
  std::vector<std::pair<W12, uint64_t>> coinbase_matured;
  std::vector<Tx> txs;
};
struct PlacedJournal {
  enum Ev { Created, Freed } ev;
  uint64_t index;
  W12 commitment;
};
// Reverts a placed block and rebuilds the allocator policy state from the live map.
inline void ledger_revert_placed(LedgerState& st, const std::vector<PlacedJournal>& journal) {
  for (auto it = journal.rbegin(); it != journal.rend(); ++it) {
    if (it->ev == PlacedJournal::Created) {
      map_del(st.map, it->commitment, it->index);
      st.tree.remove_at(it->index);
    } else {
      st.tree.insert_at(it->index, it->commitment);
      st.map[it->commitment].insert(it->index);
    }
  }
  st.alloc.rebuild_from(st.map);
}
namespace placed_detail {
inline LedgerReject spend_at(LedgerState& st,
                             const W12& c,
                             uint64_t i,
                             std::set<uint64_t>& consumed,
                             const std::set<uint64_t>& created,
                             std::vector<PlacedJournal>& journal) {
  if (i >= LEDGER_CAPACITY)
    return LedgerReject::IndexOutOfRange;
  if (consumed.count(i))
    return LedgerReject::InputSlotConsumed;
  if (created.count(i))
    return LedgerReject::InputSlotMismatch;
  if (c == W12ZERO || st.tree.get(i) != c)
    return LedgerReject::InputSlotMismatch;
  st.tree.remove_at(i);
  map_del(st.map, c, i);
  consumed.insert(i);
  st.alloc.defer_free(i);
  journal.push_back({PlacedJournal::Freed, i, c});
  return LedgerReject::Ok;
}
inline LedgerReject create_at(LedgerState& st,
                              const W12& c,
                              uint64_t i,
                              const std::set<uint64_t>& consumed,
                              std::set<uint64_t>& created,
                              std::vector<PlacedJournal>& journal) {
  if (c == W12ZERO)
    return LedgerReject::CommitmentIsEmpty;
  if (i >= LEDGER_CAPACITY)
    return LedgerReject::IndexOutOfRange;
  // A slot spent earlier in this block is still occupied in the parent state, so it cannot be an output.
  if (consumed.count(i))
    return LedgerReject::OutputSlotOccupied;
  if (st.tree.get(i) != W12ZERO)
    return LedgerReject::OutputSlotOccupied;
  st.tree.insert_at(i, c);
  st.map[c].insert(i);
  created.insert(i);
  st.alloc.place_at(i);
  journal.push_back({PlacedJournal::Created, i, c});
  return LedgerReject::Ok;
}
}
// Consensus applicator: validates recorded slots and applies a placed block, or rolls back.
inline LedgerReject ledger_apply_block_placed(LedgerState& st,
                                              const PlacedLedgerBlock& b,
                                              std::vector<PlacedJournal>& journal) {
  journal.clear();
  std::set<uint64_t> consumed, created;
  LedgerReject r;
  auto fail = [&](LedgerReject e) {
    ledger_revert_placed(st, journal);
    journal.clear();
    return e;
  };
  for (auto& [c, i] : b.coinbase_matured)
    if ((r = placed_detail::create_at(st, c, i, consumed, created, journal)) != LedgerReject::Ok)
      return fail(r);
  for (auto& tx : b.txs) {
    for (auto& [c, i] : tx.inputs)
      if ((r = placed_detail::spend_at(st, c, i, consumed, created, journal)) != LedgerReject::Ok)
        return fail(r);
    for (auto& [c, i] : tx.outputs)
      if ((r = placed_detail::create_at(st, c, i, consumed, created, journal)) != LedgerReject::Ok)
        return fail(r);
  }
  st.alloc.commit_frees();
  return LedgerReject::Ok;
}
// Turns the reference allocation policy into a placed block, without changing state.
inline LedgerReject ledger_assign_placement(const LedgerState& st, const LedgerBlock& b, PlacedLedgerBlock& out) {
  out = PlacedLedgerBlock{};
  auto map = st.map;
  LedgerAllocator alloc = st.alloc;
  auto resolve = [&](const W12& c, uint64_t& i) {
    auto it = map.find(c);
    if (it == map.end() || it->second.empty())
      return LedgerReject::InputNotInState;
    i = *it->second.begin();
    it->second.erase(i);
    if (it->second.empty())
      map.erase(it);
    return LedgerReject::Ok;
  };
  auto place = [&](const W12& c, uint64_t& i) {
    if (c == W12ZERO)
      return LedgerReject::CommitmentIsEmpty;
    bool fresh;
    if (!alloc.allocate(i, fresh))
      return LedgerReject::CapacityExhausted;
    return LedgerReject::Ok;
  };
  out.txs.resize(b.txs.size());
  LedgerReject r;
  uint64_t i;
  for (size_t k = 0; k < b.txs.size(); k++)
    for (auto& c : b.txs[k].inputs) {
      if ((r = resolve(c, i)) != LedgerReject::Ok)
        return r;
      out.txs[k].inputs.push_back({c, i});
    }
  for (auto& c : b.coinbase_matured) {
    if ((r = place(c, i)) != LedgerReject::Ok)
      return r;
    out.coinbase_matured.push_back({c, i});
  }
  for (size_t k = 0; k < b.txs.size(); k++)
    for (auto& c : b.txs[k].outputs) {
      if ((r = place(c, i)) != LedgerReject::Ok)
        return r;
      out.txs[k].outputs.push_back({c, i});
    }
  return LedgerReject::Ok;
}

}
