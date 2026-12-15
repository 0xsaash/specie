// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Incremental persistent engine for the index-keyed ledger tree (leveldb backend).
// Unlike the whole-blob reference engine, it persists auxiliary state as keyed entries in the same
// atomic write batch as the tree nodes: the commitment-to-index multimap under 'K' keys, the
// free-set under 'F' keys, the sparse-placement hole ranges under 'O' keys, and the high-water mark
// under 'H'. Commit cost is proportional to the block delta, and reopen loads only the root, the
// high-water mark, the free-set and the holes. The map is read from disk on demand.
// It also applies explicitly placed blocks, rolls them back from journals, and provides the
// cheap and deep consistency checks used to detect a torn or corrupted store.
#pragma once

#include "indexed_engine.hpp"
#include "indexed_ledger.hpp"
#include "state_engine.hpp"

#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace specie_core {

// Durable index-keyed ledger state with incremental, keyed auxiliary storage.
struct IncIndexedState {
  PersistTree<LdbBackend> tree;
  LedgerAllocator alloc;

  // Creates an engine of the given tree depth (at most 31).
  explicit IncIndexedState(int depth = LEDGER_DEPTH) : tree(depth) {
    // Depth above 31 would alias index i and i+2^31 onto one leaf, because idx_w8 fills only limb 0.
    SPECIE_ENSURE(depth <= 31, "IncIndexedState: depth > 31 — idx_w8 only keys 31 index bits (aliasing)");
  }
  // Opens the backing store; a failed open poisons the engine until a later open succeeds.
  void open(const std::string& dir, leveldb::Env* env = nullptr) { tree.store.backend.open(dir, env); }
  W12 root() const { return tree.root(); }

  // Builds the 49-byte store key holding the index list for a commitment value.
  static std::string mapkey(const W12& c) {
    std::string k = "K";
    for (size_t j = 0; j < W12_LIMBS; j++)
      for (int b = 0; b < 4; b++)
        k.push_back((char)((c[j] >> (8 * b)) & 0xff));
    return k;
  }
  // Builds the store key marking slot i as free; byte order matches numeric order.
  static std::string freekey(uint64_t i) {
    std::string k = "F";
    for (int b = 7; b >= 0; b--)
      k.push_back((char)((i >> (8 * b)) & 0xff));
    return k;
  }
  // Builds the store key for a hole range starting at s; the value is the range end.
  static std::string holekey(uint64_t s) {
    std::string k = "O";
    for (int b = 7; b >= 0; b--)
      k.push_back((char)((s >> (8 * b)) & 0xff));
    return k;
  }
  static std::string u64le(uint64_t x) {
    std::string s;
    for (int b = 0; b < 8; b++)
      s.push_back((char)((x >> (8 * b)) & 0xff));
    return s;
  }
  static uint64_t rd_u64le(const std::string& s) {
    uint64_t x = 0;
    for (int b = 0; b < 8; b++)
      x |= (uint64_t)(uint8_t)s[b] << (8 * b);
    return x;
  }

  // Loads the ascending live indices holding a commitment value; corrupt blobs halt.
  std::vector<uint64_t> set_load(const W12& c) const {
    std::vector<uint64_t> v;
    auto blob = tree.store.backend.kv_get(mapkey(c));
    if (blob) {
      if (blob->size() % 8 != 0)
        tree.store.backend.corrupt("set_load: corrupt index blob (length not a multiple of 8)");
      for (size_t p = 0; p + 8 <= blob->size(); p += 8) {
        uint64_t x = 0;
        for (int b = 0; b < 8; b++)
          x |= (uint64_t)(uint8_t)(*blob)[p + b] << (8 * b);
        v.push_back(x);
      }
    }
    return v;
  }
  // Writes the index list for a commitment value, deleting the key when empty.
  void set_store(const W12& c, const std::vector<uint64_t>& v) {
    if (v.empty()) {
      tree.store.backend.kv_del(mapkey(c));
      return;
    }
    std::string s;
    for (uint64_t x : v)
      s += u64le(x);
    tree.store.backend.kv_put(mapkey(c), s);
  }

  // Stages the durable effect of each allocator primitive in the pending write batch.
  void stage_alloc(const AllocJournal& j) {
    for (const AllocPrim& p : j)
      switch (p.kind) {
      case AllocPrim::FreeIns:
        tree.store.backend.kv_put(freekey(p.a), "1");
        break;
      case AllocPrim::FreeErase:
        tree.store.backend.kv_del(freekey(p.a));
        break;
      case AllocPrim::HoleIns:
        tree.store.backend.kv_put(holekey(p.a), u64le(p.b));
        break;
      case AllocPrim::HoleErase:
        tree.store.backend.kv_del(holekey(p.a));
        break;
      case AllocPrim::SetH:
        break;
      case AllocPrim::PendIns:
      case AllocPrim::PendErase:
        break;
      }
  }
  // Stages the inverse durable effect of an allocator journal, in reverse order.
  void stage_alloc_inverse(const AllocJournal& j) {
    for (auto it = j.rbegin(); it != j.rend(); ++it)
      switch (it->kind) {
      case AllocPrim::FreeIns:
        tree.store.backend.kv_del(freekey(it->a));
        break;
      case AllocPrim::FreeErase:
        tree.store.backend.kv_put(freekey(it->a), "1");
        break;
      case AllocPrim::HoleIns:
        tree.store.backend.kv_del(holekey(it->a));
        break;
      case AllocPrim::HoleErase:
        tree.store.backend.kv_put(holekey(it->a), u64le(it->b));
        break;
      case AllocPrim::SetH:
        break;
      case AllocPrim::PendIns:
      case AllocPrim::PendErase:
        break;
      }
  }

  // Runs one allocator mutation, staging its disk mirror and recording it in the journal.
  template <class Fn> void alloc_apply(AllocJournal& aj, Fn&& mutate) {
    AllocJournal mine;
    mutate(mine);
    stage_alloc(mine);
    aj.insert(aj.end(), mine.begin(), mine.end());
  }

  // Inserts a commitment at an allocated slot; reports the event and optional allocator journal.
  LedgerReject create(const W12& c, LedgerJournal& out, AllocJournal* aj_out = nullptr) {
    tree.store.guard();
    if (c == W12ZERO)
      return LedgerReject::CommitmentIsEmpty;
    SPECIE_ENSURE(is_canonical(c), "create: non-canonical commitment limb (>= p) -- consensus input violation");
    uint64_t i;
    bool fresh;
    AllocJournal aj;
    bool got = false;
    alloc_apply(aj, [&](AllocJournal& j) { got = alloc.allocate(i, fresh, &j); });
    if (!got)
      return LedgerReject::CapacityExhausted;
    OpDelta d;
    tree.tree_insert(idx_w8(i), c, d);
    auto v = set_load(c);
    v.insert(std::lower_bound(v.begin(), v.end(), i), i);
    set_store(c, v);
    if (aj_out)
      aj_out->insert(aj_out->end(), aj.begin(), aj.end());
    out = LedgerJournal{fresh ? LedgerJournal::Fresh : LedgerJournal::Recycled, i, c};
    return LedgerReject::Ok;
  }
  // Removes the smallest-index coin of a value and defers freeing its slot.
  LedgerReject spend(const W12& c, LedgerJournal& out, AllocJournal* aj_out = nullptr) {
    tree.store.guard();
    auto v = set_load(c);
    if (v.empty())
      return LedgerReject::InputNotInState;
    uint64_t i = v.front();
    OpDelta d;
    tree.tree_remove(idx_w8(i), d);
    v.erase(v.begin());
    set_store(c, v);
    {
      AllocJournal aj;
      alloc_apply(aj, [&](AllocJournal& j) { alloc.defer_free(i, &j); });
      if (aj_out)
        aj_out->insert(aj_out->end(), aj.begin(), aj.end());
    }
    out = LedgerJournal{LedgerJournal::Freed, i, c};
    return LedgerReject::Ok;
  }
  LedgerReject create(const W12& c) {
    LedgerJournal j;
    return create(c, j);
  }
  LedgerReject spend(const W12& c) {
    LedgerJournal j;
    return spend(c, j);
  }

  void set_at(uint64_t i, const W12& c) {
    OpDelta d;
    tree.tree_insert(idx_w8(i), c, d);
    auto v = set_load(c);
    v.insert(std::lower_bound(v.begin(), v.end(), i), i);
    set_store(c, v);
  }
  void clear_at(uint64_t i, const W12& c) {
    OpDelta d;
    tree.tree_remove(idx_w8(i), d);
    auto v = set_load(c);
    auto it = std::lower_bound(v.begin(), v.end(), i);
    if (it != v.end() && *it == i)
      v.erase(it);
    set_store(c, v);
  }

  // Undoes a block's creates and spends in reverse; exact allocator undo needs the journal.
  void revert(const std::vector<LedgerJournal>& journal, const AllocJournal* aj = nullptr) {
    tree.store.guard();
    const bool exact = (aj != nullptr);
    for (auto it = journal.rbegin(); it != journal.rend(); ++it) {
      switch (it->ev) {
      case LedgerJournal::Fresh:
        clear_at(it->index, it->commitment);
        if (!exact) {
          SPECIE_ENSURE(alloc.h == it->index + 1, "revert Fresh: high-water != index+1 (journal corruption)");
          alloc.h = it->index;
        }
        break;
      case LedgerJournal::Recycled: {
        clear_at(it->index, it->commitment);
        if (!exact) {
          bool inserted = alloc.free.insert(it->index).second;
          SPECIE_ENSURE(inserted, "revert Recycled: slot already in free-set (double-free / journal corruption)");
          tree.store.backend.kv_put(freekey(it->index), "1");
        }
        break;
      }
      case LedgerJournal::Freed:
        set_at(it->index, it->commitment);
        if (!exact) {
          if (alloc.unfree(it->index))
            tree.store.backend.kv_del(freekey(it->index));
        }
        break;
      }
    }
    if (exact) {
      stage_alloc_inverse(*aj);
      alloc.undo(*aj);
    }
  }

  LedgerReject spend_at_placed(const W12& c,
                               uint64_t i,
                               std::set<uint64_t>& consumed,
                               const std::set<uint64_t>& created,
                               std::vector<PlacedJournal>& journal,
                               AllocJournal& aj) {
    tree.store.guard();
    if (i >= LEDGER_CAPACITY)
      return LedgerReject::IndexOutOfRange;
    if (consumed.count(i))
      return LedgerReject::InputSlotConsumed;
    if (created.count(i))
      return LedgerReject::InputSlotMismatch;
    auto v = set_load(c);
    if (std::find(v.begin(), v.end(), i) == v.end())
      return LedgerReject::InputSlotMismatch;
    clear_at(i, c);
    consumed.insert(i);
    alloc_apply(aj, [&](AllocJournal& j) { alloc.defer_free(i, &j); });
    journal.push_back({PlacedJournal::Freed, i, c});
    return LedgerReject::Ok;
  }

  LedgerReject create_at_placed(const W12& c,
                                uint64_t i,
                                const std::set<uint64_t>& consumed,
                                std::set<uint64_t>& created,
                                std::vector<PlacedJournal>& journal,
                                AllocJournal& aj) {
    tree.store.guard();
    if (c == W12ZERO)
      return LedgerReject::CommitmentIsEmpty;
    SPECIE_ENSURE(is_canonical(c),
                  "create_at_placed: non-canonical commitment limb (>= p) — consensus input violation");
    if (i >= LEDGER_CAPACITY)
      return LedgerReject::IndexOutOfRange;
    if (consumed.count(i))
      return LedgerReject::OutputSlotOccupied;
    if (tree.key_present(idx_w8(i)))
      return LedgerReject::OutputSlotOccupied;
    set_at(i, c);
    created.insert(i);
    alloc_apply(aj, [&](AllocJournal& j) { alloc.place_at(i, &j); });
    journal.push_back({PlacedJournal::Created, i, c});
    return LedgerReject::Ok;
  }

  // Validates and applies a block with recorded slots, rolling back fully on any reject.
  LedgerReject apply_block_placed(const PlacedLedgerBlock& b, std::vector<PlacedJournal>& journal, AllocJournal& aj) {
    tree.store.guard();
    SPECIE_ENSURE(alloc.pending.empty(), "apply_block_placed: previous block has unfinished pending frees");
    journal.clear();
    aj.clear();
    std::set<uint64_t> consumed, created;
    LedgerReject r;
    auto fail = [&](LedgerReject e) {
      revert_placed_unchecked(journal, aj);
      journal.clear();
      aj.clear();
      return e;
    };
    for (auto& [c, i] : b.coinbase_matured)
      if ((r = create_at_placed(c, i, consumed, created, journal, aj)) != LedgerReject::Ok)
        return fail(r);
    for (auto& tx : b.txs) {
      for (auto& [c, i] : tx.inputs)
        if ((r = spend_at_placed(c, i, consumed, created, journal, aj)) != LedgerReject::Ok)
          return fail(r);
      for (auto& [c, i] : tx.outputs)
        if ((r = create_at_placed(c, i, consumed, created, journal, aj)) != LedgerReject::Ok)
          return fail(r);
    }
    finish_block(aj);
    return LedgerReject::Ok;
  }

  // Checks that a placed-block undo is applicable to current state without changing it.
  bool validate_placed_undo(const std::vector<PlacedJournal>& journal, const AllocJournal& aj) const {
    tree.store.guard();
    if (journal.empty() && aj.empty())
      return true;
    for (const AllocPrim& p : aj)
      if (!alloc_prim_valid(p))
        return false;
    auto well_formed = [](const LedgerAllocator& a) {
      if (a.h > LEDGER_CAPACITY || !a.holes_canonical())
        return false;
      for (uint64_t i : a.free)
        if (i >= a.h)
          return false;
      for (uint64_t i : a.pending)
        if (i >= a.h || a.free.count(i) || a.in_hole(i))
          return false;
      return true;
    };
    if (!well_formed(alloc))
      return false;
    LedgerAllocator scratch = alloc;
    scratch.undo(aj);
    if (!well_formed(scratch) || !scratch.pending.empty())
      return false;

    AllocJournal regenerated;
    std::set<uint64_t> touched;
    for (const PlacedJournal& ev : journal) {
      if (ev.ev != PlacedJournal::Created && ev.ev != PlacedJournal::Freed)
        return false;
      if (ev.index >= LEDGER_CAPACITY || ev.commitment == W12ZERO || !is_canonical(ev.commitment) ||
          !touched.insert(ev.index).second)
        return false;
      const bool available = ev.index >= scratch.h || scratch.free.count(ev.index) || scratch.in_hole(ev.index);
      if (ev.ev == PlacedJournal::Created) {
        if (!available || scratch.pending.count(ev.index) || !tree.key_present(idx_w8(ev.index)))
          return false;
        auto indices = set_load(ev.commitment);
        if (std::find(indices.begin(), indices.end(), ev.index) == indices.end())
          return false;
        scratch.place_at(ev.index, &regenerated);
      } else {
        if (available || scratch.pending.count(ev.index) || tree.key_present(idx_w8(ev.index)))
          return false;
        auto indices = set_load(ev.commitment);
        if (std::find(indices.begin(), indices.end(), ev.index) != indices.end())
          return false;
        scratch.defer_free(ev.index, &regenerated);
      }
    }
    if (alloc.pending.empty())
      scratch.commit_frees(&regenerated);
    if (scratch.h != alloc.h || scratch.free != alloc.free || scratch.holes != alloc.holes ||
        scratch.pending != alloc.pending || regenerated.size() != aj.size())
      return false;
    for (size_t i = 0; i < aj.size(); ++i)
      if (regenerated[i].kind != aj[i].kind || regenerated[i].a != aj[i].a || regenerated[i].b != aj[i].b)
        return false;
    return true;
  }

private:
  void revert_placed_unchecked(const std::vector<PlacedJournal>& journal, const AllocJournal& aj) {
    for (auto it = journal.rbegin(); it != journal.rend(); ++it) {
      if (it->ev == PlacedJournal::Created)
        clear_at(it->index, it->commitment);
      else
        set_at(it->index, it->commitment);
    }
    stage_alloc_inverse(aj);
    alloc.undo(aj);
  }

public:
  // Undoes a stored placed block after a preflight; failure is fail-stop.
  void revert_placed(const std::vector<PlacedJournal>& journal, const AllocJournal& aj) {
    tree.store.guard();
    SPECIE_ENSURE(validate_placed_undo(journal, aj),
                  "revert_placed: malformed or inapplicable placed undo (preflight failed)");
    revert_placed_unchecked(journal, aj);
  }

  // Ends a block by moving deferred frees into the durable free-set and journaling them.
  void finish_block(AllocJournal& aj_out) {
    tree.store.guard();
    if (alloc.pending.empty())
      return;
    alloc_apply(aj_out, [&](AllocJournal& j) { alloc.commit_frees(&j); });
  }

  // Writes tree nodes, metadata and all staged auxiliary changes in one atomic batch.
  void commit() {
    tree.store.guard();
    AllocJournal spent;
    finish_block(spent);
    tree.store.backend.kv_put("H", u64le(alloc.h));
    tree.commit();
  }
  // Reloads root, high-water mark, free-set and holes; false means reindex, throws on I/O fault.
  bool reopen() {
    if (!tree.reopen())
      return false;
    alloc.free.clear();
    alloc.pending.clear();
    alloc.holes.clear();
    alloc.h = 0;
    if (auto hv = tree.store.backend.kv_get("H")) {
      if (hv->size() != 8)
        tree.store.backend.corrupt("reopen: malformed 'H' value (corrupt store)");
      alloc.h = rd_u64le(*hv);
    }
    tree.store.backend.kv_each_free([&](uint64_t i) { alloc.free.insert(i); });
    tree.store.backend.kv_each_hole([&](uint64_t s, uint64_t e) { alloc.holes[s] = e; });
    return check_consistency() == Consistency::Ok;
  }

  // Result codes of the consistency checks.
  enum class Consistency {
    Ok,
    MissingHighWater,
    FreeIndexOutOfRange,
    MapCountMismatch,
    TreeLeafMismatch,
    BadNodeHash,
    MapTreeMismatch,
    HoleSetNotCanonical,
    LiveSlotMarkedEmpty
  };

  // Cheap check of the high-water key, free-set range and hole-set canonical form.
  Consistency check_consistency() const {
    tree.store.guard();
    if (!tree.store.backend.kv_get("H"))
      return Consistency::MissingHighWater;
    for (uint64_t i : alloc.free)
      if (i >= alloc.h)
        return Consistency::FreeIndexOutOfRange;
    if (!alloc.holes_canonical())
      return Consistency::HoleSetNotCanonical;
    return Consistency::Ok;
  }

  // Deep audit of counts, slot occupancy, map-to-leaf correspondence and node hashes.
  Consistency check_consistency_full() {
    Consistency c = check_consistency();
    if (c != Consistency::Ok)
      return c;
    uint64_t live = alloc.h - alloc.free.size() - alloc.hole_slots() - alloc.pending.size();
    size_t kbytes = tree.store.backend.kv_value_bytes('K');
    if (kbytes % 8 != 0)
      return Consistency::MapCountMismatch;
    if (kbytes / 8 != live)
      return Consistency::MapCountMismatch;
    size_t leaves = 0;
    for (const NodeId& id : tree.reachable()) {
      NodeRec n = tree.g(id);
      if (!n.leaf)
        continue;
      leaves++;
      uint64_t i = (uint64_t)n.key[0];
      if (i >= alloc.h || alloc.free.count(i) || alloc.in_hole(i) || alloc.pending.count(i))
        return Consistency::LiveSlotMarkedEmpty;
      auto v = set_load(n.hash);
      if (std::find(v.begin(), v.end(), i) == v.end())
        return Consistency::MapTreeMismatch;
    }
    if ((uint64_t)leaves != live)
      return Consistency::TreeLeafMismatch;
    if (!tree.deep_audit())
      return Consistency::BadNodeHash;
    return Consistency::Ok;
  }

  // Returns the smallest live index of a commitment value, if any.
  std::optional<uint64_t> lookup(const W12& c) const {
    tree.store.guard();
    auto v = set_load(c);
    return v.empty() ? std::nullopt : std::optional<uint64_t>(v.front());
  }
};

}
