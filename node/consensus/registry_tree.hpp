// Bridge registry (spec def:registry): per-chain bridge state in one depth-30 sorted indexed
// Merkle tree. Leaves are keyed by chain_id; each binds an opaque anchor_state, a strictly
// increasing mono counter and a balance. Register splices in a new leaf; credit, debit and
// advance rewrite a leaf's payload. Mutations are journalled for reorg undo (rule:reorg).
// Mirrors prover/validity/src/registry_w24.rs and is pinned by conformance/registry_kats.json.
// Also defines the bridge header root commitment.
#pragma once
#include <array>
#include <cstdint>
#include <map>
#include <utility>
#include <vector>
#include "state_tree.hpp"
#include "indexed_merkle.hpp"

namespace specie_core {

// Sorted indexed Merkle tree of bridge chains with a LIFO undo journal.
struct RegistryTree {
  using W = W12;
  static constexpr int DEPTH = 30;
  static constexpr uint32_t DOM_REGISTRY = 0x52454749u;
  static constexpr uint32_t DOM_CHAIN_ID = 0x43484944u;

  struct Entry {
    W chain_id{};
    W anchor_state{};
    uint32_t mono = 0;
    uint64_t balance = 0;
    uint64_t next_index = 0;
    W next_value{};
  };
  enum class UKind { Register, Update };
  struct Undo {
    UKind kind;
    uint64_t new_index = 0, low_index = 0, low_prev_next_index = 0;
    W low_prev_next_value{};
    uint64_t upd_index = 0, prev_balance = 0;
    W prev_anchor_state{};
    uint32_t prev_mono = 0;
  };

  std::map<uint64_t, Entry> leaves;
  uint64_t H = 1;
  std::vector<Undo> journal;

  RegistryTree() { leaves[0] = Entry{}; }

  static W limb0(uint32_t x) {
    W w = W12ZERO;
    w[0] = x;
    return w;
  }

  // Packs mono and balance into 16-bit limbs behind the registry domain tag.
  static W aux_word(uint32_t mono, uint64_t balance) {
    W w = W12ZERO;
    w[0] = DOM_REGISTRY;
    w[1] = mono & 0xFFFF;
    w[2] = (mono >> 16) & 0xFFFF;
    for (int i = 0; i < 4; i++)
      w[3 + i] = (uint32_t)((balance >> (16 * i)) & 0xFFFF);
    return w;
  }
  static W mutable_word(const W& anchor_state, uint32_t mono, uint64_t balance) {
    return h2(anchor_state, aux_word(mono, balance));
  }
  // Hash of a leaf: its key and mutable payload combined with its next-pointer.
  static W leaf_hash(const Entry& e) {
    W vslot = h2(e.chain_id, mutable_word(e.anchor_state, e.mono, e.balance));
    W ptr = h2(e.next_value, limb0((uint32_t)e.next_index));
    return h2(vslot, ptr);
  }
  // Derives a chain_id by hash-folding the chain's parameter words under a domain tag.
  static W chain_id_fold(const std::vector<W>& param_words) {
    W acc = limb0(DOM_CHAIN_ID);
    for (auto& w : param_words)
      acc = h2(acc, w);
    return acc;
  }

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

  uint64_t low_leaf(const W& chain_id) const {
    for (auto& kv : leaves) {
      bool below = imt::word_lt(kv.second.chain_id, chain_id);
      bool above = imt::is_inf(kv.second.next_value) || imt::word_lt(chain_id, kv.second.next_value);
      if (below && above)
        return kv.first;
    }
    return UINT64_MAX;
  }
  uint64_t index_of(const W& chain_id) const {
    for (auto& kv : leaves)
      if (kv.first != 0 && kv.second.chain_id == chain_id)
        return kv.first;
    return UINT64_MAX;
  }
  bool contains(const W& chain_id) const { return index_of(chain_id) != UINT64_MAX; }
  uint64_t balance(const W& chain_id) const {
    uint64_t i = index_of(chain_id);
    return i == UINT64_MAX ? 0 : leaves.at(i).balance;
  }

  enum class Err { Ok, Duplicate, NotRegistered, Underflow, NonMonotone };

  // Splices in a new chain leaf; returns its index, or UINT64_MAX on duplicate or full tree.
  uint64_t register_chain(const W& chain_id, const W& anchor_genesis) {
    SPECIE_ENSURE(is_canonical(chain_id),
                  "register_chain: non-canonical chain_id limb (>= p) -- consensus input violation");
    SPECIE_ENSURE(is_canonical(anchor_genesis),
                  "register_chain: non-canonical anchor_genesis limb (>= p) -- consensus input violation");
    if (chain_id == W{} || contains(chain_id))
      return UINT64_MAX;
    uint64_t low = low_leaf(chain_id);
    SPECIE_ENSURE(low != UINT64_MAX, "register_chain: no low leaf (sentinel missing / unclosed list)");
    // low is checked above: operator[] on an absent key would silently default-insert a garbage leaf.
    Entry ll = leaves[low];
    if (H >= (1ull << DEPTH))
      return UINT64_MAX;
    uint64_t j = H++;
    Entry e;
    e.chain_id = chain_id;
    e.anchor_state = anchor_genesis;
    e.mono = 0;
    e.balance = 0;
    e.next_index = ll.next_index;
    e.next_value = ll.next_value;
    leaves[j] = e;
    leaves[low].next_index = j;
    leaves[low].next_value = chain_id;
    Undo u;
    u.kind = UKind::Register;
    u.new_index = j;
    u.low_index = low;
    u.low_prev_next_index = ll.next_index;
    u.low_prev_next_value = ll.next_value;
    journal.push_back(u);
    return j;
  }

  // Journals the pre-image of the leaf at index i; the leaf must exist.
  void push_update(uint64_t i) {
    auto it = leaves.find(i);
    SPECIE_ENSURE(it != leaves.end(), "registry push_update: no leaf at the index being journalled");
    Undo u;
    u.kind = UKind::Update;
    u.upd_index = i;
    u.prev_anchor_state = it->second.anchor_state;
    u.prev_mono = it->second.mono;
    u.prev_balance = it->second.balance;
    journal.push_back(u);
  }
  // Primitive, not the consensus entry point: block-level release must go through apply_releases,
  // which enforces aggregate balance, reserve cover and atomicity that this call cannot see.
  // Adds amount to a chain's balance (bridge-out lock); a single-step primitive.
  Err credit(const W& chain_id, uint64_t amount) {
    SPECIE_ENSURE(is_canonical(chain_id), "credit: non-canonical chain_id limb (>= p) -- consensus input violation");
    uint64_t i = index_of(chain_id);
    if (i == UINT64_MAX)
      return Err::NotRegistered;
    push_update(i);
    SPECIE_ENSURE(leaves[i].balance <= UINT64_MAX - amount, "credit: registry balance overflows u64");
    leaves[i].balance += amount;
    return Err::Ok;
  }
  // Subtracts amount from a chain's balance (bridge-in release), rejecting underflow.
  Err debit(const W& chain_id, uint64_t amount) {
    SPECIE_ENSURE(is_canonical(chain_id), "debit: non-canonical chain_id limb (>= p) -- consensus input violation");
    uint64_t i = index_of(chain_id);
    if (i == UINT64_MAX)
      return Err::NotRegistered;
    if (amount > leaves[i].balance)
      return Err::Underflow;
    push_update(i);
    leaves[i].balance -= amount;
    return Err::Ok;
  }
#ifdef SPECIE_TEST_SEAMS
  // Test-only primitive kept for conformance KATs; consensus uses a static anchor and never advances it.
  Err advance(const W& chain_id, const W& new_anchor_state, uint32_t new_mono) {
    SPECIE_ENSURE(is_canonical(chain_id), "advance: non-canonical chain_id limb (>= p) -- consensus input violation");
    SPECIE_ENSURE(is_canonical(new_anchor_state),
                  "advance: non-canonical new_anchor_state limb (>= p) -- consensus input violation");
    uint64_t i = index_of(chain_id);
    if (i == UINT64_MAX)
      return Err::NotRegistered;
    if (new_mono <= leaves[i].mono)
      return Err::NonMonotone;
    push_update(i);
    leaves[i].anchor_state = new_anchor_state;
    leaves[i].mono = new_mono;
    return Err::Ok;
  }
#endif

  size_t checkpoint() const { return journal.size(); }
  // Undoes the most recent journalled mutation; false if the journal is empty.
  bool revert_last() {
    if (journal.empty())
      return false;
    Undo u = journal.back();
    journal.pop_back();
    if (u.kind == UKind::Register) {
      leaves.erase(u.new_index);
      auto it = leaves.find(u.low_index);
      SPECIE_ENSURE(it != leaves.end(), "registry revert_last: journalled low leaf absent");
      it->second.next_index = u.low_prev_next_index;
      it->second.next_value = u.low_prev_next_value;
      H = u.new_index;
    } else {
      auto it = leaves.find(u.upd_index);
      SPECIE_ENSURE(it != leaves.end(), "registry revert_last: journalled updated leaf absent");
      it->second.anchor_state = u.prev_anchor_state;
      it->second.mono = u.prev_mono;
      it->second.balance = u.prev_balance;
    }
    return true;
  }
  void revert_to(size_t cp) {
    while (journal.size() > cp)
      revert_last();
  }
};

// spec: def:bridgeroot
static const uint32_t DOM_BRIDGE_ROOT = 0x42524F54u;

// Header bridge commitment binding registry root, nullifier root and the block's bridge-op digest.
static inline W12 bridge_root(const W12& registry_root, const W12& nullifier_root, const W12& bridge_op_digest) {
  W12 dom = W12ZERO;
  dom[0] = DOM_BRIDGE_ROOT;
  W12 state = h2(h2(registry_root, nullifier_root), dom);
  return h2(state, bridge_op_digest);
}

}
