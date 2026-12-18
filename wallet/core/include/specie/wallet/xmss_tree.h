// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// xmss_tree.h: one address is one XMSS tree, with a leaf discipline that makes key reuse
// unrepresentable.
// A tree is derived per (account, branch, address index); path = (change, index, leaf) where
// (change, index) selects the tree and leaf is the one-time key within it (spec wr:onetime).
// Signing two messages under one leaf discloses its key, so XmssTree moves its cursor forward only,
// persists the post-sign state before releasing a signature (wr:cursor), and resumes a reloaded tree
// at its stored cursor. Building a tree is expensive (~5 s), so callers persist and reload it.

#ifndef SPECIE_WALLET_XMSS_TREE_H
#define SPECIE_WALLET_XMSS_TREE_H

#include <cstdint>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <stdexcept>
#include <vector>

#include "specie/wallet/owner.h"
#include "specie/wallet/signer.h"

namespace specie::wallet {

// Thrown when the requested leaf is at or behind the cursor; there is no override.
struct LeafBehindCursor : std::runtime_error {
  LeafBehindCursor(uint64_t want, uint64_t cursor);
  uint64_t requested, cursor;
};

// Thrown when the tree is spent (cursor at 2^H) or the leaf is out of range.
struct TreeExhausted : std::runtime_error {
  TreeExhausted() : std::runtime_error("XMSS tree exhausted — obtain a fresh tree (never wrap the cursor)") {}
};

class XmssTree {
public:
  // Builds the tree for tree_seed at leaf 0; expensive, so once per branch, not per signature.
  explicit XmssTree(const Seed& tree_seed);
  // Returns the owner root for tree_seed, from the test-tier cache if present, else a full keygen.
  static OwnerRoot owner_root_for_seed(const Seed& tree_seed);

  // Reloads a saved tree at its stored cursor; nullopt on corrupt state or non-consensus height.
  static std::optional<XmssTree> from_state(const std::vector<uint8_t>& state);

  XmssTree(XmssTree&&) noexcept;
  XmssTree& operator=(XmssTree&&) noexcept;
  XmssTree(const XmssTree&) = delete;
  XmssTree& operator=(const XmssTree&) = delete;
  ~XmssTree();

  // Returns the address: this tree's XMSS root.
  OwnerRoot root() const;
  // Returns the next unconsumed leaf index.
  uint64_t cursor() const;
  // Serializes the tree state for persistence.
  std::vector<uint8_t> save() const;

  // Burns leaves up to the target unsigned; throws on a backward target or beyond capacity.
  void skip_to(uint64_t leaf);

  // Advances directly to the terminal cursor without producing a signature.
  void exhaust();

  // Signs msg at leaf, persisting the post-sign state first; throws if the leaf is consumed.
  std::vector<uint8_t> sign_at(uint64_t leaf,
                               const Msg& msg,
                               const std::function<void(const std::vector<uint8_t>&)>& persist,
                               std::optional<OwnerRoot> expected_owner = std::nullopt);

private:
  XmssTree() = default;
  void require_live() const;
  struct Handle;
  std::unique_ptr<Handle> h_;
  // Serializes the cursor: a lost advance under concurrent signing is leaf reuse. Recursive because
  // sign_at and skip_to call cursor() while holding it.
  mutable std::recursive_mutex mu_;
};

}

#endif
