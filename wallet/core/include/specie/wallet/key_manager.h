// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// key_manager.h: key generation orchestration and root rotation for one account.
// Everything is deterministic from a BIP39 master seed: per-address seeds come from the reference
// KDF, and each owner root is the XMSS root over 2^16 one-time WOTS+ leaves.
// An address is reusable for up to 65,536 spends; each spend signs a fresh leaf under a durable
// per-address cursor, since signing one leaf with two different digests discloses its key.
// So the wallet keeps a stable address and retires it near exhaustion instead of rotating per
// receive. Keygen folds the tree (about 5 s). Receive (change 0) and change (change 1) branches
// each hold one tree per address index.

#ifndef SPECIE_WALLET_KEY_MANAGER_H
#define SPECIE_WALLET_KEY_MANAGER_H

#include <array>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "specie/wallet/keychain_manifest.h"
#include "specie/wallet/owner.h"
#include "specie/wallet/recovery.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/signer.h"
#include "specie/wallet/xmss_tree.h"

namespace specie::wallet {

// Self-wiping address seed, so no derivation leaves a raw seed on the stack.
using SecretSeed = Zeroizing<Seed>;

using Bip39Seed = std::array<uint8_t, 64>;

class KeyManager {
public:
  // Opens or creates the keychain under dir for an account, derived from the BIP39 seed.
  static KeyManager open(const std::string& dir, const Bip39Seed& seed, uint32_t account);

  // Zeroizes the in-memory seed so it does not linger after lock or restart.
  ~KeyManager();
  // Move-constructs and re-pins the seed in RAM if the source was pinned.
  KeyManager(KeyManager&&) noexcept;
  KeyManager& operator=(KeyManager&&) = delete;
  KeyManager(const KeyManager&) = delete;
  KeyManager& operator=(const KeyManager&) = delete;

  // Pins the seed in RAM so it cannot be swapped to disk; call once on the long-lived instance.
  void mlock_seed();

  // Generates, records and persists the owner root for an address index.
  OwnerRoot generate(uint32_t address_index);

  bool has_root(uint32_t address_index) const;
  OwnerRoot root(uint32_t address_index) const;
  std::optional<uint32_t> index_of(const OwnerRoot& owner) const;

  // Derives a path's address seed so a signer works over paths without seeing the master seed.
  SecretSeed derive_path_seed(uint32_t change, uint32_t index) const { return seed_for(change, index); }
  // Maps an owner to its (change, index), if known.
  std::optional<std::pair<uint32_t, uint32_t>> locate_owner(const OwnerRoot& owner) const { return locate(owner); }

  uint32_t active_index() const { return active_; }
  OwnerRoot active_root() const;
  // Generates the root for the next index ahead of need.
  OwnerRoot pregenerate_next();
  bool next_ready() const { return has_root(active_ + 1); }

  // Previews the active change address without persisting it.
  OwnerRoot peek_change_address();
  // A previewed change owner with the coordinates it was derived from.
  struct ChangePeek {
    OwnerRoot owner;
    uint32_t change;
    uint32_t index;
  };
  // A peeked change owner is not recorded, so locate_owner cannot find it; take the coordinates
  // from here, or a random salt replaces the deterministic one and breaks recovery.
  // Previews the active change address and returns its coordinates.
  ChangePeek peek_change();
  // Records and persists the active change address; retires it at the reserve.
  OwnerRoot commit_change_address();
  uint32_t change_active_index() const { return change_active_; }
  // Number of full root folds this manager has run.
  size_t fold_count() const { return folds_; }
  // Generates the change-branch root at an explicit index.
  OwnerRoot generate_change(uint32_t change_index);

  // Returns the live tree for an address, reloading persisted state or building it once.
  XmssTree& tree_for(uint32_t change, uint32_t index);

  // Checks the active indices and allocated roots against the existing authenticated keychain.
  void verify_durable_keychain() const;

  // Reads and authenticates the saved cursor for a move without allocating a new tree.
  uint64_t durable_cursor(uint32_t change, uint32_t index) const;

  // Durably records an address's post-sign cursor state.
  void persist_tree_state(uint32_t change, uint32_t index, const std::vector<uint8_t>& state);

  // Forward-only: a fence below the live cursor is ignored, since moving it back would allow leaf reuse.
  // Advances an address's cursor to fence if it lags; never moves it backward.
  bool apply_leaf_fence(uint32_t change, uint32_t index, uint64_t fence);

  // Returns the root of the branch's address at index 0.
  OwnerRoot branch_address(uint32_t change);

  // Reads the active receive cursor without creating a tree or advancing the index.
  bool active_receive_at_reserve();

  // Before elective or reserve-driven retirement, the caller must verify an on-chain receipt.
  OwnerRoot active_receive_address(const std::function<void()>& require_receipt = {}, bool request_rotation = false);

  // Leaves left before the address's tree is exhausted.
  uint64_t leaves_remaining_at(uint32_t change, uint32_t index);

  // Every recorded owner root, receive and change.
  std::vector<OwnerRoot> all_roots() const;

  const std::map<uint32_t, OwnerRoot>& allocated_roots(uint32_t change) const {
    return change == 0 ? roots_ : change_roots_;
  }

  // The allocated address indices of a branch.
  std::vector<uint32_t> allocated_indices(uint32_t change) const;

  // Runs the gap-limit seed-only recovery scan for this account against a chain view.
  RecoveryResult recover_against(const RecoveryChainView& chain,
                                 uint32_t coinbase_maturity = 128,
                                 int gap_limit = 1,
                                 const OwnerRoot* excluded_destination = nullptr) const;
  // Records recovered roots and advances the active pointers past them.
  void adopt_recovered(const RecoveryResult& r);

  // Install the exact address inventory, including allocated but inactive receive and change roots.
  void adopt_handoff_addresses(const std::array<std::map<uint32_t, OwnerRoot>, 2>& roots,
                               uint32_t active_receive,
                               uint32_t active_change);

  // Exports the public manifest (no secret) for backup metadata and watch-only use.
  KeychainManifest export_manifest(Network net) const;

private:
  static KeyManager open_keychain(const std::string& dir,
                                  const Bip39Seed& seed,
                                  uint32_t account,
                                  bool create_if_missing);
  KeyManager(std::string dir, Bip39Seed seed, uint32_t account);

  SecretSeed seed_for(uint32_t change, uint32_t address_index) const;
  std::unique_ptr<XmssTree> read_tree(uint32_t change, uint32_t index) const;
  XmssTree* load_tree(uint32_t change, uint32_t index, bool create_if_missing);
  std::string tree_path(uint32_t change, uint32_t index) const;
  uint32_t active_change_index();
  OwnerRoot change_root_for(uint32_t change_index);
  std::optional<std::pair<uint32_t, uint32_t>> locate(const OwnerRoot& owner) const;
  void persist();

  std::string dir_;
  Bip39Seed seed_;
  uint32_t account_ = 0;
  uint32_t active_ = 0;
  uint32_t change_active_ = 0;
  std::map<uint32_t, OwnerRoot> roots_;
  std::map<uint32_t, OwnerRoot> change_roots_;
  std::map<std::pair<uint32_t, uint32_t>, std::unique_ptr<XmssTree>> trees_;
  std::set<std::pair<uint32_t, uint32_t>> unpersisted_fences_;
  std::map<uint32_t, OwnerRoot> change_root_memo_;
  size_t folds_ = 0;
  bool mlocked_ = false;
};

}

#endif
