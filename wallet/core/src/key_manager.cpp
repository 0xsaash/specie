// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Key manager: owns the master seed and the per-address XMSS trees of one wallet account.
// It derives seeds per (change, index), persists the keychain (active indices and owner roots) and
// one sealed cursor file per address tree, and hands out receive and change addresses.
// Persisted files carry a seed fingerprint and a seed-keyed MAC; the tree body is also encrypted.
// An absent file means first use; an unreadable, forged or foreign file fails closed, because
// rebuilding a tree at leaf 0 would re-offer consumed one-time leaves and forfeit the address.
// Restoring from chain data first fences each cursor past the highest on-chain leaf.

#include "specie/wallet/key_manager.h"
#include "specie/wallet/xmss_tree.h"

#include <algorithm>
#include <stdexcept>
#include <vector>

#include "specie/wallet/abi.h"
#include "specie/wallet/leaf_cursor.h"
#include "specie/wallet/signer.h"

#include <sodium.h>

namespace specie::wallet {

KeyManager::~KeyManager() {
  sodium_munlock(seed_.data(), seed_.size());
}

KeyManager::KeyManager(std::string dir, Bip39Seed seed, uint32_t account)
    : dir_(std::move(dir)), seed_(seed), account_(account) {
  sodium_memzero(seed.data(), seed.size());
}

KeyManager::KeyManager(KeyManager&& o) noexcept
    : dir_(std::move(o.dir_)), seed_(o.seed_), account_(o.account_), active_(o.active_),
      change_active_(o.change_active_), roots_(std::move(o.roots_)), change_roots_(std::move(o.change_roots_)),
      trees_(std::move(o.trees_)), unpersisted_fences_(std::move(o.unpersisted_fences_)),
      change_root_memo_(std::move(o.change_root_memo_)), folds_(o.folds_), mlocked_(o.mlocked_) {
  if (mlocked_)
    sodium_mlock(seed_.data(), seed_.size());
}

void KeyManager::mlock_seed() {
  if (sodium_init() < 0)
    return;
  sodium_mlock(seed_.data(), seed_.size());
  mlocked_ = true;
}

SecretSeed KeyManager::seed_for(uint32_t change, uint32_t address_index) const {
  Seed s{};
  ScopeWipe _s(s);
  if (specie_derive_seed(seed_.data(), account_, change, address_index, s.data()) != 1)
    throw std::runtime_error("KeyManager: derive_seed failed");
  return s;
}

XmssTree& KeyManager::tree_for(uint32_t change, uint32_t index) {
  return *load_tree(change, index, true);
}

XmssTree* KeyManager::load_tree(uint32_t change, uint32_t index, bool create_if_missing) {
  const auto akey = std::make_pair(change, index);
  auto it = trees_.find(akey);
  if (it != trees_.end())
    return it->second.get();
  auto tree = read_tree(change, index);
  if (!tree) {
    if (!create_if_missing)
      return nullptr;
    tree = std::make_unique<XmssTree>(seed_for(change, index));
    persist_tree_state(change, index, tree->save());
  }
  return trees_.emplace(akey, std::move(tree)).first->second.get();
}

uint64_t KeyManager::durable_cursor(uint32_t change, uint32_t index) const {
  const auto address = std::make_pair(change, index);
  const auto saved = read_tree(change, index);
  const uint64_t floor = saved ? saved->cursor() : 0;
  const auto cached = trees_.find(address);
  if (unpersisted_fences_.count(address) || (cached != trees_.end() && (!saved || cached->second->cursor() != floor)))
    throw std::runtime_error("HANDOFF_SOURCE_INCOMPLETE: the saved and live address cursors disagree");
  return floor;
}

// Advances an address's cursor to fence, never backward; returns whether it moved.
bool KeyManager::apply_leaf_fence(uint32_t change, uint32_t index, uint64_t fence) {
  XmssTree& t = tree_for(change, index);
  fence = std::min<uint64_t>(fence, LEAF_CAPACITY);
  const bool advance = fence > t.cursor();
  const auto address = std::make_pair(change, index);
  if (!advance && !unpersisted_fences_.count(address))
    return false;
  if (advance) {
    // A retry must save the advanced cursor even if the previous write failed after the move.
    unpersisted_fences_.insert(address);
    if (fence == LEAF_CAPACITY)
      t.exhaust();
    else
      t.skip_to(fence);
  }
  persist_tree_state(change, index, t.save());
  unpersisted_fences_.erase(address);
  return advance;
}

OwnerRoot KeyManager::branch_address(uint32_t change) {
  return tree_for(change, 0).root();
}

uint64_t KeyManager::leaves_remaining_at(uint32_t change, uint32_t index) {
  const uint64_t cur = tree_for(change, index).cursor();
  return cur >= LEAF_CAPACITY ? 0 : LEAF_CAPACITY - cur;
}

bool KeyManager::active_receive_at_reserve() {
  const auto* tree = load_tree(0, active_, false);
  return tree && tree->cursor() >= SWEEP_LEAF_BEGIN;
}

OwnerRoot KeyManager::active_receive_address(const std::function<void()>& require_receipt, bool request_rotation) {
  while (request_rotation || tree_for(0, active_).cursor() >= SWEEP_LEAF_BEGIN) {
    if (!require_receipt)
      throw std::runtime_error("receive address retirement requires an on-chain receipt");
    require_receipt();
    pregenerate_next();
    ++active_;
    try {
      persist();
    } catch (...) {
      --active_;
      throw;
    }
    request_rotation = false;
  }
  if (!has_root(active_))
    generate(active_);
  return active_root();
}

static OwnerRoot keygen_owner(const std::array<uint8_t, 48>& s) {
  return XmssTree::owner_root_for_seed(s);
}

void KeyManager::adopt_handoff_addresses(const std::array<std::map<uint32_t, OwnerRoot>, 2>& roots,
                                         uint32_t active_receive,
                                         uint32_t active_change) {
  if (!roots[0].contains(active_receive))
    throw std::runtime_error("handoff lacks the active receive address");
  for (uint32_t branch : {0u, 1u}) {
    const auto& saved = allocated_roots(branch);
    if (!std::includes(roots[branch].begin(), roots[branch].end(), saved.begin(), saved.end()))
      throw std::runtime_error("existing keychain differs from the selected transfer");
    for (const auto& [index, root] : roots[branch])
      if (keygen_owner(seed_for(branch, index)) != root)
        throw std::runtime_error("handoff owner root does not match the receiving account");
  }
  roots_ = roots[0];
  change_roots_ = roots[1];
  active_ = active_receive;
  change_active_ = active_change;
  persist();
}

OwnerRoot KeyManager::generate(uint32_t address_index) {
  auto s = seed_for(0, address_index);
  ++folds_;
  OwnerRoot owner = keygen_owner(s);
  sodium_munlock(s.data(), s.size());
  roots_[address_index] = owner;
  persist();
  return owner;
}

OwnerRoot KeyManager::change_root_for(uint32_t change_index) {
  if (auto it = change_roots_.find(change_index); it != change_roots_.end())
    return it->second;
  if (auto it = change_root_memo_.find(change_index); it != change_root_memo_.end())
    return it->second;
  auto s = seed_for(1, change_index);
  ++folds_;
  OwnerRoot owner = keygen_owner(s);
  sodium_munlock(s.data(), s.size());
  change_root_memo_[change_index] = owner;
  return owner;
}

OwnerRoot KeyManager::generate_change(uint32_t change_index) {
  const OwnerRoot owner = change_root_for(change_index);
  change_roots_[change_index] = owner;
  change_root_memo_.erase(change_index);
  persist();
  return owner;
}

uint32_t KeyManager::active_change_index() {
  uint32_t idx = change_active_;
  if (tree_for(1, idx).cursor() >= SWEEP_LEAF_BEGIN)
    idx += 1;
  return idx;
}

KeyManager::ChangePeek KeyManager::peek_change() {
  const uint32_t idx = active_change_index();
  return {change_root_for(idx), 1u, idx};
}

OwnerRoot KeyManager::peek_change_address() {
  return peek_change().owner;
}

OwnerRoot KeyManager::commit_change_address() {
  change_active_ = active_change_index();
  OwnerRoot owner = generate_change(change_active_);
  return owner;
}

bool KeyManager::has_root(uint32_t address_index) const {
  return roots_.count(address_index) != 0;
}

OwnerRoot KeyManager::root(uint32_t address_index) const {
  auto it = roots_.find(address_index);
  if (it == roots_.end())
    throw std::runtime_error("KeyManager: no such root");
  return it->second;
}

std::optional<uint32_t> KeyManager::index_of(const OwnerRoot& owner) const {
  for (const auto& [idx, o] : roots_)
    if (o == owner)
      return idx;
  return std::nullopt;
}

std::optional<std::pair<uint32_t, uint32_t>> KeyManager::locate(const OwnerRoot& owner) const {
  for (const auto& [idx, o] : roots_)
    if (o == owner)
      return std::make_pair(0u, idx);
  for (const auto& [idx, o] : change_roots_)
    if (o == owner)
      return std::make_pair(1u, idx);
  return std::nullopt;
}

OwnerRoot KeyManager::active_root() const {
  return root(active_);
}

OwnerRoot KeyManager::pregenerate_next() {
  uint32_t n = active_ + 1;
  if (has_root(n))
    return root(n);
  return generate(n);
}

std::vector<OwnerRoot> KeyManager::all_roots() const {
  std::vector<OwnerRoot> v;
  for (const auto& [idx, o] : roots_)
    v.push_back(o);
  for (const auto& [idx, o] : change_roots_)
    v.push_back(o);
  return v;
}

std::vector<uint32_t> KeyManager::allocated_indices(uint32_t change) const {
  std::vector<uint32_t> out;
  for (const auto& [idx, o] : allocated_roots(change)) {
    (void)o;
    out.push_back(idx);
  }
  return out;
}

RecoveryResult KeyManager::recover_against(const RecoveryChainView& chain,
                                           uint32_t coinbase_maturity,
                                           int gap_limit,
                                           const OwnerRoot* excluded_destination) const {
  return specie::wallet::recover(seed_, {account_}, chain, coinbase_maturity, gap_limit, excluded_destination);
}

// Fences every cursor, then records recovered roots as signable and persists the keychain.
void KeyManager::adopt_recovered(const RecoveryResult& r) {
  for (const auto& [key, fence] : r.leaf_fence) {
    if (key.account != account_)
      continue;
    // Fences must be applied before any recovered root is recorded, so no signable root ever
    // coexists with a stale cursor.
    apply_leaf_fence(key.change, key.index, fence);
  }

  auto remember = [&](const FenceKey& key, const OwnerRoot& owner) {
    if (key.account != account_)
      return;
    if (key.change == 0) {
      roots_[key.index] = owner;
      active_ = std::max(active_, key.index);
    } else {
      change_roots_[key.index] = owner;
      change_active_ = std::max(change_active_, key.index + 1);
    }
  };
  for (const auto& [key, owner] : r.touched_roots)
    remember(key, owner);
  for (const auto& coin : r.spendable)
    if (!r.touched_roots.contains({coin.account, coin.change, coin.index}))
      remember({coin.account, coin.change, coin.index}, coin.owner);

  persist();
}

// Exports the roots and active index as a manifest covering the whole leaf range.
KeychainManifest KeyManager::export_manifest(Network net) const {
  KeychainManifest m;
  m.net = net;
  m.account = account_;
  m.active_index = active_;
  m.range_lo = 0;
  m.range_hi = (1ull << 16);
  for (const auto& [index, owner] : roots_)
    m.roots.push_back({index, owner, 0});
  for (const auto& [index, owner] : change_roots_)
    m.roots.push_back({index, owner, 1});
  return m;
}

}
