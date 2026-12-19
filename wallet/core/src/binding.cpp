// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Leaf allocation, durable binding lookups, conflict freezes, and exact signature replay.
#include "binding_record.hpp"

#include "specie/wallet/secure_wipe.h"

#include <algorithm>
#include <stdexcept>

namespace specie::wallet {
BindOnceSigner::BindOnceSigner(std::function<Seed(const Path&)> seed_for,
                               std::string store_path,
                               std::optional<OwnerRoot> recovery_destination,
                               std::filesystem::path recovery_head,
                               RecoveryBackend recovery_backend)
    : recovery_destination_(recovery_destination), recovery_backend_(recovery_backend), seed_for_(std::move(seed_for)),
      store_path_(std::move(store_path)) {
  if (!recovery_head.empty()) {
    if (!recovery_destination_ || store_path_.empty())
      throw std::invalid_argument("recovery journal requires an installation destination and local store");
    recovery_journal_ = std::make_unique<RecoveryJournal>(std::move(recovery_head), *recovery_destination_, seed_for_);
    recovery_journal_->reconcile(store_path_);
  }
  load();
}

std::optional<Msg> BindOnceSigner::is_bound(const Path& p) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  auto it = map_.find(p);
  if (it == map_.end())
    return std::nullopt;
  return it->second.dig;
}

bool BindOnceSigner::has_input_reservation(const Hash& commitment, uint64_t settled_expiry) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  for (const auto& [path, binding] : map_) {
    const auto& replay = binding.replay;
    if (replay.expiry_height != 0 && replay.expiry_height <= settled_expiry)
      continue;
    if (std::find(replay.inputs.begin(), replay.inputs.end(), commitment) != replay.inputs.end())
      return true;
  }
  return false;
}

std::optional<Binding> BindOnceSigner::find_request(const std::array<uint8_t, 32>& id) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  if (storage_failed_)
    throw std::runtime_error("signer storage write failed; reopen the wallet before looking up payments");
  const Binding* found = nullptr;
  for (const auto& [path, binding] : map_) {
    if (!binding.request || binding.request->id != id)
      continue;
    if (found && (found->dig != binding.dig || found->request->terms != binding.request->terms))
      throw std::runtime_error("PAYMENT_ID_CONFLICT: more than one payment is recorded for this ID");
    found = &binding;
  }
  return found ? std::optional<Binding>(*found) : std::nullopt;
}

std::map<Path, Binding> BindOnceSigner::bindings() const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  return map_;
}

std::optional<ReplayBlob> BindOnceSigner::replay_of(const Path& p) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  auto it = map_.find(p);
  if (it == map_.end())
    return std::nullopt;
  return it->second.replay;
}

void BindOnceSigner::set_tree_provider(
    std::function<XmssTree&(uint32_t, uint32_t)> tree_for,
    std::function<void(uint32_t, uint32_t, const std::vector<uint8_t>&)> persist_state,
    std::function<OwnerRoot(uint32_t, uint32_t)> owner_for) {
  owner_for_ = std::move(owner_for);
  tree_for_ = std::move(tree_for);
  persist_state_ = std::move(persist_state);
}

OwnerRoot BindOnceSigner::expected_owner(const Path& p) const {
  if (owner_for_)
    return owner_for_(p.change, p.index);
  Seed seed = seed_for_(Path{p.change, p.index, 0});
  ScopeWipe wipe(seed);
  return XmssTree::owner_root_for_seed(seed);
}

void BindOnceSigner::set_device(std::string device_id, std::function<std::vector<RangeRecord>()> ranges_for) {
  device_id_ = std::move(device_id);
  ranges_for_ = std::move(ranges_for);
}

void BindOnceSigner::freeze_conflicts(const std::set<uint32_t>& branches,
                                      const std::set<std::pair<uint32_t, uint32_t>>& owners) {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_reconciled_recovery();
  const auto previous = std::pair{freezes_.branches.size(), freezes_.owners.size()};
  freezes_.branches.insert(branches.begin(), branches.end());
  freezes_.owners.insert(owners.begin(), owners.end());
  if (!freezes_pending_ && previous == std::pair{freezes_.branches.size(), freezes_.owners.size()})
    return;
  // A retry must persist the same freeze when its preceding write failed.
  freezes_pending_ = true;
  persist();
  freezes_pending_ = false;
}

std::set<uint32_t> BindOnceSigner::frozen_branches() const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  return freezes_.branches;
}

std::set<std::pair<uint32_t, uint32_t>> BindOnceSigner::frozen_owners() const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  return freezes_.owners;
}

SigningJournalSnapshot BindOnceSigner::journal_snapshot() const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  if (storage_failed_ || freezes_pending_)
    throw std::runtime_error("cannot export signing records before the journal is durable");
  return {map_, recovery_leaves_, freezes_};
}

bool BindOnceSigner::owner_conflicted(uint32_t change, uint32_t index) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  return freezes_.owners.count({change, index}) != 0;
}

void BindOnceSigner::require_reconciled_recovery() const {
  if (recovery_journal_ && storage_failed_)
    throw std::runtime_error("signer storage write failed; reopen to reconcile the recovery journal");
}

void BindOnceSigner::require_unfrozen(uint32_t change, uint32_t index) const {
  if (storage_failed_)
    throw std::runtime_error("signer storage write failed; reopen the wallet before signing");
  if (freezes_pending_)
    throw std::runtime_error("signer freeze write is pending; persist the freeze before signing");
  if (freezes_.branches.count(change))
    throw NoLeafRange();
  if (freezes_.owners.count({change, index}))
    throw std::runtime_error("VAULT_BINDING_CONFLICT: signing is frozen for this address");
}

// Returns the next unused leaf for an address within this device's enrolled range.
uint64_t BindOnceSigner::next_leaf_for(uint32_t change, uint32_t index) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  if (recovery_destination_)
    throw std::runtime_error("RECOVERY_ONLY: ordinary and end-of-life signing are disabled");
  require_unfrozen(change, index);
  if (!tree_for_)
    throw CursorUnavailable();

  std::vector<LeafRange> candidates{LeafRange{0, LEAF_CAPACITY}};
  if (ranges_for_) {
    const std::vector<RangeRecord> claims = ranges_for_();
    candidates = effective_ranges(claims, device_id_, change);
    if (candidates.empty())
      (void)range_for(claims, device_id_, change);
    if (candidates.empty())
      throw LeafRangeExhausted();
  }
  for (const LeafRange& r : candidates) {
    const bool whole_tree = (r.lo == 0 && r.hi == LEAF_CAPACITY);
    const uint64_t handle_cursor =
        std::max<uint64_t>(tree_for_(change, index).cursor(), floor_for_ ? floor_for_(change, index, whole_tree) : 0);
    std::optional<uint64_t> highest_bound;
    for (const auto& [path, b] : map_) {
      (void)b;
      if (path.change != change || path.index != index)
        continue;
      if (path.leaf < r.lo || path.leaf >= r.hi)
        continue;
      if (!highest_bound || path.leaf > *highest_bound)
        highest_bound = path.leaf;
    }
    const uint64_t cand = std::max<uint64_t>({r.lo, highest_bound ? *highest_bound + 1 : 0, handle_cursor});
    if (cand < r.hi)
      return next_leaf(r, highest_bound, handle_cursor);
  }
  throw LeafRangeExhausted();
}

bool BindOnceSigner::is_address_used(uint32_t change, uint32_t index) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  for (const auto& [path, b] : map_) {
    (void)b;
    if (path.change == change && path.index == index)
      return true;
  }
  return false;
}

bool BindOnceSigner::permits_replay(const Path& p, const ReplayBlob& replay) const {
  if (!recovery_destination_)
    return true;
  return p.leaf >= DISASTER_LEAF_BEGIN && p.leaf < LEAF_CAPACITY && replay.version == 1 && !replay.outputs.empty() &&
         std::all_of(
             replay.outputs.begin(),
             replay.outputs.end(),
             [&](const auto& out) { return out.owner == *recovery_destination_; });
}

const std::vector<uint8_t>* BindOnceSigner::checked_cached_signature(const Path& p,
                                                                     const Msg& dig,
                                                                     const OwnerRoot& owner) const {
  const auto cached = sig_cache_.find(p);
  if (cached == sig_cache_.end())
    return nullptr;
  try {
    verify_signed_leaf(owner, dig, p.leaf, cached->second, cached->second.size());
  } catch (...) {
    sig_cache_.erase(cached);
    throw;
  }
  return &cached->second;
}

std::vector<uint8_t> BindOnceSigner::regenerate_(const Path& p, const Msg& dig) const {
  if (recovery_destination_)
    return sign_bound_recovery(p);
  if (!tree_for_)
    throw CursorUnavailable();
  const auto owner = expected_owner(p);
  if (auto cached = checked_cached_signature(p, dig, owner))
    return *cached;
  Seed rseed = seed_for_(Path{p.change, p.index, 0});
  ScopeWipe _r(rseed);
  XmssTree replay_tree(rseed);
  auto sig = replay_tree.sign_at(p.leaf, dig, [](const std::vector<uint8_t>&) {}, owner);
  sig_cache_[p] = sig;
  return sig;
}

// Reproduces the byte-identical signature for an already-bound path.
std::vector<uint8_t> BindOnceSigner::resign(const Path& p) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_unfrozen(p.change, p.index);
  auto it = map_.find(p);
  if (it == map_.end())
    throw Unbound();
  return regenerate_(p, it->second.dig);
}

RecoveryLeafMap BindOnceSigner::recovery_leaves() const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  if (storage_failed_)
    throw std::runtime_error("signer storage write failed; reopen before exporting recovery records");
  return recovery_leaves_;
}

AddressRecoveryRecords BindOnceSigner::recovery_records_for(uint32_t change, uint32_t index) const {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  if (storage_failed_ || freezes_pending_)
    throw std::runtime_error("cannot read recovery records before the signing journal is durable");
  AddressRecoveryRecords records;
  records.account_has_recovery_history = !recovery_leaves_.empty();
  if (const auto it = recovery_leaves_.find({change, index}); it != recovery_leaves_.end())
    records.leaves = it->second;
  const auto end = map_.upper_bound({change, index, LEAF_CAPACITY - 1});
  for (auto it = map_.lower_bound({change, index, DISASTER_LEAF_BEGIN}); it != end; ++it)
    records.bindings.emplace(it->first.leaf, it->second);
  return records;
}

// Merges incoming bindings by set union without overwriting local ones; returns the count added.
size_t BindOnceSigner::adopt_bindings(const std::map<Path, Binding>& incoming, const RecoveryLeafMap& observed) {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  require_reconciled_recovery();
  RecoveryLeafMap known;
  merge_recovery_leaves(known, observed);
  for (const auto& entry : incoming)
    record_recovery_path(known, entry.first);
  BindingMerge merged;
  try {
    merged = stage_binding_records(map_, incoming);
  } catch (const VaultReplayConflict& error) {
    freeze_conflicts(error.freezes.branches, error.freezes.owners);
    throw;
  }
  merged.apply_to(map_);
  const bool observations_changed = merge_recovery_leaves(recovery_leaves_, known);
  bool owners_changed = false;
  for (const auto& conflict : merged.conflicts)
    owners_changed |= freezes_.owners.emplace(conflict.path.change, conflict.path.index).second;
  if (owners_changed || merged.added || merged.completed || observations_changed) {
    // A union can preserve more reservations after a failed write. It cannot repair the tree cursor.
    const bool require_reopen = storage_failed_;
    storage_failed_ = true;
    persist();
    storage_failed_ = require_reopen;
  }
  return merged.added;
}
}
