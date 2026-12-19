// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Reserve every signing leaf of a transaction in one journal write before signing its inputs.

#include "binding_record.hpp"
#include "specie/wallet/tx_sign.h"
#include <chrono>

#include <algorithm>

namespace specie::wallet {

void validate_replay(const ReplayBlob& replay) {
  if (replay.version != 1 && replay.version != 2)
    throw UnbindableVersion();
  // The binding must still be readable after restart, before this leaf is consumed.
  if (!ReplayBlob::deserialize(replay.serialize()))
    throw std::invalid_argument("bind_and_sign: invalid replay record");
}

void BindOnceSigner::require_fresh() const {
  if (!fresh_ || !fresh_())
    throw StaleFreshness();
}

static void require_spend_leaf(uint64_t leaf, bool sweeping_out) {
  if (leaf >= DISASTER_LEAF_BEGIN)
    throw DisasterLeafReserved();
  if (leaf >= SWEEP_LEAF_BEGIN && !sweeping_out)
    throw AddressSweepOnly();
}

std::vector<uint8_t> BindOnceSigner::bind_and_sign(const Path& p, const Msg& dig, const ReplayBlob& replay) {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  if (recovery_destination_)
    throw std::runtime_error("RECOVERY_ONLY: ordinary and end-of-life signing are disabled");
  require_unfrozen(p.change, p.index);
  const auto it = map_.find(p);
  if (it != map_.end()) {
    if (it->second.dig != dig)
      throw AlreadyBoundToOther(it->second.dig);
    return regenerate_(p, dig);
  }
  const auto leaf = next_leaf_for(p.change, p.index);
  if (p.leaf < leaf)
    throw LeafBehindCursor(p.leaf, leaf);
  if (p.leaf != leaf)
    throw std::runtime_error("requested leaf differs from the next assigned leaf");
  require_spend_leaf(leaf, false);
  require_fresh();
  validate_replay(replay);
  reserve({{p, Binding{dig, replay}}});
  return sign_reserved(p);
}

std::vector<std::vector<uint8_t>> BindOnceSigner::bind_inputs(
    const std::vector<std::pair<uint32_t, uint32_t>>& addresses,
    Binding& binding,
    std::optional<uint32_t> sweep_change_index,
    const SigningReservation& reservation) {
  std::lock_guard<std::recursive_mutex> lk(mu_);
  if (recovery_destination_)
    throw std::runtime_error("RECOVERY_ONLY: ordinary and end-of-life signing are disabled");
  if (binding.request && find_request(binding.request->id))
    throw std::runtime_error("PAYMENT_ID_RESERVED: this payment ID is already recorded");
  const auto& replay = binding.replay;
  validate_replay(replay);
  validate_input_slots(binding);
  if (addresses.size() != replay.inputs.size())
    throw std::invalid_argument("signer input count differs from replay");
  std::map<std::pair<uint32_t, uint32_t>, Path> paths;
  if (sweep_change_index) {
    const auto target = expected_owner({1, *sweep_change_index, 0});
    if (replay.version != 1 || replay.outputs.empty() ||
        !std::all_of(replay.outputs.begin(), replay.outputs.end(), [&](const auto& out) {
          return out.owner == target;
        }))
      throw AddressSweepOnly();
  }
  for (const auto& address : addresses) {
    if (paths.count(address))
      continue;
    const auto [change, index] = address;
    const auto leaf = next_leaf_for(change, index);
    require_spend_leaf(leaf, sweep_change_index && !(change == 1 && index == *sweep_change_index));
    paths.emplace(address, Path{change, index, uint32_t(leaf)});
  }
  if (paths.empty())
    return {};
  require_fresh();
  if (binding.request && binding.request->charge)
    throw std::invalid_argument("a delegated charge is assigned by the signer");
  if (reservation.delegation) {
    if (!binding.request || store_path_.empty())
      throw std::runtime_error("DELEGATED_ID_REQUIRED: a durable payment ID is required");
    if (replay.outputs.empty() || replay.outputs.front().amount > uint64_t(A_MAX) || replay.fee_max > uint64_t(A_MAX))
      throw std::invalid_argument("invalid delegated debit");
    const auto now =
        std::chrono::floor<std::chrono::seconds>(std::chrono::system_clock::now()).time_since_epoch().count();
    if (now <= 0)
      throw std::runtime_error("DELEGATION_UNAVAILABLE: the wallet clock is unavailable");
    binding.request->charge = check_delegated_budget(map_,
                                                     *reservation.delegation,
                                                     replay.outputs.front().amount + replay.fee_max,
                                                     uint64_t(now));
  }
  std::map<Path, Binding> batch;
  for (const auto& entry : paths)
    batch.emplace(entry.second, binding);
  if (reservation.prepare_change)
    reservation.prepare_change();
  reserve(std::move(batch));
  if (reservation.on_reserved)
    reservation.on_reserved();
  std::vector<std::vector<uint8_t>> signatures;
  std::map<Path, size_t> signed_inputs;
  for (const auto& address : addresses) {
    const auto& path = paths.at(address);
    const auto [it, first] = signed_inputs.emplace(path, signatures.size());
    signatures.push_back(first ? sign_reserved(path) : signatures[it->second]);
  }
  return signatures;
}

void BindOnceSigner::reserve(std::map<Path, Binding> batch) {
  for (const auto& entry : batch)
    if (map_.count(entry.first))
      throw std::logic_error("selected signing leaf is already bound");

  // A failed write may already have renamed the file. Only reopening resolves that uncertainty.
  storage_failed_ = true;
  map_.merge(batch);
  persist();
  storage_failed_ = false;
}

std::vector<uint8_t> BindOnceSigner::sign_reserved(const Path& p) {
  const Msg& dig = map_.at(p).dig;
  const OwnerRoot owner = expected_owner(p);
  XmssTree& tree = tree_for_(p.change, p.index);
  auto sig = tree.sign_at(
      p.leaf,
      dig,
      [&](const std::vector<uint8_t>& state) {
        storage_failed_ = true;
        persist_state_(p.change, p.index, state);
        storage_failed_ = false;
      },
      owner);
  sig_cache_[p] = sig;
  return sig;
}

}
