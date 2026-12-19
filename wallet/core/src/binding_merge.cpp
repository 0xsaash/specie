// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Merge authenticated replay details without losing known input placements or caller payment IDs.
#include "binding_record.hpp"
namespace specie::wallet {
BindingMerge stage_binding_records(const std::map<Path, Binding>& local, const std::map<Path, Binding>& incoming) {
  BindingMerge result;
  bool inconsistent = false;
  for (const auto& [path, record] : incoming) {
    validate_replay(record.replay);
    validate_input_slots(record);
    auto it = local.find(path);
    if (it == local.end()) {
      result.updates.emplace(path, record);
      ++result.added;
      continue;
    }
    const auto& prior = it->second;
    if (prior.dig != record.dig) {
      result.conflicts.push_back({path, prior.dig, record.dig});
      continue;
    }
    if (!(prior.replay == record.replay) ||
        (!prior.input_slots.empty() && !record.input_slots.empty() && prior.input_slots != record.input_slots) ||
        (prior.request && record.request && prior.request != record.request)) {
      inconsistent = true;
      continue;
    }
    const bool add_slots = prior.input_slots.empty() && !record.input_slots.empty();
    const bool add_request = !prior.request && record.request.has_value();
    if (add_slots || add_request) {
      auto complete = prior;
      if (add_slots)
        complete.input_slots = record.input_slots;
      if (add_request)
        complete.request = record.request;
      result.updates.emplace(path, std::move(complete));
      ++result.completed;
    }
  }
  // Check all overlapping records before changing any local binding.
  if (inconsistent) {
    VaultReplayConflict error;
    for (const auto& conflict : result.conflicts)
      error.freezes.owners.emplace(conflict.path.change, conflict.path.index);
    throw error;
  }
  return result;
}

void BindingMerge::apply_to(std::map<Path, Binding>& local) {
  local.merge(updates);
  for (auto& [path, record] : updates)
    local.at(path) = std::move(record);
}
}
