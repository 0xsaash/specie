// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Collect the validated signing journal, address inventory, floors and payment holds of one account.
#include "handoff_state.hpp"
#include "handoff_request.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_vault_store.hpp"
#include "wallet_rpc.hpp"
#include "wallet_state_files.hpp"
#include <algorithm>
#include <rpc/protocol.h>
#include <rpc/request.h>

namespace specie::walletd {
using namespace specie::wallet;

namespace {
void require_source_ranges(const std::vector<RangeRecord>& ranges, const std::string& writer) {
  std::set<uint32_t> branches;
  for (const auto& range : ranges) {
    if (range.change > 1 || range.device_id != writer || range.range.lo != 0 || range.range.hi != LEAF_CAPACITY)
      throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_SHARED: this wallet has recorded other signing grants");
    branches.insert(range.change);
  }
  if (branches.size() != 2)
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: the wallet requires both signing branches");
}
void require_backup_coverage(const SigningJournalSnapshot& journal, const VaultContent& backup) {
  auto incomplete = [] {
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "HANDOFF_SOURCE_INCOMPLETE: reconcile the local signing records with the authenticated backup");
  };
  for (const auto& [path, saved] : backup.bindings) {
    const auto it = journal.bindings.find(path);
    if (it == journal.bindings.end())
      incomplete();
    const auto& local = it->second;
    if (saved.dig != local.dig || !(saved.replay == local.replay) ||
        (!saved.input_slots.empty() && local.input_slots != saved.input_slots) ||
        (saved.request && local.request != saved.request))
      incomplete();
  }
  for (const auto& [path, saved] : backup.recovery_leaves) {
    const auto it = journal.recovery_leaves.find(path);
    if (it == journal.recovery_leaves.end() || (saved & ~it->second).any())
      incomplete();
  }
  if (!std::includes(journal.freezes.owners.begin(),
                     journal.freezes.owners.end(),
                     backup.freezes.owners.begin(),
                     backup.freezes.owners.end()) ||
      !std::includes(journal.freezes.branches.begin(),
                     journal.freezes.branches.end(),
                     backup.freezes.branches.begin(),
                     backup.freezes.branches.end()))
    incomplete();
}
HandoffAccountState collect_handoff_state(const WalletContext& w,
                                          const std::string& destination,
                                          SigningJournalSnapshot journal) {
  HandoffAccountState state{};
  state.scope = w.vault_scope();
  state.source = w.installation_device->id;
  state.destination = destination;
  state.recovery_destination = w.signer->recovery_destination();
  const auto original_coverage = recovery_coverage(journal.recovery_leaves, journal.bindings);
  state.active_receive = w.km->active_index();
  state.active_change = w.km->change_active_index();
  state.floors = w.highwater;
  if (!w.tracker || w.highwater_path.empty() || w.binding_path.empty())
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: a local scan journal is required");
  w.km->verify_durable_keychain();
  const auto seed_for = [&](const Path& p) { return w.km->derive_path_seed(p.change, p.index); };
  const auto durable = BindOnceSigner(seed_for, w.binding_path).journal_snapshot();
  if (durable.bindings != journal.bindings || durable.recovery_leaves != journal.recovery_leaves ||
      durable.freezes.owners != journal.freezes.owners || durable.freezes.branches != journal.freezes.branches)
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: the saved and live signing journals disagree");
  const auto saved = highwater_load(w.highwater_path, seed_for);
  if (saved.value_or(HighWater{}) != w.highwater)
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: the saved and live scan journals disagree");
  auto& floors = state.floors.hw;
  for (const auto& [path, binding] : journal.bindings) {
    auto& floor = floors[{path.change, path.index}];
    if (!state.recovery_destination || path.leaf < DISASTER_LEAF_BEGIN)
      floor = std::max(floor, uint64_t(path.leaf) + 1);
  }
  for (const auto& [address, leaves] : journal.recovery_leaves)
    floors.try_emplace(address, 0);
  for (const auto& address : journal.freezes.owners)
    floors.try_emplace(address, 0);
  for (const auto& [address, floor] : floors)
    if (address.first > 1 || !w.km->allocated_roots(address.first).count(address.second) || floor > LEAF_CAPACITY)
      throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: address records do not match the keychain");
  for (const auto change : {0u, 1u}) {
    state.roots[change] = w.km->allocated_roots(change);
    for (const auto& [index, owner] : state.roots[change]) {
      if (w.tracker->has_unindexed_spend(owner))
        throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: a confirmed spend has no valid leaf index");
      auto& floor = floors[{change, index}];
      floor = std::max(
          {floor,
           w.km->durable_cursor(change, index),
           w.tracker->observed_leaf_floor(owner,
                                          {{0, state.recovery_destination ? DISASTER_LEAF_BEGIN : LEAF_CAPACITY}})});
      if (const auto observed = w.tracker->observed_recovery_leaves(owner))
        journal.recovery_leaves[{change, index}] |= *observed;
    }
  }
  if (state.recovery_destination) {
    const auto use = w.signer->recovery_use();
    if (use == RecoveryUse::Unverified ||
        original_coverage != recovery_coverage(journal.recovery_leaves, journal.bindings))
      throw std::runtime_error("RECOVERY_JOURNAL_UNVERIFIED: handoff requires coverage of the last reservation");
    if (w.km->locate_owner(*state.recovery_destination))
      throw std::runtime_error("RECOVERY_DESTINATION_OWNED: the recovery destination belongs to this seed");
    state.recovery_started = use == RecoveryUse::Resume;
  }
  journal.freezes.branches = frozen_branches_of(w);
  state.used_coins = read_used_coins(w);
  const auto saved_invoices = read_paid_invoices(w);
  if (state.used_coins != w.used_coins ||
      !std::includes(w.paid_invoices.begin(), w.paid_invoices.end(), saved_invoices.begin(), saved_invoices.end()))
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: saved and live payment holds disagree");
  // Unlock can recover additional invoice commitments from the durable binding journal.
  state.paid_invoices = w.paid_invoices;
  state.pending_spends = w.pending_spends;
  state.cached_wires = collect_handoff_wires(w, journal);
  state.journal = std::move(journal);
  return state;
}
}

void require_handoff_participants(WalletContext& w,
                                  const std::string& destination,
                                  const std::optional<std::string>& request) {
  require_keys(w);
  if (!w.signer || !w.installation_device || (!w.installation_device->primary && !w.signer->recovery_destination()) ||
      !w.installation_device->lease)
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_REQUIRED: open the original primary signing installation");
  if (!valid_destination_id(destination) || destination == w.installation_device->id)
    throw JSONRPCError(RPC_INVALID_PARAMETER,
                       "HANDOFF_DESTINATION_INVALID: supply the separate receiver's destination ID");
  if (request && !verify_handoff_request(w, destination, *request))
    throw JSONRPCError(
        RPC_INVALID_PARAMETER,
        "HANDOFF_DESTINATION_INVALID: receiver request does not match the selected destination, wallet account or network");
}

void with_handoff_source(WalletContext& w,
                         const std::string& destination,
                         const std::optional<std::string>& request,
                         const std::function<void(HandoffAccountState, const ExclusiveSource&)>& consume) {
  require_handoff_participants(w, destination, request);
  if (!w.signer->recovery_destination() &&
      (has_restore_history_gap(w) || !w.vault_key_ready || !w.vault_replica_expected))
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: the original signing history is required");
  try {
    with_exclusive_source(*w.installation_device, w.account, [&](const ExclusiveSource& lease) {
      if (w.signer->recovery_destination()) {
        auto state = collect_handoff_state(w, destination, w.signer->journal_snapshot());
        state.receiver_verified = request.has_value();
        consume(std::move(state), lease);
        return;
      }
      if (w.vault_sequences.size() != 1 || !w.vault_sequences.contains(w.device_id))
        throw JSONRPCError(
            RPC_WALLET_ERROR,
            "HANDOFF_SOURCE_SHARED: the recorded vault writers do not identify this device as sole writer");
      auto journal = w.signer->journal_snapshot();
      require_source_ranges(w.ranges, w.device_id);
      if (!durable_ranges_match(w))
        throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: saved and live signing grants disagree");
      const auto replicas = read_replicas(w, w.vault_path);
      if (!replicas.own)
        throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: the source's configured backup is missing");
      for (const auto& copy : replicas.contents) {
        if (!copy.writer || copy.writer->device_id != w.device_id)
          throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_SHARED: found a backup from another writer");
        require_source_ranges(copy.ranges, w.device_id);
        if (w.vault_sequences.at(w.device_id) < copy.writer->sequence)
          throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: the backup writer sequence is ahead");
        require_backup_coverage(journal, copy);
        for (const auto& allocation : copy.pending_allocs)
          if (!w.km->allocated_roots(allocation.change).contains(allocation.index))
            throw JSONRPCError(RPC_WALLET_ERROR,
                               "HANDOFF_SOURCE_INCOMPLETE: an address allocation is missing from the source keychain");
      }
      auto state = collect_handoff_state(w, destination, std::move(journal));
      state.receiver_verified = request.has_value();
      consume(std::move(state), lease);
    });
  } catch (const SigningLeaseLost& e) {
    wallet_lock(w);
    throw JSONRPCError(RPC_WALLET_ERROR, e.what());
  } catch (const std::exception& e) {
    throw JSONRPCError(RPC_WALLET_ERROR, e.what());
  }
}

HandoffAccountState inspect_handoff_source(WalletContext& w,
                                           const std::string& destination,
                                           const std::optional<std::string>& request) {
  HandoffAccountState result{};
  with_handoff_source(w, destination, request, [&](HandoffAccountState state, const ExclusiveSource&) {
    result = std::move(state);
  });
  return result;
}
}
