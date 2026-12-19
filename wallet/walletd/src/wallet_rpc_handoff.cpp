// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Inspect a planned move while the original is the only open signer for this seed.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "handoff_request.hpp"
#include "wallet_vault_store.hpp"
#include "node_tx.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/util.h>
#include <univalue.h>
#include <algorithm>
#include <set>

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
// Keep a floor for every allocated address, including inactive receive and change roots.
UniValue inspect_address_floors(const WalletContext& w, const SigningJournalSnapshot& journal) {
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
  auto floors = w.highwater.hw;
  for (const auto& [path, binding] : journal.bindings) {
    auto& floor = floors[{path.change, path.index}];
    floor = std::max(floor, uint64_t(path.leaf) + 1);
  }
  for (const auto& [address, leaves] : journal.recovery_leaves)
    floors.try_emplace(address, 0);
  for (const auto& address : journal.freezes.owners)
    floors.try_emplace(address, 0);
  for (const auto& [address, floor] : floors)
    if (address.first > 1 || !w.km->allocated_roots(address.first).count(address.second) || floor > LEAF_CAPACITY)
      throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: address records do not match the keychain");
  UniValue out(UniValue::VARR);
  for (const auto change : {0u, 1u}) {
    for (const auto& [index, owner] : w.km->allocated_roots(change)) {
      if (w.tracker->has_unindexed_spend(owner))
        throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: a confirmed spend has no valid leaf index");
      const auto floor = std::max({floors[{change, index}],
                                   w.km->durable_cursor(change, index),
                                   w.tracker->observed_leaf_floor(owner, {{0, LEAF_CAPACITY}})});
      UniValue row(UniValue::VOBJ);
      row.pushKV("branch", uint64_t(change));
      row.pushKV("index", uint64_t(index));
      row.pushKV("cursor_floor", floor);
      out.push_back(std::move(row));
    }
  }
  return out;
}
UniValue inspect_source(WalletContext& w, const std::string& destination, const UniValue& request) {
  require_keys(w);
  if (!w.signer || !w.installation_device || !w.installation_device->primary || !w.installation_device->lease)
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_REQUIRED: open the original primary signing installation");
  if (!valid_destination_id(destination) || destination == w.installation_device->id)
    throw JSONRPCError(RPC_INVALID_PARAMETER,
                       "HANDOFF_DESTINATION_INVALID: supply the separate receiver's destination ID");
  if (!request.isNull() && (!request.isStr() || !verify_handoff_request(w, destination, request.get_str())))
    throw JSONRPCError(
        RPC_INVALID_PARAMETER,
        "HANDOFF_DESTINATION_INVALID: receiver request does not match the selected destination, wallet account or network");
  if (has_restore_history_gap(w) || !w.vault_key_ready || !w.vault_replica_expected)
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: the original signing history is required");
  UniValue out(UniValue::VOBJ);
  try {
    with_exclusive_source(*w.installation_device, [&] {
      if (w.vault_sequences.size() != 1 || !w.vault_sequences.contains(w.device_id))
        throw JSONRPCError(
            RPC_WALLET_ERROR,
            "HANDOFF_SOURCE_SHARED: the recorded vault writers do not identify this device as sole writer");
      const auto journal = w.signer->journal_snapshot();
      require_source_ranges(w.ranges, w.device_id);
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
      out.pushKV("network", std::string(node_chain_name(w.net)));
      out.pushKV("account", uint64_t(w.account));
      out.pushKV("source_id", w.installation_device->id);
      out.pushKV("destination_id", destination);
      out.pushKV("receiver_verified", !request.isNull());
      out.pushKV("receive_addresses", uint64_t(w.km->allocated_roots(0).size()));
      out.pushKV("change_addresses", uint64_t(w.km->allocated_roots(1).size()));
      out.pushKV("address_floors", inspect_address_floors(w, journal));
      out.pushKV("bound_leaves", uint64_t(journal.bindings.size()));
      out.pushKV("frozen_branches", uint64_t(frozen_branches_of(w).size()));
      out.pushKV("frozen_addresses", uint64_t(journal.freezes.owners.size()));
    });
  } catch (const SigningLeaseLost& e) {
    wallet_lock(w);
    throw JSONRPCError(RPC_WALLET_ERROR, e.what());
  } catch (const std::exception& e) {
    throw JSONRPCError(RPC_WALLET_ERROR, e.what());
  }
  return out;
}
}
RPCMethod previewhandoff() {
  return RPCMethod{
      "previewhandoff",
      "Review the source and destination of a planned normal signing handoff. The source checks seed-wide access for "
      "this call, its recorded signing grants and the saved cursor floors for all allocated addresses. It remains active. A preview grants no "
      "authority to the destination and cannot be used to activate it.",
      {{"destination_id", RPCArg::Type::STR, RPCArg::Optional::NO, "destination ID confirmed on the receiving device"},
       {"receiver_request",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "authenticate the prepared receiver for this account and network"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "network", "wallet network"},
                 {RPCResult::Type::NUM, "account", "wallet account"},
                 {RPCResult::Type::STR, "source_id", "active source installation"},
                 {RPCResult::Type::STR, "destination_id", "operator-selected receiver"},
                 {RPCResult::Type::BOOL,
                  "receiver_verified",
                  "a supplied request matched the selected destination, wallet account and network"},
                 {RPCResult::Type::NUM, "receive_addresses", "allocated receive addresses"},
                 {RPCResult::Type::NUM, "change_addresses", "allocated change addresses"},
                 {RPCResult::Type::ARR,
                  "address_floors",
                  "lower bounds on the monotonic cursor for this source",
                  {{RPCResult::Type::OBJ,
                    "",
                    "",
                    {{RPCResult::Type::NUM, "branch", "receive (0) or change (1)"},
                     {RPCResult::Type::NUM, "index", "address index"},
                     {RPCResult::Type::NUM, "cursor_floor", "lower bound in leaves"}}}}},
                 {RPCResult::Type::NUM, "bound_leaves", "local leaf reservations including historical transactions"},
                 {RPCResult::Type::NUM, "frozen_branches", "known frozen branches"},
                 {RPCResult::Type::NUM, "frozen_addresses", "known individually frozen addresses"}}},
      RPCExamples{HelpExampleCli("previewhandoff", "\"destination_id\" \"receiver_request\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) {
        RpcTrace trace{req};
        return inspect_source(EnsureWalletContext(req.context), req.params[0].get_str(), req.params[1]);
      }};
}
}
