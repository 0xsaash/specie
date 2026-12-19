// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Inspect a planned move while the original is the only open signer for this seed.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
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
UniValue inspect_source(WalletContext& w, const std::string& destination) {
  require_keys(w);
  if (!w.signer || !w.installation_device || !w.installation_device->primary || !w.installation_device->lease)
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_REQUIRED: open the original primary signing installation");
  if (destination.size() != 32 || destination.find_first_not_of("0123456789abcdef") != std::string::npos ||
      destination == w.installation_device->id)
    throw JSONRPCError(RPC_INVALID_PARAMETER,
                       "HANDOFF_DESTINATION_INVALID: supply the separate receiver's destination ID");
  if (has_restore_history_gap(w) || !w.vault_key_ready || !w.vault_replica_expected)
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: the original signing history is required");
  UniValue out(UniValue::VOBJ);
  try {
    with_exclusive_source(*w.installation_device, [&] {
      const auto journal = w.signer->journal_snapshot();
      require_source_ranges(w.ranges, w.device_id);
      const auto replicas = read_replicas(w, w.vault_path);
      if (!replicas.own)
        throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: the source's configured backup is missing");
      for (const auto& copy : replicas.contents) {
        if (!copy.writer || copy.writer->device_id != w.device_id)
          throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_SHARED: found a backup from another writer");
        require_source_ranges(copy.ranges, w.device_id);
        const auto sequence = w.vault_sequences.find(w.device_id);
        if (sequence == w.vault_sequences.end() || sequence->second < copy.writer->sequence)
          throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_SOURCE_INCOMPLETE: the backup writer sequence is ahead");
        require_backup_coverage(journal, copy);
      }
      out.pushKV("network", std::string(node_chain_name(w.net)));
      out.pushKV("account", uint64_t(w.account));
      out.pushKV("source_id", w.installation_device->id);
      out.pushKV("destination_id", destination);
      out.pushKV("receive_addresses", uint64_t(w.km->allocated_roots(0).size()));
      out.pushKV("change_addresses", uint64_t(w.km->allocated_roots(1).size()));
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
      "this call, its restored-state markers and its recorded signing grants. It remains active. A preview grants no "
      "authority to the destination and cannot be used to activate it.",
      {{"destination_id", RPCArg::Type::STR, RPCArg::Optional::NO, "destination ID returned by receiver preparation"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "network", "wallet network"},
                 {RPCResult::Type::NUM, "account", "wallet account"},
                 {RPCResult::Type::STR, "source_id", "active source installation"},
                 {RPCResult::Type::STR, "destination_id", "operator-selected receiver"},
                 {RPCResult::Type::NUM, "receive_addresses", "allocated receive addresses"},
                 {RPCResult::Type::NUM, "change_addresses", "allocated change addresses"},
                 {RPCResult::Type::NUM, "bound_leaves", "local leaf reservations including historical transactions"},
                 {RPCResult::Type::NUM, "frozen_branches", "known frozen branches"},
                 {RPCResult::Type::NUM, "frozen_addresses", "known individually frozen addresses"}}},
      RPCExamples{HelpExampleCli("previewhandoff", "\"destination_id\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) {
        RpcTrace trace{req};
        return inspect_source(EnsureWalletContext(req.context), req.params[0].get_str());
      }};
}
}
