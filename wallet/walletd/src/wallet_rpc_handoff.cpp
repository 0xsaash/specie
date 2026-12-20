// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Inspect a planned move while the original is the only open signer for this seed.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "handoff_state.hpp"
#include "handoff_stage.hpp"
#include <crypto/hex_base.h>
#include "node_tx.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/util.h>
#include <univalue.h>

namespace specie::walletd {
using namespace specie::wallet;
namespace {
UniValue preview_result(const HandoffAccountState& state) {
  UniValue out(UniValue::VOBJ);
  out.pushKV("network", std::string(node_chain_name(state.scope.network)));
  out.pushKV("account", uint64_t(state.scope.account));
  out.pushKV("source_id", state.source);
  out.pushKV("destination_id", state.destination);
  out.pushKV("receiver_verified", state.receiver_verified);
  if (state.recovery_destination)
    out.pushKV("recovery_destination", encode_address(state.scope.network, *state.recovery_destination));
  out.pushKV("receive_addresses", uint64_t(state.roots[0].size()));
  out.pushKV("change_addresses", uint64_t(state.roots[1].size()));
  UniValue floors(UniValue::VARR);
  for (const auto& [address, floor] : state.floors.hw) {
    UniValue row(UniValue::VOBJ);
    row.pushKV("branch", uint64_t(address.first));
    row.pushKV("index", uint64_t(address.second));
    row.pushKV("cursor_floor", floor);
    floors.push_back(std::move(row));
  }
  out.pushKV("address_floors", std::move(floors));
  out.pushKV("bound_leaves", uint64_t(state.journal.bindings.size()));
  out.pushKV("frozen_branches", uint64_t(state.journal.freezes.branches.size()));
  out.pushKV("frozen_addresses", uint64_t(state.journal.freezes.owners.size()));
  out.pushKV("cached_payments", uint64_t(state.cached_wires.size()));
  out.pushKV("paid_invoices", uint64_t(state.paid_invoices.size()));
  return out;
}
}
RPCMethod previewhandoff() {
  return RPCMethod{
      "previewhandoff",
      "Review a signing handoff. The source checks seed-wide account coverage, its signing journal and address floors. "
      "A recovery-only source also identifies the fixed receiving address for future sweeps. The source remains active.",
      {{"destination_id", RPCArg::Type::STR, RPCArg::Optional::NO, "destination ID confirmed on the receiving device"},
       {"receiver_request",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "authenticate the prepared receiver for this account and network"}},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {{RPCResult::Type::STR, "network", "wallet network"},
           {RPCResult::Type::NUM, "account", "wallet account"},
           {RPCResult::Type::STR, "source_id", "active source installation"},
           {RPCResult::Type::STR, "destination_id", "operator-selected receiver"},
           {RPCResult::Type::BOOL,
            "receiver_verified",
            "a supplied request matched the selected destination, wallet account and network"},
           {RPCResult::Type::STR, "recovery_destination", true, "fixed evacuation address for recovery-only handoff"},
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
           {RPCResult::Type::NUM, "cached_payments", "saved payment wires checked against the journal"},
           {RPCResult::Type::NUM, "paid_invoices", "known paid output commitments"},
           {RPCResult::Type::NUM, "bound_leaves", "local leaf reservations including historical transactions"},
           {RPCResult::Type::NUM, "frozen_branches", "known frozen branches"},
           {RPCResult::Type::NUM, "frozen_addresses", "known individually frozen addresses"}}},
      RPCExamples{HelpExampleCli("previewhandoff", "\"destination_id\" \"receiver_request\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) {
        RpcTrace trace{req};
        const auto& request = req.params[1];
        return preview_result(
            inspect_handoff_source(EnsureWalletContext(req.context),
                                   req.params[0].get_str(),
                                   request.isNull() ? std::nullopt : std::optional{request.get_str()}));
      }};
}
RPCMethod stagehandoff() {
  return RPCMethod{
      "stagehandoff",
      "Save the current account snapshot for a verified receiver. The source remains active. "
      "Supply a transfer ID to return the exact previously saved package. One package is retained in this wallet.",
      {{"destination_id", RPCArg::Type::STR, RPCArg::Optional::NO, "receiver ID confirmed on the destination"},
       {"receiver_request", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "authenticated receiver request"},
       {"transfer_id", RPCArg::Type::STR_HEX, RPCArg::Optional::OMITTED, "redeliver this exact staged package"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "status", "staged"},
                 {RPCResult::Type::STR, "source_id", "original installation"},
                 {RPCResult::Type::STR, "destination_id", "selected receiver"},
                 {RPCResult::Type::STR_HEX, "transfer_id", "SHA-256 of the encrypted package"},
                 {RPCResult::Type::STR_HEX, "blob_hex", "encrypted snapshot without signing authority"}}},
      RPCExamples{HelpExampleCli("stagehandoff", "\"destination_id\" \"receiver_request\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) {
        RpcTrace trace{req};
        auto& w = EnsureWalletContext(req.context);
        const auto destination = req.params[0].get_str();
        const auto& id = req.params[2];
        try {
          const auto saved = stage_handoff(w,
                                           destination,
                                           req.params[1].get_str(),
                                           id.isNull() ? std::nullopt : std::optional{id.get_str()});
          UniValue out(UniValue::VOBJ);
          out.pushKV("status", "staged");
          out.pushKV("source_id", w.installation_device->id);
          out.pushKV("destination_id", destination);
          out.pushKV("transfer_id", saved.id);
          out.pushKV("blob_hex", HexStr(saved.bytes));
          return out;
        } catch (const std::exception& e) {
          throw JSONRPCError(RPC_WALLET_ERROR, e.what());
        }
      }};
}
}
