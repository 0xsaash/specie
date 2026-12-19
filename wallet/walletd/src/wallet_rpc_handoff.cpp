// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Inspect a planned move while the original is the only open signer for this seed.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "handoff_state.hpp"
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
}
