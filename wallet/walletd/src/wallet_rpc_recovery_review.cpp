// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Recheck the reviewed batch on both sides of a single operator decision.
#include "wallet_recovery_review.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_rpc_methods.hpp"

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/util.h>
#include <univalue.h>

namespace specie::walletd {
RPCMethod reviewrecoverysweep() {
  return RPCMethod{
      "reviewrecoverysweep",
      "Review a first recovery or blind repeat after device loss on the daemon's operator terminal. "
      "The daemon rechecks the pinned quote after confirmation. "
      "The result records the decision for this call. It grants no future spending authority.",
      {{"source", RPCArg::Type::STR, RPCArg::Optional::NO, "scanned source address"},
       {"destination", RPCArg::Type::STR, RPCArg::Optional::NO, "independently controlled receiving address"},
       {"expected_quote_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "ID returned by previewrecoverysweep"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR_HEX, "quote_id", "reviewed batch"},
                 {RPCResult::Type::STR, "decision", "first_recovery or blind_repeat"}}},
      RPCExamples{HelpExampleCli("reviewrecoverysweep", "\"source\" \"destination\" \"quote_id\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) {
        RpcTrace trace(req);
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        const auto console = w.recovery_console;
        if (!console)
          throw JSONRPCError(
              RPC_WALLET_ERROR,
              "RECOVERY_CONSOLE_REQUIRED: start walletd with --recovery-console on the operator's terminal");
        const auto& id = req.params[2];
        if (!id.isStr())
          throw JSONRPCError(RPC_INVALID_PARAMETER, "RECOVERY_QUOTE_ID_INVALID: a reviewed quote ID is required");
        auto recheck = [&] { return current_recovery_quote(w, req.params[0].get_str(), req.params[1].get_str(), id); };
        const auto quote = recheck();
        const auto session = console->session();
        std::string decision;
        try {
          trace.wait_without_wallet_lock([&] { decision = console->review(quote, session); });
          console->require_current(session);
        } catch (const std::runtime_error& error) {
          throw JSONRPCError(RPC_WALLET_ERROR, error.what());
        }
        recheck();
        UniValue result(UniValue::VOBJ);
        result.pushKV("quote_id", quote["quote_id"]);
        result.pushKV("decision", decision);
        return result;
      }};
}
}
