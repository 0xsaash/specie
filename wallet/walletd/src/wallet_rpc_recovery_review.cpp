// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Recheck the reviewed batch on both sides of a single operator decision.
#include "wallet_recovery_review.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_rpc_methods.hpp"
#include "wallet_spend.hpp"
#include "specie/wallet/sha256.h"
#include <crypto/hex_base.h>
#include <util/strencodings.h>

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/util.h>
#include <univalue.h>

namespace specie::walletd {
using namespace specie::wallet;

RPCMethod signrecoverysweep() {
  return RPCMethod{
      "signrecoverysweep",
      "Sign and broadcast one quoted evacuation batch after foreground terminal confirmation. Retrying the same quote returns its recorded transaction ID.",
      {{"source", RPCArg::Type::STR, RPCArg::Optional::NO, "scanned source address"},
       {"destination", RPCArg::Type::STR, RPCArg::Optional::NO, "fixed independent receiving address"},
       {"expected_quote_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "reviewed previewrecoverysweep quote ID"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "status", "broadcast or recorded"},
                 {RPCResult::Type::STR_HEX, "txid", "recorded transaction ID"},
                 {RPCResult::Type::STR_HEX, "quote_id", "reviewed batch"}}},
      RPCExamples{HelpExampleCli("signrecoverysweep", "\"source\" \"destination\" \"quote_id\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) {
        RpcTrace trace(req);
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        auto* signer = w.signer.get();
        const auto source = req.params[0].get_str(), destination = req.params[1].get_str();
        const auto& id = req.params[2];
        if (!id.isStr() || id.get_str().size() != 64 || !IsHex(id.get_str()))
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "RECOVERY_QUOTE_ID_INVALID: supply a 64-digit hexadecimal quote ID");
        if (!signer || !signer->recovery_destination())
          throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_ONLY_REQUIRED: open a recovery-only installation");
        const auto from = decode_address(w.net, source), to = decode_address(w.net, destination);
        const auto address = from ? w.km->locate_owner(*from) : std::nullopt;
        if (!address || !to || *to != *signer->recovery_destination())
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "RECOVERY_DESTINATION_MISMATCH: supply the wallet source and fixed destination");
        const auto normalized = ToLower(id.get_str());
        const std::string scope = "Specie recovery batch\n" + encode_address(w.net, *from) + "\n" +
                                  encode_address(w.net, *to) + "\n" + normalized;
        const auto request = sha256(reinterpret_cast<const uint8_t*>(scope.data()), scope.size());
        auto receipt = [&](const char* status, const Hash& txid) {
          UniValue result(UniValue::VOBJ);
          result.pushKV("status", status);
          result.pushKV("txid", HexStr(txid));
          result.pushKV("quote_id", normalized);
          return result;
        };
        bool signing_started = false;
        try {
          if (const auto saved = signer->find_request(request)) {
            const auto records = signer->recovery_records_for(address->first, address->second);
            const bool matches = std::any_of(records.bindings.begin(), records.bindings.end(), [&](const auto& entry) {
              return entry.second == *saved &&
                     signer->permits_replay({address->first, address->second, entry.first}, saved->replay);
            });
            if (!matches)
              throw JSONRPCError(RPC_WALLET_ERROR,
                                 "RECOVERY_BATCH_CONFLICT: the recorded request does not match this evacuation");
            return receipt("recorded", saved->dig);
          }
          const auto console = w.recovery_console;
          if (!console)
            throw JSONRPCError(
                RPC_WALLET_ERROR,
                "RECOVERY_CONSOLE_REQUIRED: start walletd on the operator's terminal with --recovery-console");
          if (!w.digest || !w.serialize_signed)
            throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_BATCH_UNAVAILABLE: transaction services are unavailable");
          Tx tx;
          const auto quote = current_recovery_quote(w, source, destination, id, &tx);
          const auto use = signer->recovery_use();
          const auto tip = quote["tip"].getInt<uint64_t>();
          const auto digest = w.digest(tx);
          const auto session = console->session();
          std::optional<RecoveryApproval> approval;
          trace.wait_without_wallet_lock(
              [&] { approval.emplace(console->confirm_spend(signer, use, quote, tx, digest, tip, request, session)); });
          console->require_current(session);
          if (w.signer.get() != signer)
            throw std::runtime_error("RECOVERY_REVIEW_CANCELLED: the wallet session ended");
          current_recovery_quote(w, source, destination, id);
          signing_started = true;
          const auto spend = PreparedSpend::recovery(w, tx, tip, std::move(*approval));
          try {
            if (spend.broadcast())
              return receipt("broadcast", spend.txid());
          } catch (const std::exception&) {
            // A lost node reply cannot undo the reservation. Use exact replay by transaction ID.
          }
          return receipt("recorded", spend.txid());
        } catch (const std::exception& e) {
          if (w.signer.get() == signer) {
            if (signer->needs_reopen()) {
              wallet_lock(w);
            } else if (signing_started) {
              if (const auto saved = signer->find_request(request)) {
                // A failed secondary write can already have renamed its file. Reload before further use.
                wallet_lock(w);
                return receipt("recorded", saved->dig);
              }
            }
          }
          throw JSONRPCError(RPC_WALLET_ERROR, e.what());
        }
      }};
}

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
