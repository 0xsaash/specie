// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "handoff_activation.hpp"
#include "handoff_request.hpp"
#include "specie/wallet/at_rest.h"
#include <crypto/hex_base.h>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/util.h>

namespace specie::walletd {
using namespace specie::wallet;
namespace {
Bip39Seed authenticate_transfer(WalletContext& w, const std::string& passphrase, bool receiver) {
  throw_if_passphrase_cooldown(w);
  auto blob = at_rest_read(w.seed_path, passphrase);
  if (!blob) {
    note_passphrase_miss(w);
    throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT, "cannot authenticate the sealed wallet");
  }
  ScopeWipe wipe_blob(*blob);
  note_passphrase_ok(w);
  if (!blob->empty() && (blob->front() == 'H' || (!receiver && blob->front() == 'R')))
    blob->front() = 'M';
  else if (receiver)
    throw JSONRPCError(RPC_WALLET_ERROR, "HANDOFF_DESTINATION_MISMATCH: expected a sealed handoff receiver");
  auto seed = seed_from_blob(*blob, nullptr);
  if (!seed)
    throw JSONRPCError(RPC_WALLET_ERROR, "cannot read the sealed wallet seed");
  ScopeWipe wipe_seed(*seed);
  return *seed;
}
}

RPCMethod retirehandoff() {
  return RPCMethod{
      "retirehandoff",
      "Permanently retire this signing installation for the reviewed receiver and snapshot. "
      "Following retirement, repeat the same request to redeliver the package.",
      {{"passphrase", RPCArg::Type::STR, RPCArg::Optional::NO, "operator re-authentication"},
       {"destination_id", RPCArg::Type::STR, RPCArg::Optional::NO, "confirmed receiver"},
       {"receiver_request", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "prepared receiver request"},
       {"transfer_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "reviewed snapshot ID"}},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {{RPCResult::Type::STR, "source_id", "retired signer"},
           {RPCResult::Type::STR, "destination_id", "selected receiver"},
           {RPCResult::Type::STR_HEX, "transfer_id", "pinned snapshot ID"},
           {RPCResult::Type::STR_HEX, "blob_hex", "encrypted snapshot"},
           {RPCResult::Type::STR_HEX, "authority_hex", "activation authority for this destination and snapshot"}}},
      RPCExamples{""},
      [](const RPCMethod&, const JSONRPCRequest& req) {
        RpcTrace trace{req};
        auto& w = EnsureWalletContext(req.context);
        auto seed = authenticate_transfer(w, req.params[0].get_str(), false);
        ScopeWipe wipe(seed);
        const auto dest = req.params[1].get_str(), request = req.params[2].get_str(), id = req.params[3].get_str();
        try {
          if (!valid_destination_id(dest) || make_handoff_request(seed, w.net, w.account, dest) != request)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "HANDOFF_DESTINATION_INVALID: receiver request differs");
          const auto saved =
              w.km ? retire_handoff(w, seed, dest, request, id) : redeliver_retired_handoff(w, seed, dest, id);
          UniValue out(UniValue::VOBJ);
          out.pushKV("source_id", saved.source);
          out.pushKV("destination_id", saved.destination);
          out.pushKV("transfer_id", saved.transfer.id);
          out.pushKV("blob_hex", HexStr(saved.transfer.bytes));
          out.pushKV("authority_hex", HexStr(saved.authority));
          return out;
        } catch (const std::exception& e) {
          throw JSONRPCError(RPC_WALLET_ERROR, e.what());
        }
      }};
}

RPCMethod activatehandoff() {
  return RPCMethod{
      "activatehandoff",
      "Install the retired source snapshot at its prepared destination. An exact redelivery preserves newer state. "
      "After activation, use walletunlock to open the signer.",
      {{"passphrase", RPCArg::Type::STR, RPCArg::Optional::NO, "receiver re-authentication"},
       {"handoff",
        RPCArg::Type::OBJ,
        RPCArg::Optional::NO,
        "retirehandoff result",
        {{"source_id", RPCArg::Type::STR, RPCArg::Optional::NO, "retired source"},
         {"destination_id", RPCArg::Type::STR, RPCArg::Optional::NO, "selected receiver"},
         {"transfer_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "reviewed transfer"},
         {"blob_hex", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "encrypted snapshot"},
         {"authority_hex", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "retirement authority"}}}},
      RPCResult{RPCResult::Type::OBJ, "", "", {{RPCResult::Type::STR, "status", "activated or already_active"}}},
      RPCExamples{""},
      [](const RPCMethod&, const JSONRPCRequest& req) {
        RpcTrace trace{req};
        auto& w = EnsureWalletContext(req.context);
        auto seed = authenticate_transfer(w, req.params[0].get_str(), true);
        ScopeWipe wipe(seed);
        const auto& h = req.params[1];
        const RetiredHandoff delivery{h["source_id"].get_str(),
                                      h["destination_id"].get_str(),
                                      {h["transfer_id"].get_str(), ParseHexV(h["blob_hex"], "blob_hex")},
                                      ParseHexV(h["authority_hex"], "authority_hex")};
        try {
          UniValue out(UniValue::VOBJ);
          out.pushKV("status", activate_handoff(w, seed, delivery) ? "activated" : "already_active");
          return out;
        } catch (const std::exception& e) {
          throw JSONRPCError(RPC_WALLET_ERROR, e.what());
        }
      }};
}
}
