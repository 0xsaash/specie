// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bind a payment ID to the caller-authorized send parameters.
#include "wallet_request.hpp"
#include "wallet_rpc.hpp"
#include "specie/wallet/sha256.h"
#include <crypto/hex_base.h>
#include <rpc/protocol.h>
#include <rpc/request.h>

namespace specie::walletd {
using namespace specie::wallet;

void require_request_history(const WalletContext& w) {
  if (has_restore_history_gap(w))
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "PAYMENT_ID_HISTORY_INCOMPLETE: this restore can identify recorded payments, but a missing ID "
                       "may already have been used on the previous installation. Check the original payment records.");
}

static std::array<uint8_t, 32> hash_text(const std::string& value) {
  return sha256(reinterpret_cast<const uint8_t*>(value.data()), value.size());
}

std::array<uint8_t, 32> payment_id_hash(const UniValue& id) {
  if (!id.isStr() || id.get_str().empty() || id.get_str().size() > 128)
    throw JSONRPCError(RPC_INVALID_PARAMETER, "PAYMENT_ID_INVALID: supply an ID of 1 to 128 bytes");
  return hash_text(id.get_str());
}

std::optional<PaymentRequest> payment_request(const UniValue& params, const OwnerRoot& recipient) {
  if (params.size() <= 7 || params[7].isNull())
    return std::nullopt;
  const auto id = payment_id_hash(params[7]);
  UniValue terms(UniValue::VARR);
  terms.push_back(HexStr(recipient));
  terms.push_back(params[1].getInt<int64_t>());
  terms.push_back(params[2].isArray() && params[2].empty() ? NullUniValue : params[2]);
  terms.push_back(params[3]);
  terms.push_back(!params[4].isNull() && params[4].get_bool());
  terms.push_back(params[5]);
  terms.push_back(params[6]);
  return PaymentRequest{id, hash_text(terms.write())};
}

std::optional<UniValue> recorded_payment(const WalletContext& w, const PaymentRequest& request, const std::string& id) {
  if (!w.signer)
    throw JSONRPCError(RPC_WALLET_ERROR, "payment signing state is unavailable");
  const auto found = w.signer->find_request(request.id);
  if (!found)
    return std::nullopt;
  if (found->request->terms != request.terms)
    throw JSONRPCError(RPC_INVALID_PARAMETER, "PAYMENT_ID_CONFLICT: the ID was reserved for different send parameters");
  UniValue result(UniValue::VOBJ);
  result.pushKV("txid", HexStr(found->dig));
  result.pushKV("status", "recorded");
  result.pushKV("payment_id", id);
  result.pushKV("fee_units", int64_t(found->replay.fee_max));
  result.pushKV("inputs", int64_t(found->replay.inputs.size()));
  result.pushKV("outputs", int64_t(found->replay.outputs.size()));
  return result;
}
}
