// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Payment fee estimates, transaction previews, and send RPCs.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_server.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <univalue.h>
#include "wallet_invoice.hpp"
#include "wallet_log.hpp"
#include "wallet_payment_plan.hpp"
#include "wallet_spend.hpp"
#include "wallet_request.hpp"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/specie_wallet.h"
#include "specie/wallet/abi.h"
#include <crypto/hex_base.h>
#include <util/strencodings.h>

namespace specie::walletd {
using namespace specie::wallet;

struct InvoiceOpening {
  Salt salt;
  Hash commitment;
};

static std::optional<InvoiceOpening> parse_invoice_salt(const UniValue& p,
                                                        const OwnerRoot& recipient,
                                                        uint64_t amount) {
  if (p.isNull())
    return std::nullopt;
  if (!p.isStr())
    throw JSONRPCError(RPC_INVALID_PARAMETER, "INVOICE_SALT_INVALID: salt must be 96 hex chars");
  InvoiceOpening o{};
  o.salt = decode_invoice_salt(p.get_str());
  if (specie_commit(amount, recipient.data(), o.salt.data(), o.commitment.data()) != SPECIE_SIG_VALID)
    throw JSONRPCError(
        RPC_INVALID_PARAMETER,
        "INVOICE_SALT_INVALID: the salt does not commit for this amount and address (not a field encoding?)");
  return o;
}

static UniValue tx_preview(WalletContext& w, const Tx& tx, uint64_t requested_amount, uint64_t base_fee) {
  UniValue ins(UniValue::VARR);
  std::string raw;
  for (const auto& in : tx.inputs) {
    UniValue o(UniValue::VOBJ);
    o.pushKV("coinId", coin_selector(*w.tracker, in.coin));
    o.pushKV("value", std::to_string(in.coin.amount));
    ins.push_back(o);
    raw += HexStr(in.coin.commitment);
  }
  UniValue outs(UniValue::VARR);
  for (size_t i = 0; i < tx.outputs.size(); ++i) {
    const auto& o = tx.outputs[i];
    UniValue u(UniValue::VOBJ);
    u.pushKV("address", encode_address(w.net, o.owner));
    u.pushKV("amount", std::to_string(o.amount));
    u.pushKV("kind", i == 0 ? "payment" : "change");
    outs.push_back(u);
    raw += HexStr(o.owner) + HexStr(o.salt);
  }
  const uint64_t change = tx.outputs.size() > 1 ? tx.outputs[1].amount : 0;
  UniValue warnings(UniValue::VARR);
  if (tx.fee > base_fee)
    warnings.push_back("DUST_CHANGE");
  if (tx.inputs.size() >= 3)
    warnings.push_back("MANY_INPUTS");
  if (spends_withheld_risk(w, tx))
    warnings.push_back("RECOVERY_RISK");

  UniValue r(UniValue::VOBJ);
  r.pushKV("inputs", ins);
  r.pushKV("outputs", outs);
  r.pushKV("selectedTotal", std::to_string(tx.input_sum()));
  r.pushKV("amount", std::to_string(requested_amount));
  r.pushKV("fee", std::to_string(tx.fee));
  r.pushKV("change", std::to_string(change));
  r.pushKV("vsize", int64_t(vsize_for(tx.inputs.size(), tx.outputs.size())));
  r.pushKV("txidPreview", w.digest ? HexStr(preview_pin_digest(w, tx)) : std::string(96, '0'));
  r.pushKV("expiry_height", int64_t(tx.expiry_height));
  r.pushKV("expiry_window_blocks", int64_t(EXPIRY_DELTA_BLOCKS));
  r.pushKV("rawHex", raw);
  r.pushKV("warnings", warnings);
  if (spends_withheld_risk(w, tx))
    r.pushKV("recovery_warning", RECOVERY_WARNING);
  return r;
}

RPCMethod estimatefee() {
  return RPCMethod{"estimatefee",
                   "Size-based fee estimate (UNGATED, pure).\n",
                   {{"inputCount", RPCArg::Type::NUM, RPCArg::Optional::NO, "number of inputs"},
                    {"outputCount", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "outputs (default 2)"},
                    {"feeRate", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "units/vbyte (default 1)"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::NUM, "vsize", ""},
                                 {RPCResult::Type::NUM, "feeRate", ""},
                                 {RPCResult::Type::STR, "fee", "units as string"},
                             }},
                   RPCExamples{HelpExampleCli("estimatefee", "2 2")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto count = [&](const UniValue& p, const char* nm, uint64_t dflt) -> uint64_t {
                       if (p.isNull())
                         return dflt;
                       const int64_t v = p.getInt<int64_t>();
                       if (v < 0 || v > 10'000'000)
                         throw JSONRPCError(
                             RPC_INVALID_PARAMETER,
                             std::string(nm) + " out of range (0..10000000) — refusing to overflow the fee arithmetic");
                       return uint64_t(v);
                     };
                     const uint64_t in = count(req.params[0], "inputCount", 0);
                     const uint64_t out = count(req.params[1], "outputCount", 2);
                     const uint64_t rate = count(req.params[2], "feeRate", FEE_RATE_DEFAULT);
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("vsize", int64_t(vsize_for(in, out)));
                     r.pushKV("feeRate", int64_t(rate));
                     r.pushKV("fee", std::to_string(fee_for(in, out, rate)));
                     return r;
                   }};
}

RPCMethod buildtx() {
  return RPCMethod{
      "buildtx",
      "Build a full tx preview WITHOUT signing/broadcasting (UNGATED).\n",
      {{"address", RPCArg::Type::STR, RPCArg::Optional::NO, "recipient bech32m address"},
       {"amount", RPCArg::Type::NUM, RPCArg::Optional::NO, "amount in units"},
       {"coins",
        RPCArg::Type::ARR,
        RPCArg::Optional::OMITTED,
        "coinIds to spend (omit = auto-select)",
        {{"coinId", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "coin selector or commitment hex"}}},
       {"fee", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "exact fee in units (omit = sized)"},
       {"salt",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "the invoice's salt (from decodeinvoice) — the payment output then commits to the invoice's commitment"}},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {{RPCResult::Type::STR, "txidPreview", ""},
           {RPCResult::Type::NUM,
            "expiry_height",
            "the expiry the daemon will bind (tip + expiry_window_blocks at preview; confirm re-plans against the then-current tip)"},
           {RPCResult::Type::NUM,
            "expiry_window_blocks",
            "the validity window (EXPIRY_DELTA): the stable fact the review shows"},
           {RPCResult::Type::STR_HEX,
            "invoice_commitment",
            "present iff a salt was supplied: the commitment the payment output opens"}}},
      RPCExamples{HelpExampleCli("buildtx", "\"rspc1...\" 1000000")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        auto owner = decode_address(w.net, req.params[0].get_str());
        if (!owner)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "INVALID_ADDRESS: recipient malformed");
        const uint64_t tip = sync_logged(w);
        const UniValue& coinsP = req.params.size() > 2 ? req.params[2] : NullUniValue;
        const uint64_t base_fee =
            (!coinsP.isNull() && coinsP.isArray() && coinsP.size() > 0) ? fee_for(coinsP.size(), 2) : fee_for(1, 2);
        const auto inv = parse_invoice_salt(req.params.size() > 4 ? req.params[4] : NullUniValue,
                                            *owner,
                                            uint64_t(payment_units(req.params[1])));
        if (inv)
          guard_duplicate_invoice(w, inv->commitment);
        Tx tx = plan_tx(w, req.params, tip, *owner, inv ? std::optional<Salt>(inv->salt) : std::nullopt);
        UniValue r = tx_preview(w, tx, uint64_t(payment_units(req.params[1])), base_fee);
        if (inv)
          r.pushKV("invoice_commitment", HexStr(inv->commitment));
        return r;
      }};
}

RPCMethod send() {
  return RPCMethod{
      "send",
      "Build + sign + broadcast a payment. Optional coins[]/fee = coin control (GATED).\n",
      {{"address", RPCArg::Type::STR, RPCArg::Optional::NO, "recipient bech32m address"},
       {"amount", RPCArg::Type::NUM, RPCArg::Optional::NO, "amount in units"},
       {"coins",
        RPCArg::Type::ARR,
        RPCArg::Optional::OMITTED,
        "coinIds to spend (omit = auto-select)",
        {{"coinId", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "coin selector or commitment hex"}}},
       {"fee", RPCArg::Type::NUM, RPCArg::Optional::OMITTED, "exact fee in units (omit = sized)"},
       {"allow_recovery_risk",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "explicitly arm a spend of a pre-restore, non-vault-cleared coin (withheld-signature race); default false = refuse"},
       {"expected_txid",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "the txidPreview from the buildtx the user reviewed. If set, the daemon refuses "
        "(TX_PREVIEW_MISMATCH) when re-planning against current state yields a different tx — so it never "
        "signs different inputs / consumes different one-time leaves than were reviewed."},
       {"salt",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "the invoice's salt, exactly as passed to buildtx (the pin covers it)"},
       {"payment_id",
        RPCArg::Type::STR,
        RPCArg::Optional::OMITTED,
        "caller-supplied ID (1 to 128 bytes) for a single signer. Retry the same arguments to retrieve its txid."}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "txid", ""},
                    {RPCResult::Type::STR_HEX, "invoice_commitment", "present iff a salt was supplied"},
                    {RPCResult::Type::NUM, "fee_units", ""},
                    {RPCResult::Type::NUM, "inputs", ""},
                    {RPCResult::Type::NUM, "outputs", ""},
                    {RPCResult::Type::STR, "payment_id", true, "caller ID for an identified payment"},
                    {RPCResult::Type::NUM, "signatures", true, "signatures produced on the initial send"},
                    {RPCResult::Type::STR, "status", ""},
                }},
      RPCExamples{HelpExampleCli("send", "\"rspc1...\" 1000000")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        const bool delegated = req.authUser == delegated_user;
        if (delegated)
          require_unlocked(w);
        else
          require_keys(w);
        auto owner = decode_address(w.net, req.params[0].get_str());
        if (!owner)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "INVALID_ADDRESS: recipient malformed");
        const int64_t amount = payment_units(req.params[1]);
        if (amount < FLOOR_UNITS)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "amount below FLOOR");
        const auto inv = parse_invoice_salt(req.params[6], *owner, uint64_t(amount));
        const auto invoice = inv ? std::optional<Hash>(inv->commitment) : std::nullopt;
        const auto request = payment_request(req.params, *owner);
        if (delegated && (!w.delegated_limits || !request || armed_recovery_risk(req, 4) || !w.signer ||
                          w.signer->recovery_destination()))
          throw JSONRPCError(
              RPC_WALLET_ERROR,
              "DELEGATED_PAYMENT_REQUIRED: supply a payment ID on an ordinary signing wallet without a recovery override");
        if (request) {
          if (auto existing = recorded_payment(w, *request, req.params, *owner, invoice))
            return *existing;
        }
        refresh_signing_replicas(w);
        if (request) {
          if (auto existing = recorded_payment(w, *request, req.params, *owner, invoice))
            return *existing;
          require_request_history(w);
        }
        const uint64_t tip = sync_logged(w);
        if (request && !single_device_topology(w, tip))
          throw JSONRPCError(RPC_WALLET_ERROR,
                             "PAYMENT_ID_REQUIRES_SINGLE_SIGNER: a new payment ID requires one active signer");
        if (inv)
          guard_duplicate_invoice(w, inv->commitment);
        Tx tx = plan_tx(w, req.params, tip, *owner, inv ? std::optional<Salt>(inv->salt) : std::nullopt);
        if (req.params.size() > 5 && !req.params[5].isNull()) {
          const std::string expected = ToLower(req.params[5].get_str());
          const std::string got = w.digest ? HexStr(preview_pin_digest(w, tx)) : std::string();
          if (got != expected)
            throw JSONRPCError(
                RPC_WALLET_ERROR,
                "TX_PREVIEW_MISMATCH: the wallet or chain state changed since you reviewed this payment, "
                "so the transaction the daemon would sign no longer matches the preview (different inputs, "
                "change, or signing leaf). Nothing was signed — review the payment again.");
        }
        const auto spend = PreparedSpend::sign(w,
                                               tx,
                                               SpendKind::Payment,
                                               tip,
                                               armed_recovery_risk(req, 4),
                                               ChangeTarget::Wallet,
                                               request,
                                               delegated ? w.delegated_limits : std::nullopt);
        w.last_built_tx = tx;
        std::string status = "signed (no serializer wired)";
        try {
          if (spend.broadcast()) {
            status = "broadcast to node";
            record_outbound(w,
                            HexStr(spend.txid()),
                            uint64_t(amount),
                            "send",
                            req.params[0].get_str(),
                            HexStr(tx.outputs[0].owner),
                            HexStr(tx.outputs[0].salt));
          }
        } catch (const std::exception& e) {
          wlog(LogLevel::Info,
               "send",
               "REJECTED amount=" + std::to_string(amount) + "u to " + req.params[0].get_str().substr(0, 18) +
                   "…: " + e.what());
          throw JSONRPCError(RPC_TRANSACTION_REJECTED, std::string("broadcast rejected: ") + e.what());
        }
        wlog(LogLevel::Info,
             "send",
             "amount=" + std::to_string(amount) + "u to " + req.params[0].get_str().substr(0, 18) +
                 "… txid=" + HexStr(spend.txid()).substr(0, 16) + "… in/out=" + std::to_string(tx.inputs.size()) + "/" +
                 std::to_string(tx.outputs.size()) + " fee=" + std::to_string(tx.fee) + "u [" + status + "]");
        UniValue r(UniValue::VOBJ);
        r.pushKV("txid", HexStr(spend.txid()));
        if (request)
          r.pushKV("payment_id", req.params[7].get_str());
        if (inv)
          r.pushKV("invoice_commitment", HexStr(inv->commitment));
        r.pushKV("fee_units", int64_t(tx.fee));
        r.pushKV("inputs", int64_t(tx.inputs.size()));
        r.pushKV("outputs", int64_t(tx.outputs.size()));
        r.pushKV("signatures", int64_t(spend.signature_count()));
        r.pushKV("wire_bytes", int64_t(spend.wire_size()));
        r.pushKV("status", status);
        if (spends_withheld_risk(w, tx))
          r.pushKV("recovery_warning", RECOVERY_WARNING);
        return r;
      }};
}

RPCMethod bumpfee() {
  return RPCMethod{"bumpfee",
                   "DISABLED — unsupported for one-time signatures. RBF re-signs the SAME inputs over a new\n"
                   "dig(tx); a one-time WOTS+ key signed twice is recoverable, so bumping a fee would disclose the\n"
                   "key and let the funds be stolen (spec rule wr:rbf). There is also no CPFP: the node's mempool is\n"
                   "non-chaining (membership consults ONLY the confirmed state, never the pool), so a child can't\n"
                   "spend an unconfirmed parent output. To unstick a payment, re-broadcast it unchanged with\n"
                   "`rebroadcast` (safe replay, no re-sign); a tx never gets underpriced into limbo under the\n"
                   "protocol fee policy.\n",
                   {{"txid", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "(ignored)"},
                    {"new_fee", RPCArg::Type::NUM, RPCArg::Optional::NO, "(ignored)"}},
                   RPCResult{RPCResult::Type::OBJ, "", "", {{RPCResult::Type::STR, "error", ""}}},
                   RPCExamples{HelpExampleCli("bumpfee", "\"<txid>\" 100")},
                   [](const RPCMethod&, const JSONRPCRequest&) -> UniValue {
                     throw JSONRPCError(
                         RPC_METHOD_NOT_FOUND,
                         "bumpfee is disabled: RBF would re-sign one-time WOTS+ keys (key disclosure / theft), and "
                         "CPFP is unsupported (the node's mempool is non-chaining). To unstick a payment, re-broadcast "
                         "it unchanged with `rebroadcast` — safe replay, no re-signing.");
                   }};
}
}
