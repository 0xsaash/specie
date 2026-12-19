// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bridge-lock request validation, preview, and submission.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <univalue.h>
#include "wallet_bridge_plan.hpp"
#include "wallet_spend.hpp"
#include "wallet_log.hpp"
#include <crypto/hex_base.h>
#include <algorithm>
#include <cctype>

namespace specie::walletd {
using namespace specie::wallet;

RPCMethod bridgelock() {
  return RPCMethod{
      "bridgelock",
      "BRIDGE_LOCK (tx version 2, spec v1.1): lock `a_lock` units and bind them to a destination chain\n"
      "via mint_commitment, then build + sign + broadcast (GATED). The locked value leaves this chain's\n"
      "spendable supply (a signed WIRE field — no burn output); the destination-chain mint is the bridge\n"
      "operator's job. Any remainder returns as ordinary floating change.\n",
      {{"a_lock",
        RPCArg::Type::NUM,
        RPCArg::Optional::NO,
        "units to lock (minimum " + std::to_string(MIN_LOCK_AMOUNT_UNITS) + ")"},
       {"chain_id", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "destination chain id Word (48-byte hex)"},
       {"mint_selector",
        RPCArg::Type::NUM,
        RPCArg::Optional::NO,
        "opaque destination mint-interface selector (< field prime P)"},
       {"dest", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "destination-chain address (48-byte hex)"},
       {"nonce",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "IGNORED — the nonce is DERIVED "
        "deterministically from the first input's seed (spec Bridge-out nonce); any value is discarded"},
       {"change_to", RPCArg::Type::STR, RPCArg::Optional::OMITTED, "change address (omit = own change root)"},
       {"allow_recovery_risk",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "explicitly arm a spend of a pre-restore, non-vault-cleared coin (withheld-signature race); default false = refuse"},
       {"preview",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "DRY-RUN: build + compute the mint_commitment/fee/change and RETURN them WITHOUT signing or "
        "broadcasting (for a review step before an irreversible lock). Nothing is recorded or frozen."},
       {"expected_mint_commitment",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "the mint_commitment the caller reviewed (from a preview). If set and the rebuilt lock's "
        "commitment differs, the lock is REFUSED (BRIDGE_PREVIEW_MISMATCH) — never lock against a "
        "commitment the user did not see."}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "txid", ""},
                    {RPCResult::Type::STR_HEX, "mint_commitment", "the destination-chain binding (signed)"},
                    {RPCResult::Type::NUM, "locked_units", "a_lock — the amount locked (left this chain's supply)"},
                    {RPCResult::Type::STR_HEX, "chain_id", "destination chain id"},
                    {RPCResult::Type::NUM, "fee_units", ""},
                    {RPCResult::Type::NUM, "inputs", ""},
                    {RPCResult::Type::NUM, "outputs", ""},
                    {RPCResult::Type::STR, "status", ""},
                }},
      RPCExamples{HelpExampleCli("bridgelock", "1000000 \"<chain96hex>\" 7 \"<dest96hex>\" \"<nonce96hex>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        auto parse_word = [](const std::string& h, const std::string& what) -> Hash {
          if (h.size() != 96)
            throw JSONRPCError(RPC_INVALID_PARAMETER, what + ": expected 48-byte hex (96 chars)");
          auto nib = [](char c) -> int {
            if (c >= '0' && c <= '9')
              return c - '0';
            if (c >= 'a' && c <= 'f')
              return c - 'a' + 10;
            if (c >= 'A' && c <= 'F')
              return c - 'A' + 10;
            return -1;
          };
          Hash word{};
          for (size_t i = 0; i < 48; i++) {
            int hi = nib(h[2 * i]), lo = nib(h[2 * i + 1]);
            if (hi < 0 || lo < 0)
              throw JSONRPCError(RPC_INVALID_PARAMETER, "malformed hex");
            word[i] = uint8_t((hi << 4) | lo);
          }
          if (!specie::wallet::canonical_word(word))
            throw JSONRPCError(RPC_INVALID_PARAMETER,
                               what + " is not a canonical Word: every little-endian 32-bit limb must be < 2130706433 "
                                      "(field prime P); the node would reject the signed lock as non-canonical");
          return word;
        };
        const int64_t amount = req.params[0].getInt<int64_t>();
        if (amount < MIN_LOCK_AMOUNT_UNITS)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "a_lock must be at least " + std::to_string(MIN_LOCK_AMOUNT_UNITS));
        BridgeLockRequest br;
        br.a_lock = uint64_t(amount);
        br.chain_id = parse_word(req.params[1].get_str(), "chain_id");
        const int64_t mint_selector_in = req.params[2].getInt<int64_t>();
        if (mint_selector_in < 0 || mint_selector_in >= WORD_FIELD_PRIME)
          throw JSONRPCError(RPC_INVALID_PARAMETER,
                             "mint_selector out of range (0..2130706432; must be < field prime P)");
        br.mint_selector = uint32_t(mint_selector_in);
        br.dest = parse_word(req.params[3].get_str(), "dest");
        const bool preview = req.params.size() > 7 && !req.params[7].isNull() && req.params[7].get_bool();
        std::string expected_mc;
        if (req.params.size() > 8 && !req.params[8].isNull()) {
          expected_mc = req.params[8].get_str();
          std::transform(expected_mc.begin(), expected_mc.end(), expected_mc.begin(), [](unsigned char c) {
            return char(std::tolower(c));
          });
        }
        const bool change_is_own = !(req.params.size() > 5 && !req.params[5].isNull());
        if (!change_is_own) {
          auto chg = decode_address(w.net, req.params[5].get_str());
          if (!chg)
            throw JSONRPCError(RPC_INVALID_PARAMETER, "INVALID_ADDRESS: change_to malformed");
          br.change_owner = *chg;
        } else {
          br.change_owner = w.km->peek_change().owner;
        }

        refresh_signing_replicas(w);
        const uint64_t tip = sync_logged(w);
        const auto plan = plan_bridge_lock(w, br, tip, change_is_own);
        const auto& tx = plan.tx;
        const std::string derived_mc = HexStr(plan.mint_commitment);
        if (preview) {
          UniValue p(UniValue::VOBJ);
          p.pushKV("preview", true);
          p.pushKV("mint_commitment", derived_mc);
          p.pushKV("locked_units", int64_t(tx.a_lock));
          p.pushKV("chain_id", HexStr(tx.chain_id));
          p.pushKV("mint_selector", int64_t(br.mint_selector));
          p.pushKV("fee_units", int64_t(tx.fee));
          p.pushKV("change_units", int64_t(tx.outputs.empty() ? 0 : tx.outputs.back().amount));
          p.pushKV("inputs", int64_t(tx.inputs.size()));
          p.pushKV("outputs", int64_t(tx.outputs.size()));
          p.pushKV("nonce", HexStr(tx.nonce));
          if (spends_withheld_risk(w, tx))
            p.pushKV("recovery_warning", RECOVERY_WARNING);
          return p;
        }
        if (!expected_mc.empty() && expected_mc != derived_mc)
          throw JSONRPCError(
              RPC_INVALID_PARAMETER,
              "BRIDGE_PREVIEW_MISMATCH: the lock's mint_commitment changed since review — re-review before locking");
        const auto prepared = PreparedSpend::sign(w,
                                                  tx,
                                                  SpendKind::BridgeLock,
                                                  tip,
                                                  armed_recovery_risk(req, 6),
                                                  change_is_own ? ChangeTarget::Wallet : ChangeTarget::Supplied);
        std::string status = "signed (no serializer wired)";
        try {
          if (prepared.broadcast()) {
            status = "broadcast to node";
            record_outbound(w, HexStr(prepared.txid()), uint64_t(amount), "bridge", "bridge lock");
          }
        } catch (const std::exception& e) {
          wlog(LogLevel::Info, "bridgelock", std::string("REJECTED: ") + e.what());
          throw JSONRPCError(RPC_TRANSACTION_REJECTED, std::string("broadcast rejected: ") + e.what());
        }
        wlog(LogLevel::Info,
             "bridgelock",
             "a_lock=" + std::to_string(amount) + "u chain=" + HexStr(br.chain_id).substr(0, 16) +
                 " mint_selector=" + std::to_string(br.mint_selector) +
                 " txid=" + HexStr(prepared.txid()).substr(0, 16) + "… [" + status + "]");
        UniValue r(UniValue::VOBJ);
        r.pushKV("txid", HexStr(prepared.txid()));
        r.pushKV("mint_commitment", derived_mc);
        r.pushKV("nonce", HexStr(tx.nonce));
        r.pushKV("nonce_leaf", int64_t(plan.nonce_leaf));
        r.pushKV("locked_units", int64_t(tx.a_lock));
        r.pushKV("chain_id", HexStr(tx.chain_id));
        r.pushKV("fee_units", int64_t(tx.fee));
        r.pushKV("inputs", int64_t(tx.inputs.size()));
        r.pushKV("outputs", int64_t(tx.outputs.size()));
        r.pushKV("wire_bytes", int64_t(prepared.wire_size()));
        r.pushKV("status", status);
        if (spends_withheld_risk(w, tx))
          r.pushKV("recovery_warning", RECOVERY_WARNING);
        return r;
      }};
}
}
