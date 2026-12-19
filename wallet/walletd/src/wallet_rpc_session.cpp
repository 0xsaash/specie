// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet session management, rescans, and watch-only exports.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <univalue.h>
#include "real_chain_client.hpp"
#include "seed_boot_policy.hpp"
#include "wallet_invoice.hpp"
#include "wallet_log.hpp"
#include "specie/wallet/keychain_manifest.h"
#include <crypto/hex_base.h>

namespace specie::walletd {
using namespace specie::wallet;

static UniValue rescan_result(const WalletContext& w, const RecoveryResult& rr) {
  auto hi = [&](uint32_t change) -> int64_t {
    auto it = rr.highest_index.find({w.account, change});
    return it == rr.highest_index.end() ? -1 : int64_t(it->second);
  };
  UniValue r(UniValue::VOBJ);
  r.pushKV("spendable_coins", int64_t(rr.spendable.size()));
  r.pushKV("balance_units", int64_t(rr.balance));
  r.pushKV("balance", units_to_coins(rr.balance));
  r.pushKV("immature_units", int64_t(rr.immature));
  r.pushKV("highest_receive_index", hi(0));
  r.pushKV("highest_change_index", hi(1));
  r.pushKV("tip", int64_t(w.highwater.last_scanned_height));
  r.pushKV("recovered_marker", int64_t(w.recovered_height));
  size_t recovery_leaves = 0;
  for (const auto& entry : rr.observed_recovery_leaves)
    recovery_leaves += entry.second.count();
  r.pushKV("observed_recovery_leaves", uint64_t(recovery_leaves));
  r.pushKV("quarantined_coins", int64_t(rr.quarantined.size()));
  return r;
}

RPCMethod walletunlock() {
  return RPCMethod{
      "walletunlock",
      "Decrypt the at-rest seed with the passphrase and unlock signing.\n",
      {{"passphrase", RPCArg::Type::STR, RPCArg::Optional::NO, "the wallet passphrase"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::BOOL, "unlocked", ""}, {RPCResult::Type::STR, "address", "active address"}}},
      RPCExamples{HelpExampleCli("walletunlock", "\"<passphrase>\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        if (w.km)
          throw JSONRPCError(RPC_WALLET_ALREADY_UNLOCKED, "wallet already unlocked");
        throw_if_passphrase_cooldown(w);
        std::string err;
        if (!wallet_unlock(w, req.params[0].get_str(), err)) {
          if (specie::walletd::unlock_failure_is_demo_refusal(err) || err.starts_with("SEED_NETWORK_MISMATCH:") ||
              err.starts_with("DEVICE_ENROLMENT_REQUIRED:") || err.starts_with("HANDOFF_SOURCE_RETIRED:") ||
              err.starts_with("SIGNER_BUSY:"))
            throw JSONRPCError(RPC_WALLET_ERROR, err);
          note_passphrase_miss(w);
          throw JSONRPCError(RPC_WALLET_PASSPHRASE_INCORRECT, err);
        }
        note_passphrase_ok(w);
        wlog(LogLevel::Info, "unlock", "wallet unlocked");
        UniValue r(UniValue::VOBJ);
        r.pushKV("unlocked", true);
        r.pushKV("address", encode_address(w.net, w.km->active_root()));
        return r;
      }};
}

RPCMethod walletlock() {
  return RPCMethod{"walletlock",
                   "Drop in-memory key material; signing requires walletunlock again.\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ, "", "", {{RPCResult::Type::BOOL, "locked", ""}}},
                   RPCExamples{HelpExampleCli("walletlock", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     NodeIoAbortScope abort_scope;
                     RpcTrace _rpct{req};
                     abort_scope.disarm();
                     auto& w = EnsureWalletContext(req.context);
                     wallet_lock(w);
                     wlog(LogLevel::Info, "lock", "wallet locked (key material dropped)");
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("locked", true);
                     return r;
                   }};
}

RPCMethod walletreconcile() {
  return RPCMethod{
      "walletreconcile",
      "No-op (the per-address leaf cursor is durable and reloads at unlock; a restored wallet reconciles via rescan(restore=true) + the recovery cool-down).\n\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::BOOL,
                  "stateless",
                  "always true — the leaf cursor is durable, so restart needs no reconcile"},
                 {RPCResult::Type::BOOL, "jumped", "always false — the cursor is never moved by this RPC"}}},
      RPCExamples{HelpExampleCli("walletreconcile", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        UniValue r(UniValue::VOBJ);
        r.pushKV("stateless", true);
        r.pushKV("jumped", false);
        return r;
      }};
}

RPCMethod noteactivity() {
  return RPCMethod{
      "noteactivity",
      "Report user presence for the idle auto-lock (--idle-lock). The idle clock otherwise moves only when\n"
      "the keys are used or the wallet is unlocked; background status polls never extend the session.\n"
      "A no-op while locked (it never unlocks).\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {{RPCResult::Type::BOOL, "locked", ""}, {RPCResult::Type::BOOL, "extended", "the idle clock was reset"}}},
      RPCExamples{HelpExampleCli("noteactivity", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        const bool unlocked = w.km != nullptr;
        if (unlocked)
          note_wallet_activity();
        UniValue r(UniValue::VOBJ);
        r.pushKV("locked", !unlocked);
        r.pushKV("extended", unlocked);
        return r;
      }};
}

RPCMethod rescan() {
  return RPCMethod{
      "rescan",
      "Seed-only recovery: scan the whole chain and rediscover this account's coins on BOTH\n"
      "HD branches (receive + change) up to the gap limit, record + watch them. Use after\n"
      "restoring from a recovery phrase. Requires an unlocked seed wallet.\n",
      {{"restore",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "true completes phrase recovery by verifying one-time-key cursors through a synced tip.\n"
        "A routine rescan leaves any pending recovery open."}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "spendable_coins", "unspent, mature coins rediscovered"},
                    {RPCResult::Type::NUM, "balance_units", "their total value, in units"},
                    {RPCResult::Type::NUM, "immature_units", "maturing coinbase value rediscovered"},
                    {RPCResult::Type::NUM,
                     "observed_recovery_leaves",
                     "distinct recovery-band leaves this scan found on owned addresses, including mempool spends; "
                     "zero does not establish first recovery"},
                    {RPCResult::Type::NUM, "highest_receive_index", "highest touched receive (change=0) index, or -1"},
                    {RPCResult::Type::NUM, "highest_change_index", "highest touched change (change=1) index, or -1"},
                    {RPCResult::Type::NUM, "tip", "tip height scanned to"},
                }},
      RPCExamples{HelpExampleCli("rescan", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        if (!w.km)
          throw JSONRPCError(RPC_WALLET_ERROR, "rescan requires an unlocked seed wallet (watch-only cannot derive)");
        const bool is_restore = !req.params.empty() && !req.params[0].isNull() && req.params[0].get_bool();
        return rescan_result(w, scan_wallet(w, is_restore));
      }};
}

RPCMethod exportwatchonly() {
  return RPCMethod{"exportwatchonly",
                   "Export the public keychain manifest (watch-only / backup metadata; no secret).\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR, "network", ""},
                                 {RPCResult::Type::NUM, "account", ""},
                                 {RPCResult::Type::NUM, "active_index", ""},
                                 {RPCResult::Type::NUM, "range_lo", ""},
                                 {RPCResult::Type::NUM, "range_hi", ""},
                                 {RPCResult::Type::ARR,
                                  "roots",
                                  "",
                                  {{RPCResult::Type::OBJ,
                                    "",
                                    "",
                                    {{RPCResult::Type::NUM, "change", "0 for receive, 1 for change"},
                                     {RPCResult::Type::NUM, "index", ""},
                                     {RPCResult::Type::STR_HEX, "owner", ""}}}}},
                                 {RPCResult::Type::STR_HEX, "manifest_hex", "the serialized, checksummed manifest"},
                             }},
                   RPCExamples{HelpExampleCli("exportwatchonly", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_keys(w);
                     const KeychainManifest m = w.km->export_manifest(w.net);
                     const std::vector<uint8_t> bytes = serialize_manifest(m);
                     UniValue roots(UniValue::VARR);
                     for (const auto& rt : m.roots) {
                       UniValue o(UniValue::VOBJ);
                       o.pushKV("change", int64_t(rt.change));
                       o.pushKV("index", int64_t(rt.index));
                       o.pushKV("owner", HexStr(rt.owner));
                       roots.push_back(o);
                     }
                     UniValue r(UniValue::VOBJ);
                     r.pushKV("network", std::string(hrp_for(w.net)));
                     r.pushKV("account", int64_t(m.account));
                     r.pushKV("active_index", int64_t(m.active_index));
                     r.pushKV("range_lo", int64_t(m.range_lo));
                     r.pushKV("range_hi", int64_t(m.range_hi));
                     r.pushKV("roots", roots);
                     r.pushKV("manifest_hex", HexStr(bytes));
                     return r;
                   }};
}
}
