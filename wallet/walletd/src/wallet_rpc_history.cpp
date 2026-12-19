// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet transaction history, receipts, pending wires, and exact replay RPCs.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include "wallet_request.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <univalue.h>
#include "wallet_replay.hpp"
#include "node_tx.hpp"
#include "specie/wallet/specie_wallet.h"
#include "specie/wallet/abi.h"
#include <crypto/hex_base.h>
#include <algorithm>

namespace specie::walletd {
using namespace specie::wallet;

RPCMethod gethistory() {
  return RPCMethod{
      "gethistory",
      "Wallet history: outbound sends/bridge-outs (direction 'out', from the local\n"
      "ledger recorded at broadcast) followed by received coins (direction 'in', re-derived\n"
      "from the chain). Newest first within each group.\n",
      {},
      RPCResult{
          RPCResult::Type::ARR,
          "",
          "",
          {{RPCResult::Type::OBJ,
            "",
            "",
            {
                {RPCResult::Type::STR_HEX, "txid", ""},
                {RPCResult::Type::STR, "direction", "'in' | 'out'"},
                {RPCResult::Type::NUM, "amount_units", ""},
                {RPCResult::Type::NUM, "height", ""},
                {RPCResult::Type::NUM, "time", "0 (block time not tracked)"},
                {RPCResult::Type::STR, "counterparty", "'' (not tracked on a memo-less chain)"},
                {RPCResult::Type::STR,
                 "status",
                 "out: recorded | pending | dropped | confirming | settled | expired | replaced | unknown; in: maturing | confirming | settled"},
                {RPCResult::Type::STR, "kind", true, "out only: 'send' | 'bridge'"},
                {RPCResult::Type::NUM, "depth", true, "blocks since inclusion (confirming/settled/in)"},
                {RPCResult::Type::NUM, "expiry_height", true, "out only: the signed tx's expiry height"},
                {RPCResult::Type::NUM,
                 "release_height",
                 true,
                 "out, expired only: the scanned height at which the frozen inputs are released"},
                {RPCResult::Type::BOOL,
                 "in_mempool",
                 true,
                 "out, pending/dropped: whether the node holds the tx (absent if the node could not be asked)"},
                {RPCResult::Type::BOOL, "resendable", true, "out only: `rebroadcast` can re-emit it byte-identically"},
            }}}},
      RPCExamples{HelpExampleCli("gethistory", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        const uint64_t tip = sync_logged(w);
        const auto mem = w.chain ? mempool_ids(*w.chain) : std::nullopt;
        const auto statuses = outbound_payment_statuses(w, tip, mem);
        UniValue arr(UniValue::VARR);
        std::vector<OutboundTx> ob = w.outbound;
        std::sort(ob.begin(), ob.end(), [](const OutboundTx& a, const OutboundTx& b) { return a.time > b.time; });
        for (const auto& e : ob) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("txid", e.txid);
          o.pushKV("direction", "out");
          o.pushKV("kind", e.kind);
          o.pushKV("amount_units", int64_t(e.amount));
          auto st = statuses.find(e.txid);
          const PaymentStatus ps = st == statuses.end() ? PaymentStatus{"unknown"} : st->second;
          o.pushKV("height", int64_t(ps.height));
          o.pushKV("time", int64_t(e.time));
          o.pushKV("counterparty", e.counterparty);
          o.pushKV("status", ps.status);
          if (ps.height)
            o.pushKV("depth", int64_t(ps.depth));
          if (ps.expiry_height)
            o.pushKV("expiry_height", int64_t(ps.expiry_height));
          if (ps.release_height)
            o.pushKV("release_height", int64_t(ps.release_height));
          if (ps.in_mempool >= 0)
            o.pushKV("in_mempool", ps.in_mempool == 1);
          o.pushKV("resendable", ps.resendable);
          arr.push_back(o);
        }
        std::vector<Coin> coins = w.tracker->coins();
        std::sort(coins.begin(), coins.end(), [](const Coin& a, const Coin& b) { return a.height > b.height; });
        for (const auto& c : coins) {
          UniValue o(UniValue::VOBJ);
          o.pushKV("txid", HexStr(c.txid));
          o.pushKV("direction", "in");
          if (const uint32_t d = w.tracker->duplicate_sightings(c.commitment))
            o.pushKV("duplicate_payments", int64_t(d));
          o.pushKV("amount_units", int64_t(c.amount));
          o.pushKV("height", int64_t(c.height));
          o.pushKV("time", int64_t(0));
          o.pushKV("counterparty", "");
          const uint64_t depth = tip >= c.height ? tip - c.height : 0;
          o.pushKV("depth", int64_t(depth));
          o.pushKV("status",
                   c.coinbase && depth < g_coinbase_maturity ? "maturing"
                   : depth < CONFIRM_DEPTH_D                 ? "confirming"
                                                             : "settled");
          arr.push_back(o);
        }
        return arr;
      }};
}

RPCMethod getpaymentstatus() {
  return RPCMethod{
      "getpaymentstatus",
      "Look up a caller-supplied payment ID in the unlocked wallet. A recorded reservation survives a lost reply. "
      "Unobserved means the current chain and mempool do not show the transaction. Neither result authorizes a new payment.",
      {{"payment_id", RPCArg::Type::STR, RPCArg::Optional::NO, "the ID originally supplied to send"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "payment_id", "the supplied ID"},
                 {RPCResult::Type::STR_HEX, "txid", "the reserved transaction"},
                 {RPCResult::Type::STR,
                  "status",
                  "recorded | unobserved | pending | confirming | settled | expired | replaced"},
                 {RPCResult::Type::NUM, "height", true, "active-chain inclusion height"},
                 {RPCResult::Type::NUM, "depth", true, "blocks since inclusion"},
                 {RPCResult::Type::NUM, "expiry_height", true, "last eligible inclusion height"}}},
      RPCExamples{HelpExampleCli("getpaymentstatus", "\"invoice-42\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace trace{req};
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        const auto id = payment_id_hash(req.params[0]);
        if (!w.signer)
          throw JSONRPCError(RPC_WALLET_ERROR, "payment signing state is unavailable");
        const auto binding = w.signer->find_request(id);
        if (!binding) {
          require_request_history(w);
          throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "PAYMENT_ID_UNKNOWN: no local reservation for this ID");
        }
        const auto ps = observe_payment(w, *binding);
        UniValue result(UniValue::VOBJ);
        result.pushKV("payment_id", req.params[0].get_str());
        result.pushKV("txid", HexStr(binding->dig));
        result.pushKV("status", ps.status);
        if (ps.height) {
          result.pushKV("height", int64_t(ps.height));
          result.pushKV("depth", int64_t(ps.depth));
        }
        if (ps.expiry_height)
          result.pushKV("expiry_height", int64_t(ps.expiry_height));
        return result;
      }};
}

RPCMethod getreceipt() {
  return RPCMethod{"getreceipt",
                   "Exportable receipt (full opening) for a tx by txid. For an OUTBOUND send/bridge this is the\n"
                   "PAYMENT output's opening (owner + salt + amount) — hand it to the recipient so they can find and\n"
                   "redeem their coin on this commitment chain. For a received coin, its own opening.\n",
                   {{"txid", RPCArg::Type::STR_HEX, RPCArg::Optional::NO, "the creating tx's id"}},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::STR_HEX, "txid", ""},
                                 {RPCResult::Type::NUM, "vout", ""},
                                 {RPCResult::Type::NUM, "amount_units", ""},
                                 {RPCResult::Type::STR_HEX, "owner", ""},
                                 {RPCResult::Type::STR_HEX, "salt", ""},
                                 {RPCResult::Type::STR_HEX, "commitment", ""},
                                 {RPCResult::Type::STR, "direction", "'out' (payment receipt) | 'in' (received coin)"},
                             }},
                   RPCExamples{HelpExampleCli("getreceipt", "\"<txid>\"")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_unlocked(w);
                     const std::string txid = req.params[0].get_str();
                     for (const auto& e : w.outbound) {
                       if (e.txid != txid)
                         continue;
                       if (e.pay_owner.empty() || e.pay_salt.empty())
                         throw JSONRPCError(
                             RPC_INVALID_ADDRESS_OR_KEY,
                             "this send predates receipt recording (no stored payment opening); only sends made "
                             "by this build can export a receipt");
                       Hash owner{}, salt{}, c{};
                       const std::vector<unsigned char> ob = ParseHex(e.pay_owner), sb = ParseHex(e.pay_salt);
                       if (ob.size() == 48)
                         std::copy(ob.begin(), ob.end(), owner.begin());
                       if (sb.size() == 48)
                         std::copy(sb.begin(), sb.end(), salt.begin());
                       if (specie_commit(e.amount, owner.data(), salt.data(), c.data()) != SPECIE_SIG_VALID)
                         throw JSONRPCError(RPC_MISC_ERROR, "commit failed");
                       UniValue o(UniValue::VOBJ);
                       o.pushKV("txid", txid);
                       o.pushKV("vout", int64_t(0));
                       o.pushKV("amount_units", int64_t(e.amount));
                       o.pushKV("owner", e.pay_owner);
                       o.pushKV("salt", e.pay_salt);
                       o.pushKV("commitment", HexStr(c));
                       o.pushKV("direction", "out");
                       return o;
                     }
                     sync_logged(w);
                     for (const auto& c : w.tracker->coins()) {
                       if (HexStr(c.txid) != txid)
                         continue;
                       UniValue o(UniValue::VOBJ);
                       o.pushKV("txid", HexStr(c.txid));
                       o.pushKV("vout", int64_t(c.vout));
                       o.pushKV("amount_units", int64_t(c.amount));
                       o.pushKV("owner", HexStr(c.owner));
                       o.pushKV("salt", HexStr(c.salt));
                       o.pushKV("commitment", HexStr(c.commitment));
                       o.pushKV("direction", "in");
                       return o;
                     }
                     throw JSONRPCError(RPC_INVALID_ADDRESS_OR_KEY, "no receipt for that txid");
                   }};
}

RPCMethod listpending() {
  return RPCMethod{"listpending",
                   "Signed wires of broadcast txs not yet confirmed-and-pruned (wr:bind replay store). Each can be\n"
                   "re-broadcast byte-identically to revive a dropped/orphaned spend without re-signing.\n",
                   {},
                   RPCResult{RPCResult::Type::ARR,
                             "",
                             "",
                             {{RPCResult::Type::OBJ,
                               "",
                               "",
                               {
                                   {RPCResult::Type::STR_HEX, "txid", ""},
                                   {RPCResult::Type::NUM, "wire_bytes", ""},
                               }}}},
                   RPCExamples{HelpExampleCli("listpending", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     UniValue arr(UniValue::VARR);
                     for (const auto& [txid, wire] : load_pending_wires(w)) {
                       UniValue e(UniValue::VOBJ);
                       e.pushKV("txid", txid);
                       e.pushKV("wire_bytes", int64_t(wire.size()));
                       arr.push_back(e);
                     }
                     return arr;
                   }};
}

RPCMethod rebroadcast() {
  return RPCMethod{
      "rebroadcast",
      "Replay the exact signed bytes of a dropped or orphaned payment. Specify its txid, or omit it\n"
      "to check all available payments. A locked wallet can replay a stored wire. An unlocked wallet\n"
      "can reconstruct it when the journal identifies the original input slots and one leaf for each input owner.\n"
      "A settled payment's cached wire is pruned.\n"
      "An unconfirmed payment returns expired when the next block would be past its expiry height.\n"
      "A reorg can make that same payment eligible again.\n",
      {{"txid", RPCArg::Type::STR_HEX, RPCArg::Optional::OMITTED, "specific txid (omit = all pending)"}},
      RPCResult{RPCResult::Type::ARR,
                "",
                "",
                {{RPCResult::Type::OBJ,
                  "",
                  "",
                  {
                      {RPCResult::Type::STR_HEX, "txid", ""},
                      {RPCResult::Type::STR,
                       "status",
                       "resent | confirming | confirmed | pending | expired | abandoned | domain-not-applicable | "
                       "signature-verification-failed | failed"},
                      {RPCResult::Type::NUM, "wire_bytes", ""},
                  }}}},
      RPCExamples{HelpExampleCli("rebroadcast", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        if (!w.chain)
          throw JSONRPCError(RPC_WALLET_ERROR, "no chain client");
        const NodeStatus node = w.chain->node_status();
        if (!node.known || node.chain != node_chain_name(w.net) || node.blocks < 0)
          throw JSONRPCError(RPC_WALLET_ERROR, "NODE_CHAIN_MISMATCH: cannot establish the wallet's chain for replay");
        const uint64_t tip = sync_logged(w);
        if (tip != uint64_t(node.blocks))
          throw JSONRPCError(RPC_WALLET_ERROR, "NODE_TIP_CHANGED: retry replay after the wallet catches up");
        std::optional<std::string> requested_txid;
        if (!req.params.empty() && !req.params[0].isNull())
          requested_txid = req.params[0].get_str();
        UniValue arr(UniValue::VARR);
        for (const auto& result : replay_payments(w, tip, requested_txid)) {
          UniValue entry(UniValue::VOBJ);
          entry.pushKV("txid", result.txid);
          entry.pushKV("status", result.status);
          entry.pushKV("wire_bytes", int64_t(result.wire_bytes));
          if (result.error)
            entry.pushKV("error", *result.error);
          arr.push_back(entry);
        }
        return arr;
      }};
}
}
