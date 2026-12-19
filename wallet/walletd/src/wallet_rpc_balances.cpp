// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet information, balance, and coin listing RPCs.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <univalue.h>
#include "seed_boot_policy.hpp"
#include "node_tx.hpp"
#include "real_chain_client.hpp"
#include "wallet_invoice.hpp"
#include "wallet_payment_plan.hpp"
#include <algorithm>
#include <crypto/hex_base.h>

namespace specie::walletd {
using namespace specie::wallet;

RPCMethod getinfo() {
  return RPCMethod{
      "getinfo",
      "Wallet + node summary.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::STR, "network", "the HRP/network"},
              {RPCResult::Type::NUM, "tip", "node tip height"},
              {RPCResult::Type::STR,
               "recovery_destination",
               true,
               "fixed external address when unlocked for recovery only"},
              {RPCResult::Type::BOOL,
               "backup_pending",
               "true while the recovery-phrase backup has not been confirmed (createwallet sets it; markbackupdone clears it)"},
              {RPCResult::Type::NUM, "scanned_height", "height the wallet's body scan has reached (catch-up progress)"},
              {RPCResult::Type::BOOL,
               "syncing",
               "true while scanned_height < tip: signing is refused (WALLET_SYNCING) until the daemon's sync tick catches up"},
              {RPCResult::Type::BOOL,
               "chain_check_pending",
               "the loaded chain record has not been verified against the node yet (signing refuses CHAIN_CHECK_PENDING)"},
              {RPCResult::Type::NUM,
               "duplicate_commitments",
               "commitments that received MORE than one on-chain payment (an invoice paid twice); each live slot contributes to the balance"},
              {RPCResult::Type::BOOL,
               "chain_diverged",
               "the node is on a different chain than the record (signing refuses NODE_FORKED)"},
              {RPCResult::Type::OBJ,
               "node",
               "the node's self-reported posture — what every confirmation rests on (the wallet verifies no PoW)",
               {
                   {RPCResult::Type::STR, "endpoint", ""},
                   {RPCResult::Type::BOOL, "loopback", "endpoint host is local"},
                   {RPCResult::Type::BOOL,
                    "known",
                    "false if the node could not be interrogated (fields below meaningless)"},
                   {RPCResult::Type::BOOL, "ibd", "initialblockdownload"},
                   {RPCResult::Type::NUM, "blocks", ""},
                   {RPCResult::Type::NUM, "headers", ""},
                   {RPCResult::Type::NUM, "connections", ""},
                   {RPCResult::Type::NUM, "min_peers", "the sign gate's connection floor"},
                   {RPCResult::Type::BOOL,
                    "network_synced",
                    "the sign gate's verdict: !ibd && blocks==headers && connections>=min_peers"},
                   {RPCResult::Type::STR, "trust", "the trust note to show beside balances and invoices"},
               }},
              {RPCResult::Type::STR, "backend", "walletd"},
              {RPCResult::Type::BOOL, "recovery_scan_pending", "a verified recovery scan is required before signing"},
          }},
      RPCExamples{HelpExampleCli("getinfo", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        UniValue r(UniValue::VOBJ);
        r.pushKV("network", std::string(hrp_for(w.net)));
        r.pushKV("node_endpoint", w.node_endpoint);
        r.pushKV("locked", w.km == nullptr);
        r.pushKV("lockable", !w.seed_path.empty());
        r.pushKV("needs_setup", w.km == nullptr && !w.seed_path.empty() && !std::filesystem::exists(w.seed_path));
        const uint64_t count = w.chain->get_block_count();
        const uint64_t node_tip = count > 0 ? count - 1 : 0;
        r.pushKV("tip", int64_t(node_tip));
        r.pushKV("backup_pending", backup_pending(w));
        if (w.signer && w.signer->recovery_destination())
          r.pushKV("recovery_destination", encode_address(w.net, *w.signer->recovery_destination()));
        r.pushKV("scanned_height", int64_t(w.highwater.last_scanned_height));
        r.pushKV("syncing", w.highwater.last_scanned_height < node_tip);
        r.pushKV("chain_check_pending", w.chain_check_pending);
        if (w.tracker)
          r.pushKV("duplicate_commitments", int64_t(w.tracker->duplicate_commitments()));
        r.pushKV("chain_diverged", w.chain_diverged);
        {
          const specie::wallet::NodeStatus st = w.chain->node_status();
          const std::string host = w.node_endpoint.substr(0, w.node_endpoint.find(':'));
          UniValue n(UniValue::VOBJ);
          n.pushKV("endpoint", w.node_endpoint);
          n.pushKV("loopback", is_loopback_host(host));
          n.pushKV("known", st.known);
          n.pushKV("ibd", st.ibd);
          n.pushKV("blocks", st.blocks);
          n.pushKV("headers", st.headers);
          n.pushKV("connections", st.connections);
          n.pushKV("min_peers", int64_t(w.min_peers));
          n.pushKV("network_synced",
                   st.known && w.min_peers >= 0 &&
                       specie::wallet::node_sync_ok(st.ibd, st.blocks, st.headers, st.connections, w.min_peers));
          n.pushKV("chain", st.chain);
          n.pushKV("expected_chain", std::string(specie::walletd::node_chain_name(w.net)));
          n.pushKV("chain_mismatch", st.known && st.chain != specie::walletd::node_chain_name(w.net));
          n.pushKV("trust", NODE_TRUST_NOTE);
          r.pushKV("node", n);
        }
        r.pushKV("backend", "walletd");
        r.pushKV("recovery_scan_pending",
                 w.provenance_unknown || (w.recovered_height >= 0 && !w.restore_fence_applied));
        r.pushKV("restore_tier", int64_t(restore_tier(w)));
        r.pushKV("vault_synced", w.vault_synced);
        r.pushKV("vault_sync_height", int64_t(w.vault_sync_height));
        return r;
      }};
}

RPCMethod getbalance() {
  return RPCMethod{
      "getbalance",
      "Available + maturing balance (syncs the coin tracker first). available_units excludes\n"
      "every coin the send path cannot select: in-flight (broadcast, unconfirmed), frozen/used\n"
      "or replay-bound, AND coins still settling after a wallet restore — it is summed over the\n"
      "exact safe pool, so it matches what the send path can actually select.\n",
      {},
      RPCResult{
          RPCResult::Type::OBJ,
          "",
          "",
          {
              {RPCResult::Type::NUM,
               "confirmed_units",
               "legacy: all mature coins minus in-flight (over-claims; use available_units)"},
              {RPCResult::Type::NUM,
               "available_units",
               "spendable NOW: mature, >= depth D, not settling, not in-flight/used/replay-bound"},
              {RPCResult::Type::NUM, "unlocking_units", "confirmed but < depth D deep (change lock-up), in units"},
              {RPCResult::Type::NUM, "settling_units", "mature coins held by the post-restore anti-rollback cool-down"},
              {RPCResult::Type::NUM,
               "settling_blocks_left",
               "blocks until the settling coins clear (present iff settling_units > 0)"},
              {RPCResult::Type::NUM, "pending_out_units", "value committed to unconfirmed outgoing txs"},
              {RPCResult::Type::NUM, "immature_units", "maturing coinbase, in units"},
              {RPCResult::Type::NUM, "tip", "tip height scanned to"},
          }},
      RPCExamples{HelpExampleCli("getbalance", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_unlocked(w);
        const uint64_t tip = sync_logged(w);
        const auto b = w.tracker->balance(tip);
        uint64_t pending_out = 0;
        if (!w.pending_spends.empty())
          for (const auto& c : w.tracker->coins())
            if (!c.spent && w.pending_spends.count(c.commitment))
              pending_out += c.amount;
        const uint64_t avail = b.confirmed > pending_out ? b.confirmed - pending_out : 0;
        const auto spendable_set = w.tracker->spendable(tip);
        const auto sp = split_spendable(w, spendable_set, tip);
        const uint64_t spend_total = sp.spendable, settling_total = sp.settling;
        std::vector<Coin> safe = spendable_set;
        safe.erase(std::remove_if(safe.begin(), safe.end(), [&](const Coin& c) { return coin_quarantined(w, c, tip); }),
                   safe.end());
        safe = exclude_pending(safe, w);
        uint64_t available_now = 0;
        for (const auto& c : safe)
          available_now += c.amount;
        const uint64_t unlocking = b.confirmed > spend_total ? b.confirmed - spend_total : 0;
        int64_t soonest = -1;
        for (const auto& c : w.tracker->coins()) {
          if (c.spent || c.coinbase || c.height > tip)
            continue;
          const int64_t depth = int64_t(tip) - int64_t(c.height);
          if (depth >= 0 && depth < int64_t(CONFIRM_DEPTH_D)) {
            const int64_t rem = int64_t(CONFIRM_DEPTH_D) - depth;
            if (soonest < 0 || rem < soonest)
              soonest = rem;
          }
        }
        UniValue r(UniValue::VOBJ);
        r.pushKV("confirmed_units", int64_t(avail));
        r.pushKV("confirmed", units_to_coins(avail));
        r.pushKV("available_units", int64_t(available_now));
        r.pushKV("unlocking_units", int64_t(unlocking));
        if (soonest >= 0)
          r.pushKV("unlocking_soonest_blocks", soonest);
        r.pushKV("settling_units", int64_t(settling_total));
        if (settling_total > 0 && w.recovered_height >= 0)
          r.pushKV("settling_blocks_left", int64_t(settle_blocks_left(w, tip)));
        r.pushKV("pending_out_units", int64_t(pending_out));
        r.pushKV("immature_units", int64_t(b.immature));
        r.pushKV("tip", int64_t(tip));
        return r;
      }};
}

RPCMethod listcoins() {
  return RPCMethod{
      "listcoins",
      "Unspent coins with selection state for coin control (UNGATED).\n",
      {},
      RPCResult{RPCResult::Type::ARR,
                "",
                "",
                {{RPCResult::Type::OBJ,
                  "",
                  "",
                  {
                      {RPCResult::Type::STR, "coinId", "coin selector; selecting one twin selects its entire group"},
                      {RPCResult::Type::STR_HEX, "commitment", ""},
                      {RPCResult::Type::STR, "value", "integer units as string"},
                      {RPCResult::Type::STR, "address", "owning address (bech32m)"},
                      {RPCResult::Type::BOOL, "coinbase", ""},
                      {RPCResult::Type::NUM, "height", ""},
                      {RPCResult::Type::NUM, "confirmations", ""},
                      {RPCResult::Type::STR, "status", "spendable | maturing | settling | unlocking | in_flight"},
                      {RPCResult::Type::NUM, "maturesAt", "block height (maturing coinbase only)"},
                      {RPCResult::Type::NUM, "amount_units", "legacy"},
                  }}}},
      RPCExamples{HelpExampleCli("listcoins", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        const uint64_t tip = sync_logged(w);
        std::vector<Coin> coins = w.tracker->coins();
        std::sort(coins.begin(), coins.end(), [](const Coin& a, const Coin& b) { return a.height < b.height; });
        UniValue arr(UniValue::VARR);
        for (const auto& c : coins) {
          if (c.spent)
            continue;
          const bool maturing = c.coinbase && !c.mature(tip);
          UniValue o(UniValue::VOBJ);
          o.pushKV("coinId", coin_selector(*w.tracker, c));
          if (c.slot)
            o.pushKV("slot", uint64_t(*c.slot));
          o.pushKV("commitment", HexStr(c.commitment));
          o.pushKV("value", std::to_string(c.amount));
          o.pushKV("address", encode_address(w.net, c.owner));
          o.pushKV("coinbase", c.coinbase);
          o.pushKV("height", int64_t(c.height));
          const bool settling = coin_quarantined(w, c, tip);
          o.pushKV("pre_recovery", coin_warns_withheld(w, c));
          o.pushKV("vault_cleared", coin_vault_cleared(w, c));
          o.pushKV("confirmations", int64_t(tip >= c.height ? tip - c.height + 1 : 0));
          o.pushKV("status", listcoins_status(c, tip, maturing, settling, coin_committed(w, c)));
          if (maturing)
            o.pushKV("maturesAt", int64_t(c.height + COINBASE_MATURITY_BLOCKS));
          if (settling)
            o.pushKV("settlesAt", int64_t(w.recovered_height + int64_t(RECOVERY_SETTLE_BLOCKS)));
          o.pushKV("amount_units", int64_t(c.amount));
          arr.push_back(o);
        }
        return arr;
      }};
}

RPCMethod listmaturing() {
  return RPCMethod{"listmaturing",
                   "Coinbase coins still maturing (x/128).\n",
                   {},
                   RPCResult{RPCResult::Type::ARR,
                             "",
                             "",
                             {{RPCResult::Type::OBJ,
                               "",
                               "",
                               {
                                   {RPCResult::Type::NUM, "amount_units", ""},
                                   {RPCResult::Type::NUM, "maturity", "blocks matured so far (x in x/128)"},
                                   {RPCResult::Type::NUM, "blocks_remaining", ""},
                               }}}},
                   RPCExamples{HelpExampleCli("listmaturing", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     auto& w = EnsureWalletContext(req.context);
                     require_unlocked(w);
                     const uint64_t tip = sync_logged(w);
                     std::vector<Coin> mat;
                     for (const auto& c : w.tracker->coins())
                       if (c.coinbase && !c.spent && !c.mature(tip))
                         mat.push_back(c);
                     std::sort(mat.begin(), mat.end(), [tip](const Coin& a, const Coin& b) {
                       return a.maturity_progress(tip) > b.maturity_progress(tip);
                     });
                     UniValue arr(UniValue::VARR);
                     for (const auto& c : mat) {
                       const uint64_t prog = c.maturity_progress(tip);
                       UniValue o(UniValue::VOBJ);
                       o.pushKV("amount_units", int64_t(c.amount));
                       o.pushKV("maturity", int64_t(prog));
                       o.pushKV("blocks_remaining", int64_t(uint64_t(COINBASE_MATURITY_BLOCKS) - prog));
                       arr.push_back(o);
                     }
                     return arr;
                   }};
}
}
