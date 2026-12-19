// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Consolidation and owner sweeps, including automatic sweeps of matching coins.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_scan.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <rpc/util.h>
#include <univalue.h>
#include "node_tx.hpp"
#include "wallet_payment_plan.hpp"
#include "wallet_spend.hpp"
#include "wallet_log.hpp"
#include "specie/wallet/consolidation.h"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/kdf_derive.h"
#include "specie/wallet/sweep.h"
#include <algorithm>
#include <map>
#include <crypto/hex_base.h>

namespace specie::walletd {
using namespace specie::wallet;

UniValue consolidation_status(WalletContext& w) {
  require_unlocked(w);
  const uint64_t tip = sync_logged(w);
  const auto spend = unattended_pool(w, tip);
  ConsolidationPlanner planner(*w.salts);
  ConsolidationBudget budget;
  budget.height = tip;
  budget.base_fee = required_base_fee(w);
  const ConsolidationPlan plan = planner.plan(spend, w.km->active_root(), budget);
  UniValue r(UniValue::VOBJ);
  r.pushKV("coin_count", int64_t(spend.size()));
  r.pushKV("rounds", int64_t(plan.rounds));
  r.pushKV("txs", int64_t(plan.txs.size()));
  r.pushKV("total_fee_units", int64_t(plan.total_fee));
  r.pushKV("projected_coin_count", int64_t(plan.projected_coin_count));
  return r;
}

// Reserve enough outputs even if a later block charges the minimum realized fee.
static uint32_t sweep_output_count(uint64_t value) {
  return uint32_t(std::max<uint64_t>(1, (value + A_MAX - 1) / A_MAX));
}

static UniValue sweep_selected(WalletContext& w,
                               const std::vector<Coin>& sel,
                               size_t considered,
                               uint64_t tip,
                               uint64_t base_fee,
                               bool allow_risk) {
  uint64_t sum = 0;
  Tx tx;
  for (const auto& c : sel) {
    tx.inputs.push_back(TxIn{c});
    sum += c.amount;
  }
  const uint32_t outputs = sweep_output_count(sum);
  if (outputs > MAX_OUTPUTS)
    throw JSONRPCError(RPC_WALLET_ERROR, "TWIN_OUTPUT_LIMIT: sweep exceeds the available output capacity");
  tx.fee = fee_ceiling_for(sel.size(), outputs, base_fee) + security_fee_ceiling(sum, tip);
  tx.expiry_height = tip + EXPIRY_DELTA_BLOCKS;
  specie::walletd::stamp_signing_domain(tx, w.net, tip);
  const uint64_t fixed = sum / outputs;
  if (tx.fee > uint64_t(A_MAX) || fixed < tx.fee + uint64_t(FLOOR_UNITS))
    throw JSONRPCError(RPC_WALLET_ERROR, "NOTHING_TO_SWEEP: swept value does not clear fee + FLOOR + security fee");
  const auto owner = w.km->peek_change().owner;
  const auto path = w.km->locate_owner(sel.front().owner);
  for (uint32_t j = 0; j < outputs; ++j) {
    // Give each fixed output one extra unit until the remainder is exhausted. This keeps
    // every output within A_MAX even when the total fills every output to capacity.
    const uint64_t share = fixed + (j < sum % outputs ? 1 : 0);
    TxOut out;
    out.amount = j + 1 == outputs ? share - tx.fee : share;
    out.owner = owner;
    if (path && w.signer)
      out.salt = derive_recipient_salt(w.km->derive_path_seed(path->first, path->second),
                                       uint32_t(w.signer->next_leaf_for(path->first, path->second)),
                                       j);
    else
      out.salt = w.salts->next();
    tx.outputs.push_back(out);
  }

  guard_output_collisions(w, tx);
  const auto spend = PreparedSpend::sign(w, tx, SpendKind::OwnerSweep, tip, allow_risk);
  try {
    spend.broadcast();
  } catch (const std::exception& e) {
    throw JSONRPCError(RPC_TRANSACTION_REJECTED, std::string("sweep broadcast rejected: ") + e.what());
  }
  wlog(LogLevel::Info,
       "sweepowner",
       "swept " + std::to_string(sel.size()) + " coin(s), " + std::to_string(considered - sel.size()) + " stranded");
  UniValue r(UniValue::VOBJ);
  r.pushKV("txid", HexStr(spend.txid()));
  r.pushKV("swept_coins", int64_t(sel.size()));
  r.pushKV("swept_units", int64_t(sum));
  r.pushKV("stranded_coins", int64_t(considered - sel.size()));
  return r;
}

void sweep_ready_twins(WalletContext& w, uint64_t tip) {
  if (!w.km || !w.signer || !w.serialize_signed || !w.salts || !w.tracker->duplicate_commitments() || backup_pending(w))
    return;
  std::map<Hash, std::vector<Coin>> groups;
  for (const auto& coin : unattended_pool(w, tip))
    if (w.tracker->live_count(coin.commitment) > 1)
      groups[coin.commitment].push_back(coin);
  if (groups.empty())
    return;
  const auto base_fee = required_base_fee(w);
  for (const auto& [commitment, group] : groups) {
    if (group.size() != w.tracker->live_count(commitment) || group.size() > size_t(MAX_INPUTS))
      continue;
    const auto outputs = sweep_output_count(group.front().amount * group.size());
    const auto selected = select_sweep(group, tip, outputs, base_fee);
    if (selected.size() == group.size()) {
      refresh_signing_replicas(w);
      sweep_selected(w, selected, group.size(), tip, base_fee, false);
      return;
    }
  }
}

RPCMethod consolidationstatus() {
  return RPCMethod{"consolidationstatus",
                   "Plan (don't execute) consolidation down to one coin.\n",
                   {},
                   RPCResult{RPCResult::Type::OBJ,
                             "",
                             "",
                             {
                                 {RPCResult::Type::NUM, "coin_count", ""},
                                 {RPCResult::Type::NUM, "rounds", ""},
                                 {RPCResult::Type::NUM, "txs", ""},
                                 {RPCResult::Type::NUM, "total_fee_units", ""},
                                 {RPCResult::Type::NUM, "projected_coin_count", ""},
                             }},
                   RPCExamples{HelpExampleCli("consolidationstatus", "")},
                   [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
                     RpcTrace _rpct{req};
                     return consolidation_status(EnsureWalletContext(req.context));
                   }};
}

RPCMethod consolidate() {
  return RPCMethod{
      "consolidate",
      "Execute consolidation. Intra-block chaining is prohibited, so each call\n"
      "broadcasts only round 0 (later rounds spend its outputs, live next block). Operates ONLY\n"
      "on the unattended-safe pool (never a withheld-risk / pre-restore coin), so it takes no\n"
      "recovery-risk arming — such coins are consolidated after they clear, via a normal send.\n",
      {},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::NUM, "coin_count", ""},
                    {RPCResult::Type::NUM, "rounds", ""},
                    {RPCResult::Type::NUM, "txs", ""},
                    {RPCResult::Type::NUM, "total_fee_units", ""},
                    {RPCResult::Type::NUM, "projected_coin_count", ""},
                }},
      RPCExamples{HelpExampleCli("consolidate", "")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        refresh_signing_replicas(w);
        const uint64_t tip = sync_logged(w);
        const auto spend = unattended_pool(w, tip);
        std::map<Hash, std::vector<Coin>> by_commitment;
        for (const auto& c : spend)
          by_commitment[c.commitment].push_back(c);
        ConsolidationPlanner planner(*w.salts);
        ConsolidationBudget budget;
        budget.height = tip;
        budget.base_fee = required_base_fee(w);
        const ConsolidationPlan plan = planner.plan(spend, w.km->active_root(), budget);
        int sent = 0;
        for (const auto& ct : plan.txs) {
          if (ct.round != 0)
            continue;
          Tx tx;
          bool ok = true;
          for (const auto& ic : ct.input_commitments) {
            auto it = by_commitment.find(ic);
            if (it == by_commitment.end() || it->second.empty()) {
              ok = false;
              break;
            }
            tx.inputs.push_back(TxIn{it->second.back()});
            it->second.pop_back();
          }
          if (!ok)
            continue;
          TxOut out;
          out.amount = ct.output_amount;
          out.owner = w.km->commit_change_address();
          if (auto ip0 = tx.inputs.empty() ? std::nullopt : w.km->locate_owner(tx.inputs[0].coin.owner);
              ip0 && w.signer)
            out.salt = specie::wallet::derive_recipient_salt(w.km->derive_path_seed(ip0->first, ip0->second),
                                                             uint32_t(w.signer->next_leaf_for(ip0->first, ip0->second)),
                                                             0);
          else
            out.salt = w.salts->next();
          w.tracker->watch_owner(out.owner);
          tx.outputs.push_back(out);
          tx.fee = ct.fee;
          tx.expiry_height = tip + EXPIRY_DELTA_BLOCKS;
          specie::walletd::stamp_signing_domain(tx, w.net, tip);
          guard_output_collisions(w, tx);
          const auto spend = PreparedSpend::sign(w, tx, SpendKind::Consolidation, tip, false);
          try {
            if (spend.broadcast())
              ++sent;
          } catch (const std::exception& e) {
            throw JSONRPCError(RPC_TRANSACTION_REJECTED, std::string("consolidation broadcast rejected: ") + e.what());
          }
        }
        wlog(LogLevel::Info,
             "consolidate",
             "broadcast " + std::to_string(sent) + " round-0 tx(s) of " + std::to_string(plan.txs.size()) + " planned");
        return consolidation_status(w);
      }};
}

RPCMethod sweepowner() {
  return RPCMethod{
      "sweepowner",
      "One-shot sweep of a reused/planted address (spec planted). An address handed out more than once\n"
      "may rest several coins under its single one-time key; the ONLY safe multi-coin spend is a single\n"
      "transaction. Rescans, selects the safe subset (depth >= D, deduped, most-valuable subset fitting\n"
      "output capacity, <= MAX_INPUTS), then builds + signs + broadcasts ONE tx to a fresh self address.\n"
      "Coins not included (sub-D, beyond capacity, or planted after signing) remain STRANDED.\n",
      {{"address", RPCArg::Type::STR, RPCArg::Optional::NO, "the reused bech32m address to sweep"},
       {"allow_recovery_risk",
        RPCArg::Type::BOOL,
        RPCArg::Optional::OMITTED,
        "explicitly arm sweeping a pre-restore, non-vault-cleared coin (withheld-signature race); default false = refuse"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {
                    {RPCResult::Type::STR_HEX, "txid", ""},
                    {RPCResult::Type::NUM, "swept_coins", "inputs included in the sweep"},
                    {RPCResult::Type::NUM, "swept_units", "value recovered (before fee)"},
                    {RPCResult::Type::NUM, "stranded_coins", "coins at the owner NOT swept (sub-D / capacity / dust)"},
                }},
      RPCExamples{HelpExampleCli("sweepowner", "\"rspc1…\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) -> UniValue {
        RpcTrace _rpct{req};
        auto& w = EnsureWalletContext(req.context);
        require_keys(w);
        auto owner = decode_address(w.net, req.params[0].get_str());
        if (!owner)
          throw JSONRPCError(RPC_INVALID_PARAMETER, "INVALID_ADDRESS: not a valid bech32m address");
        refresh_signing_replicas(w);
        const uint64_t tip = sync_logged(w);
        if (auto p = w.km->locate_owner(*owner); p && w.km->leaves_remaining_at(p->first, p->second) == 0)
          throw JSONRPCError(RPC_WALLET_ERROR,
                             "OWNER_EXHAUSTED: this address's key tree is fully spent — no leaf remains to safely "
                             "sign a sweep, so its remaining coins are permanently stranded.");
        std::vector<Coin> at;
        for (const auto& c : w.tracker->coins())
          if (c.owner == *owner && !c.spent && c.height <= tip && !coin_committed(w, c))
            at.push_back(c);
        const uint64_t base_fee = required_base_fee(w);
        uint32_t outputs = 1;
        std::map<Hash, uint64_t> totals;
        for (const auto& coin : at) {
          totals[coin.commitment] += coin.amount;
          outputs = std::max(outputs, sweep_output_count(totals[coin.commitment]));
        }
        const std::vector<Coin> sel = specie::wallet::select_sweep(at, tip, outputs, base_fee);
        if (sel.empty())
          throw JSONRPCError(RPC_WALLET_ERROR,
                             "NOTHING_TO_SWEEP: no coins at this address clear the confirmation gate at a value worth "
                             "their fee (or none are planted). Coins shallower than D are excluded by design.");

        return sweep_selected(w, sel, at.size(), tip, base_fee, armed_recovery_risk(req, 1));
      }};
}
}
