// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Quote one evacuation batch from an already scanned owner without allocating signing state.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_payment_plan.hpp"
#include "wallet_payments.hpp"
#include "wallet_scan.hpp"
#include "node_tx.hpp"
#include "specie/wallet/recovery_scan.h"
#include "specie/wallet/sweep.h"
#include "specie/wallet/tx_builder.h"
#include <algorithm>
#include <crypto/hex_base.h>
#include <numeric>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/util.h>
#include <univalue.h>

namespace specie::walletd {
using namespace specie::wallet;
namespace {
UniValue preview(WalletContext& w, const std::string& source, const std::string& destination) {
  require_unlocked(w);
  const auto owner = decode_address(w.net, source);
  const auto to = decode_address(w.net, destination);
  const auto path = owner ? w.km->locate_owner(*owner) : std::nullopt;
  if (!path || !to)
    throw JSONRPCError(RPC_INVALID_PARAMETER, "Supply a wallet source address and a destination on this network");
  if (w.km->locate_owner(*to))
    throw JSONRPCError(RPC_INVALID_PARAMETER,
                       "RECOVERY_DESTINATION_OWNED: choose a destination independent of the recovered seed");
  if (!w.signer || !w.tracker || !w.chain || w.provenance_unknown || w.chain_check_pending || w.chain_diverged ||
      (w.recovered_height >= 0 && !w.restore_fence_applied))
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_SCAN_REQUIRED: finish the recovery scan before requesting a quote");
  if (frozen_branches_of(w).count(path->first) || w.signer->owner_conflicted(path->first, path->second))
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_OWNER_FROZEN: resolve conflicting wallet records");
  require_wallet_network(w);
  if (!w.chain->node_network_synced())
    throw JSONRPCError(RPC_WALLET_ERROR, "NODE_NOT_SYNCED: wait for the recovery node to sync");
  const auto count = w.chain->get_block_count();
  if (!count || w.tracker->last_scanned() < 0 || uint64_t(w.tracker->last_scanned()) != count - 1)
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_SCAN_REQUIRED: the wallet has not scanned the node tip");
  const auto tip = count - 1;
  bool missing_index = w.tracker->has_unindexed_spend(*owner);
  const auto records = w.signer->recovery_records_for(path->first, path->second);
  auto bits = w.tracker->observed_recovery_leaves(*owner).value_or(RecoveryLeafSet{});
  bits |= records.leaves;
  std::set<Hash> pending;
  const auto mempool = recovery_mempool(*w.chain);
  for (const auto& tx : mempool)
    for (const auto& input : tx.inputs) {
      pending.insert(input.commitment);
      if (input.owner == *owner) {
        if (!input.leaf_index || *input.leaf_index >= LEAF_CAPACITY)
          missing_index = true;
        else if (*input.leaf_index >= DISASTER_LEAF_BEGIN)
          bits.set(*input.leaf_index - DISASTER_LEAF_BEGIN);
      }
    }
  // Mempool entries may disappear before the next scan. Keep observed indices before returning the quote.
  if (bits != records.leaves)
    w.signer->adopt_bindings({}, {{*path, bits}});
  if (missing_index)
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_UNFENCED: a spend of this owner has no valid signing index");
  size_t live = 0, contested = 0;
  std::vector<Coin> eligible;
  for (const auto& coin : w.tracker->coins()) {
    if (coin.spent || coin.owner != *owner)
      continue;
    ++live;
    if (pending.count(coin.commitment)) {
      ++contested;
      continue;
    }
    if (coin.confirmed(tip, CONFIRM_DEPTH_D))
      eligible.push_back(coin);
  }
  // Incomplete twin groups must be removed before sizing the batch.
  eligible = exclude_pending(std::move(eligible), w);
  // At most the largest MAX_INPUTS coins can contribute to one batch.
  std::vector<uint64_t> values;
  for (const auto& coin : eligible)
    values.push_back(coin.amount);
  const auto top = values.begin() + std::min(values.size(), size_t(MAX_INPUTS));
  std::partial_sort(values.begin(), top, values.end(), std::greater<uint64_t>{});
  const auto batch_capacity = std::accumulate(values.begin(), top, uint64_t{0});
  const auto fee_rate = required_base_fee(w);
  std::vector<Coin> selected;
  SweepAmounts amounts;
  if (!bits.all()) {
    try {
      selected = select_sweep(std::move(eligible),
                              tip,
                              int(std::min<uint64_t>(sweep_output_count(batch_capacity), MAX_OUTPUTS)),
                              fee_rate);
      if (!selected.empty())
        amounts = plan_sweep_amounts(selected, tip, fee_rate);
    } catch (const BuildError& e) {
      throw JSONRPCError(RPC_WALLET_ERROR, e.what());
    }
  }
  if (w.chain->get_block_count() != count || w.tracker->scanned_hash_at(tip) != w.chain->get_block_hash(tip))
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_TIP_CHANGED: refresh the wallet scan before quoting");
  UniValue out(UniValue::VOBJ), inputs(UniValue::VARR), outputs(UniValue::VARR);
  for (const auto& coin : selected)
    inputs.push_back(coin_selector(*w.tracker, coin));
  for (uint64_t amount : amounts.outputs) {
    UniValue part(UniValue::VOBJ);
    part.pushKV("address", destination);
    part.pushKV("minimum_units", int64_t(amount));
    outputs.push_back(std::move(part));
  }
  out.pushKV("network", std::string(node_chain_name(w.net)));
  out.pushKV("tip", int64_t(tip));
  out.pushKV("inputs", inputs);
  out.pushKV("outputs", outputs);
  out.pushKV("fee_ceiling_units", int64_t(amounts.fee));
  out.pushKV("remaining_inputs", int64_t(live - selected.size()));
  out.pushKV("pending_inputs", int64_t(contested));
  out.pushKV("known_recovery_leaves", int64_t(bits.count()));
  UniValue payments(UniValue::VARR);
  for (const auto& payment : recorded_recovery_payments(w, records, mempool, tip)) {
    UniValue row(UniValue::VOBJ), destinations(UniValue::VARR);
    for (const auto& owner_root : payment.destinations)
      destinations.push_back(encode_address(w.net, owner_root));
    row.pushKV("leaf", uint64_t(payment.leaf));
    row.pushKV("txid", HexStr(payment.txid));
    row.pushKV("destinations", std::move(destinations));
    row.pushKV("expiry_height", payment.observation.expiry_height);
    row.pushKV("status", payment.observation.status);
    payments.push_back(std::move(row));
  }
  out.pushKV("recorded_payments", std::move(payments));
  return out;
}
}
RPCMethod previewrecoverysweep() {
  return RPCMethod{
      "previewrecoverysweep",
      "Quote one unsigned evacuation batch for a scanned source address. Verify independent control of the destination. "
      "The wallet retains observed recovery indices. Zero known indices cannot establish first use. This quote allocates no leaves and authorizes no spend.",
      {{"source", RPCArg::Type::STR, RPCArg::Optional::NO, "scanned source address"},
       {"destination", RPCArg::Type::STR, RPCArg::Optional::NO, "independently controlled receiving address"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "network", "wallet network"},
                 {RPCResult::Type::NUM, "tip", "quoted block height"},
                 {RPCResult::Type::ARR, "inputs", "selected wallet coin IDs", {{RPCResult::Type::STR, "", "coin"}}},
                 {RPCResult::Type::ARR,
                  "outputs",
                  "one-way receiving outputs",
                  {{RPCResult::Type::OBJ,
                    "",
                    "",
                    {{RPCResult::Type::STR, "address", "destination"},
                     {RPCResult::Type::NUM, "minimum_units", "amount after maximum fee"}}}}},
                 {RPCResult::Type::NUM, "fee_ceiling_units", "maximum total fee"},
                 {RPCResult::Type::NUM, "remaining_inputs", "live inputs outside this batch, including pending inputs"},
                 {RPCResult::Type::NUM, "pending_inputs", "live inputs contested in the current mempool"},
                 {RPCResult::Type::NUM, "known_recovery_leaves", "distinct recovery indices seen for this source"},
                 {RPCResult::Type::ARR,
                  "recorded_payments",
                  "journaled v1 payments for this source's recovery leaves",
                  {{RPCResult::Type::OBJ,
                    "",
                    "",
                    {{RPCResult::Type::NUM, "leaf", "reserved recovery index"},
                     {RPCResult::Type::STR_HEX, "txid", "recorded transaction ID"},
                     {RPCResult::Type::ARR,
                      "destinations",
                      "distinct recorded receiving addresses",
                      {{RPCResult::Type::STR, "", "address"}}},
                     {RPCResult::Type::NUM, "expiry_height", "last eligible inclusion height"},
                     {RPCResult::Type::STR,
                      "status",
                      "recorded | unobserved | pending | confirming | settled | expired | replaced"}}}}}}},
      RPCExamples{HelpExampleCli("previewrecoverysweep", "\"source\" \"destination\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) {
        RpcTrace trace{req};
        return preview(EnsureWalletContext(req.context), req.params[0].get_str(), req.params[1].get_str());
      }};
}
}
