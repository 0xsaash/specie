// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Quote one evacuation batch from an already scanned owner without allocating signing state.
#include "wallet_rpc_methods.hpp"
#include "wallet_rpc.hpp"
#include "wallet_rpc_context.hpp"
#include "wallet_recovery_review.hpp"
#include "wallet_payment_plan.hpp"
#include "wallet_payments.hpp"
#include "wallet_scan.hpp"
#include "node_tx.hpp"
#include "specie/wallet/recovery_scan.h"
#include "specie/wallet/sha256.h"
#include "specie/wallet/sweep.h"
#include "specie/wallet/tx_builder.h"
#include <algorithm>
#include <crypto/hex_base.h>
#include <numeric>
#include <set>
#include <span>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/util.h>
#include <util/strencodings.h>
#include <univalue.h>

namespace specie::walletd {
using namespace specie::wallet;
namespace {
std::string recovery_quote_id(const UniValue& fields, const RecoveryLeafSet& known) {
  // Two passive journals can show the same count for different recovery indices.
  const std::string review = "Specie wallet recovery quote\n" + fields.write() + "\n" + known.to_string();
  return HexStr(sha256(reinterpret_cast<const uint8_t*>(review.data()), review.size()));
}
}

UniValue current_recovery_quote(WalletContext& w,
                                const std::string& source,
                                const std::string& destination,
                                const UniValue& expected,
                                Tx* reviewed) {
  require_unlocked(w);
  if (!expected.isNull() && (!expected.isStr() || expected.get_str().size() != 64 || !IsHex(expected.get_str())))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "RECOVERY_QUOTE_ID_INVALID: supply a 64-digit hexadecimal quote ID");
  const auto owner = decode_address(w.net, source);
  const auto to = decode_address(w.net, destination);
  const auto path = owner ? w.km->locate_owner(*owner) : std::nullopt;
  if (!path || !to)
    throw JSONRPCError(RPC_INVALID_PARAMETER, "Supply a wallet source address and a destination on this network");
  if (w.signer && w.signer->recovery_destination() && *w.signer->recovery_destination() != *to)
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_DESTINATION_MISMATCH: use the fixed recovery destination");
  if (w.km->locate_owner(*to))
    throw JSONRPCError(RPC_INVALID_PARAMETER,
                       "RECOVERY_DESTINATION_OWNED: choose a destination independent of the recovered seed");
  if (!w.signer || !w.tracker || !w.chain || w.provenance_unknown || w.chain_check_pending || w.chain_diverged ||
      (w.signer->recovery_destination() && w.recovered_height < 0) ||
      (w.recovered_height >= 0 && !w.restore_fence_applied))
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_SCAN_REQUIRED: finish the recovery scan before requesting a quote");
  if (frozen_branches_of(w).count(path->first) || w.signer->owner_conflicted(path->first, path->second))
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_OWNER_FROZEN: resolve conflicting wallet records");
  require_wallet_network(w);
  if (!w.chain->node_network_synced())
    throw JSONRPCError(RPC_WALLET_ERROR, "NODE_NOT_SYNCED: wait for the recovery node to sync");
  if (w.signer->recovery_destination() && w.chain->node_prune_height() > 0)
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_SCAN_REQUIRED: use a synced node with full block history");
  const auto count = w.chain->get_block_count();
  const auto tip = count ? count - 1 : 0;
  require_wallet_tip_floor(w, tip);
  if (!count || w.tracker->last_scanned() < 0 || uint64_t(w.tracker->last_scanned()) != tip)
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_SCAN_REQUIRED: the wallet has not scanned the node tip");
  bool missing_index = w.tracker->has_unindexed_spend(*owner);
  const auto records = w.signer->recovery_records_for(path->first, path->second);
  auto bits = w.tracker->observed_recovery_leaves(*owner).value_or(RecoveryLeafSet{});
  bits |= records.leaves;
  RecoveryLeafMap observations;
  for (uint32_t branch : {0u, 1u}) {
    for (const auto& [index, root] : w.km->allocated_roots(branch)) {
      if (root == *owner)
        continue;
      missing_index |= w.tracker->has_unindexed_spend(root);
      if (const auto seen = w.tracker->observed_recovery_leaves(root);
          seen && (*seen & ~w.signer->recovery_records_for(branch, index).leaves).any())
        observations[{branch, index}] = *seen;
    }
  }
  std::set<Hash> pending;
  const auto mempool = recovery_mempool(*w.chain);
  for (const auto& tx : mempool)
    for (const auto& input : tx.inputs) {
      pending.insert(input.commitment);
      if (!input.leaf_index || *input.leaf_index >= LEAF_CAPACITY) {
        if (input.owner == *owner || w.km->locate_owner(input.owner))
          missing_index = true;
      } else if (*input.leaf_index >= DISASTER_LEAF_BEGIN) {
        if (input.owner == *owner)
          bits.set(*input.leaf_index - DISASTER_LEAF_BEGIN);
        else if (const auto other = w.km->locate_owner(input.owner))
          observations[*other].set(*input.leaf_index - DISASTER_LEAF_BEGIN);
      }
    }
  // Mempool entries may disappear before the next scan. Keep observed indices before returning the quote.
  if (bits != records.leaves)
    observations[*path] = bits;
  if (!observations.empty())
    w.signer->adopt_bindings({}, observations);
  if (missing_index)
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_UNFENCED: a wallet spend has no valid signing index");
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
  const auto tip_hash = w.tracker->scanned_hash_at(tip);
  if (!tip_hash || w.chain->get_block_count() != count || *tip_hash != w.chain->get_block_hash(tip))
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_TIP_CHANGED: refresh the wallet scan before quoting");
  UniValue out(UniValue::VOBJ), inputs(UniValue::VARR), slots(UniValue::VARR), outputs(UniValue::VARR);
  std::set<uint32_t> distinct_slots;
  for (const auto& coin : selected) {
    inputs.push_back(coin_selector(*w.tracker, coin));
    if (coin.slot && distinct_slots.insert(*coin.slot).second)
      slots.push_back(uint64_t(*coin.slot));
  }
  const bool placed = !selected.empty() && slots.size() == selected.size();
  const auto receiving_address = encode_address(w.net, *to);
  for (uint64_t amount : amounts.outputs) {
    UniValue part(UniValue::VOBJ);
    part.pushKV("address", receiving_address);
    part.pushKV("minimum_units", int64_t(amount));
    outputs.push_back(std::move(part));
  }
  out.pushKV("network", std::string(node_chain_name(w.net)));
  out.pushKV("account", uint64_t(w.account));
  out.pushKV("source", encode_address(w.net, *owner));
  out.pushKV("tip", int64_t(tip));
  out.pushKV("tip_hash", HexStr(std::span{*tip_hash}.first<32>()));
  if (!selected.empty())
    out.pushKV("expiry_height", tip + EXPIRY_DELTA_BLOCKS);
  out.pushKV("inputs", std::move(inputs));
  if (placed)
    out.pushKV("input_slots", std::move(slots));
  out.pushKV("outputs", std::move(outputs));
  out.pushKV("fee_ceiling_units", int64_t(amounts.fee));
  out.pushKV("remaining_inputs", int64_t(live - selected.size()));
  out.pushKV("pending_inputs", int64_t(contested));
  out.pushKV("known_recovery_leaves", int64_t(bits.count()));
  out.pushKV("account_recovery_observed", records.account_has_recovery_history || !observations.empty());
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
  const std::string id = placed ? recovery_quote_id(out, bits) : std::string{};
  if (!expected.isNull() && id != ToLower(expected.get_str()))
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_QUOTE_CHANGED: request a fresh quote and review the current batch");
  if (placed)
    out.pushKV("quote_id", id);
  if (reviewed) {
    if (!placed || expected.isNull() || !w.salts)
      throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_BATCH_UNAVAILABLE: obtain a placed recovery quote");
    Tx batch;
    batch.fee = amounts.fee;
    batch.expiry_height = tip + EXPIRY_DELTA_BLOCKS;
    stamp_signing_domain(batch, w.net, tip);
    for (const auto& coin : selected)
      batch.inputs.push_back({coin});
    for (const auto amount : amounts.outputs)
      batch.outputs.push_back({amount, *to, w.salts->next()});
    *reviewed = std::move(batch);
  }
  return out;
}
RPCMethod previewrecoverysweep() {
  return RPCMethod{
      "previewrecoverysweep",
      "Quote one unsigned evacuation batch for a scanned source address. Verify independent control of the destination. "
      "The wallet retains observed recovery indices. Zero known indices cannot establish first use. This quote allocates no leaves and authorizes no spend.",
      {{"source", RPCArg::Type::STR, RPCArg::Optional::NO, "scanned source address"},
       {"destination", RPCArg::Type::STR, RPCArg::Optional::NO, "independently controlled receiving address"},
       {"expected_quote_id",
        RPCArg::Type::STR_HEX,
        RPCArg::Optional::OMITTED,
        "recheck the complete previously reviewed quote"}},
      RPCResult{RPCResult::Type::OBJ,
                "",
                "",
                {{RPCResult::Type::STR, "network", "wallet network"},
                 {RPCResult::Type::NUM, "account", "wallet account"},
                 {RPCResult::Type::STR, "source", "scanned source address"},
                 {RPCResult::Type::NUM, "tip", "quoted block height"},
                 {RPCResult::Type::STR_HEX, "tip_hash", "node block hash at the quoted height"},
                 {RPCResult::Type::NUM, "expiry_height", true, "last eligible inclusion height"},
                 {RPCResult::Type::STR_HEX, "quote_id", true, "ID of the fully placed batch"},
                 {RPCResult::Type::ARR,
                  "input_slots",
                  true,
                  "distinct original slots in input order",
                  {{RPCResult::Type::NUM, "", "slot"}}},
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
                 {RPCResult::Type::BOOL, "account_recovery_observed", "known recovery evidence in this account"},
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
      RPCExamples{HelpExampleCli("previewrecoverysweep", "\"source\" \"destination\"") +
                  HelpExampleCli("previewrecoverysweep", "\"source\" \"destination\" \"quote_id\"")},
      [](const RPCMethod&, const JSONRPCRequest& req) {
        RpcTrace trace{req};
        return current_recovery_quote(EnsureWalletContext(req.context),
                                      req.params[0].get_str(),
                                      req.params[1].get_str(),
                                      req.params[2]);
      }};
}
}
