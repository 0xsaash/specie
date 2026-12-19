// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Select payment inputs, size fees, and construct the unsigned transaction for review and signing.
#include "wallet_payment_plan.hpp"

#include "node_tx.hpp"
#include "wallet_coins.hpp"
#include "wallet_log.hpp"
#include "wallet_payments.hpp"
#include "wallet_rpc.hpp"
#include "wallet_spend.hpp"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/kdf_derive.h"
#include "specie/wallet/tx_builder.h"

#include <crypto/hex_base.h>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <univalue.h>
#include <util/strencodings.h>

#include <algorithm>
#include <map>
#include <set>
#include <utility>
#include <vector>

namespace specie::walletd {
using namespace specie::wallet;

int64_t payment_units(const UniValue& value) {
  if (value.isNum()) {
    const auto& text = value.getValStr();
    if (text.find_first_of(".eE") == std::string::npos) {
      if (auto units = ToIntegral<int64_t>(text); units && *units >= 0)
        return *units;
    } else {
      int64_t units;
      if (ParseFixedPoint(text, 0, &units) && units >= 0)
        return units;
    }
  }
  throw JSONRPCError(RPC_INVALID_PARAMETER, "payment amount or fee out of range: expected nonnegative whole units");
}

uint64_t required_base_fee(const WalletContext& w) {
  if (!w.chain)
    throw JSONRPCError(RPC_WALLET_ERROR, "BASE_FEE_UNAVAILABLE: no node connection");
  try {
    return w.chain->get_base_fee();
  } catch (const std::exception& e) {
    throw JSONRPCError(RPC_WALLET_ERROR,
                       std::string("BASE_FEE_UNAVAILABLE: cannot read the tip base fee: ") + e.what());
  }
}

std::string coin_selector(const CoinTracker& tracker, const Coin& coin) {
  auto id = HexStr(coin.commitment);
  if (tracker.duplicate_sightings(coin.commitment))
    id += "/" + std::to_string(coin.height) + "/" + std::to_string(coin.tx_position) + "/" + std::to_string(coin.vout);
  return id;
}

static std::vector<Coin> resolve_selection(WalletContext& w, const UniValue& coinsArr, uint64_t tip) {
  std::vector<Coin> all = w.tracker->coins();
  std::map<std::string, std::vector<const Coin*>> by_id;
  std::map<std::string, std::string> instances;
  for (const auto& c : all) {
    auto group = HexStr(c.commitment);
    by_id[group].push_back(&c);
    if (!c.spent)
      instances.emplace(coin_selector(*w.tracker, c), group);
  }
  std::set<std::string> selectors;
  std::set<std::string> groups;
  std::vector<Coin> out;
  for (size_t i = 0; i < coinsArr.size(); ++i) {
    auto id = ToLower(coinsArr[i].get_str());
    if (!selectors.insert(id).second)
      throw JSONRPCError(RPC_INVALID_PARAMETER, "DUPLICATE_COIN: select each coin only once");
    if (auto slot = instances.find(id); slot != instances.end())
      id = slot->second;
    if (!groups.insert(id).second)
      continue;
    auto it = by_id.find(id);
    if (it == by_id.end())
      throw JSONRPCError(RPC_INVALID_PARAMETER, "COIN_NOT_SPENDABLE: unknown coin " + id);
    const auto before = out.size();
    for (const auto* found : it->second) {
      const auto& coin = *found;
      if (coin.spent)
        continue;
      if (w.tracker->live_count(coin.commitment) > 1 && !coin.confirmed(tip, CONFIRM_DEPTH_D))
        throw JSONRPCError(RPC_INVALID_PARAMETER, "TWIN_NOT_READY: wait for every matching coin to confirm.");
      if (found->coinbase && !found->mature(tip))
        throw JSONRPCError(RPC_INVALID_PARAMETER, "COIN_NOT_SPENDABLE: maturing " + id.substr(0, 12) + "…");
      if (!coin.confirmed(tip, CONFIRM_DEPTH_D))
        throw JSONRPCError(RPC_INVALID_PARAMETER, "COIN_NOT_SPENDABLE: waiting for confirmations");
      if (coin_quarantined(w, *found, tip))
        throw JSONRPCError(RPC_INVALID_PARAMETER,
                           "COIN_SETTLING: this reappeared coin is still settling after your wallet restore (" +
                               std::to_string(settle_blocks_left(w, tip)) +
                               " block(s) left) so any in-flight spend of it can "
                               "re-confirm first. It becomes spendable once settled, or immediately if you import your "
                               "binding vault (Tier-1) and it proves the coin never signed.");
      if (coin_committed(w, coin))
        throw JSONRPCError(RPC_INVALID_PARAMETER,
                           "COIN_ALREADY_COMMITTED: this coin is already committed to a transaction; use `rebroadcast` "
                           "to resend that transaction, or select a different coin.");
      out.push_back(*found);
    }
    if (before == out.size())
      throw JSONRPCError(RPC_INVALID_PARAMETER, "COIN_ALREADY_SPENT: " + id);
  }
  if (out.size() > size_t(MAX_INPUTS))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "INPUT_LIMIT: selection including all twins exceeds MAX_INPUTS.");
  return out;
}

Tx plan_tx(WalletContext& w,
           const UniValue& params,
           uint64_t tip,
           const OwnerRoot& recipient,
           std::optional<Salt> invoice_salt) {
  const int64_t amount = payment_units(params[1]);
  if (amount < int64_t(FLOOR_UNITS) || amount > int64_t(A_MAX))
    throw JSONRPCError(RPC_INVALID_PARAMETER, "amount out of range (must be FLOOR..A_MAX units)");
  const UniValue& coinsP = params.size() > 2 ? params[2] : NullUniValue;
  const UniValue& feeP = params.size() > 3 ? params[3] : NullUniValue;

  const auto fee = feeP.isNull() ? std::nullopt : std::optional<uint64_t>(payment_units(feeP));

  TxBuilder builder(*w.salts);
  std::optional<std::pair<uint32_t, uint32_t>> change_path;
  OwnerRoot change_owner;
  if (w.km) {
    auto pc = w.km->peek_change();
    change_owner = pc.owner;
    change_path = {pc.change, pc.index};
  } else
    change_owner = w.pub_active_root ? *w.pub_active_root : OwnerRoot{};
  BuildRequest br{recipient, uint64_t(amount), change_owner, invoice_salt, 0, std::nullopt, tip};
  std::vector<Coin> pool = w.tracker->spendable(tip);
  pool.erase(std::remove_if(pool.begin(), pool.end(), [&](const Coin& c) { return coin_quarantined(w, c, tip); }),
             pool.end());
  pool = exclude_pending(pool, w);
  const uint64_t base_fee = required_base_fee(w);
  try {
    std::vector<Coin> selected;
    if (!coinsP.isNull() && coinsP.isArray() && coinsP.size() > 0) {
      selected = resolve_selection(w, coinsP, tip);
    } else if (fee) {
      br.fee = *fee;
      Tx picked = builder.build(pool, br);
      for (const auto& in : picked.inputs)
        selected.push_back(in.coin);
    } else {
      Tx picked = builder.build_autosized(pool, br, base_fee);
      for (const auto& in : picked.inputs)
        selected.push_back(in.coin);
    }
    const uint64_t min_ceiling = fee_ceiling_for(selected.size(), 2, base_fee);
    br.fee = fee.value_or(min_ceiling);
    if (fee && br.fee < min_ceiling)
      throw JSONRPCError(
          RPC_INVALID_PARAMETER,
          "TIGHT_CEILING: the fee ceiling is below the minimum (" + std::to_string(min_ceiling) + " units for " +
              std::to_string(selected.size()) +
              " inputs at the current base fee) — the node "
              "would reject it as under its base fee, and the already-signed inputs would freeze. Omit the fee "
              "to auto-size, or raise it.");
    if (const std::set<uint32_t> frozen = frozen_branches_of(w); !frozen.empty() && w.km) {
      for (const auto& c : selected)
        if (auto ip = w.km->locate_owner(c.owner); ip && frozen.count(ip->first))
          throw JSONRPCError(
              RPC_WALLET_ERROR,
              "LEAF_RANGE_FROZEN: an input rests on branch " + std::to_string(ip->first) +
                  ", whose leaf-range "
                  "claims in this device's replica OVERLAP (two devices may have signed the same one-time keys), so "
                  "signing there is frozen. Do NOT restore the seed elsewhere and sign; resolve the conflict from "
                  "the enrolled devices.");
    }
    if (w.km && !selected.empty()) {
      if (auto ip = w.km->locate_owner(selected[0].owner)) {
        const uint64_t tx_leaf = w.signer ? w.signer->next_leaf_for(ip->first, ip->second) : ip->second;
        if (change_path)
          br.change_salt = specie::wallet::derive_recipient_salt(w.km->derive_path_seed(ip->first, ip->second),
                                                                 uint32_t(tx_leaf),
                                                                 1);
        if (!br.recipient_salt)
          br.recipient_salt = specie::wallet::derive_recipient_salt(w.km->derive_path_seed(ip->first, ip->second),
                                                                    uint32_t(tx_leaf),
                                                                    0);
      }
    }
    Tx planned = builder.build_from(selected, br);
    specie::walletd::stamp_signing_domain(planned, w.net, tip);
    guard_complete_inputs(w, planned);
    guard_output_collisions(w, planned);
    return planned;
  } catch (const BuildError& e) {
    const std::string m = e.what();
    const bool funds_shortfall = (m == "no coins selected") || m.find("cover") != std::string::npos ||
                                 m.find("insufficient") != std::string::npos;
    if (funds_shortfall) {
      size_t n_total = 0, n_spent = 0, n_unconfirmed = 0, n_maturing = 0, n_unlocking = 0, n_settling = 0,
             n_inflight = 0, n_selectable = 0;
      uint64_t v_settling = 0, v_selectable = 0;
      for (const auto& c : w.tracker->coins()) {
        ++n_total;
        if (c.spent) {
          ++n_spent;
          continue;
        }
        if (c.height > tip) {
          ++n_unconfirmed;
          continue;
        }
        if (!c.confirmed(tip, CONFIRM_DEPTH_D)) {
          if (c.coinbase)
            ++n_maturing;
          else
            ++n_unlocking;
          continue;
        }
        if (coin_quarantined(w, c, tip)) {
          ++n_settling;
          v_settling += c.amount;
          continue;
        }
        if (w.pending_spends.count(c.commitment) || w.used_coins.count(c.commitment) ||
            coin_bound_in_replay(w, c.commitment)) {
          ++n_inflight;
          continue;
        }
        ++n_selectable;
        v_selectable += c.amount;
      }
      wlog(LogLevel::Info,
           "send",
           "INSUFFICIENT: total=" + std::to_string(n_total) + " selectable=" + std::to_string(n_selectable) + "(" +
               std::to_string(v_selectable) + "u)" + " settling=" + std::to_string(n_settling) + "(" +
               std::to_string(v_settling) + "u)" + " maturing=" + std::to_string(n_maturing) +
               " unlocking=" + std::to_string(n_unlocking) + " inflight=" + std::to_string(n_inflight) +
               " spent=" + std::to_string(n_spent) + " unconfirmed=" + std::to_string(n_unconfirmed) +
               (n_settling > 0 && w.recovered_height >= 0
                    ? " (settling clears in " + std::to_string(settle_blocks_left(w, tip)) + " blocks)"
                    : ""));
    }
    if (m == "no coins selected")
      throw JSONRPCError(RPC_WALLET_INSUFFICIENT_FUNDS,
                         "INSUFFICIENT_FUNDS: no spendable coins — fund the wallet first");
    if (m.find("cover") != std::string::npos || m.find("insufficient") != std::string::npos)
      throw JSONRPCError(RPC_WALLET_INSUFFICIENT_FUNDS, std::string("INSUFFICIENT_SELECTION: ") + m);
    throw JSONRPCError(RPC_INVALID_PARAMETER, m);
  }
}

Hash preview_pin_digest(WalletContext& w, const Tx& tx) {
  Tx t = tx;
  t.expiry_height = 1;
  return w.digest(t);
}
}
