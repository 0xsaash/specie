// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Determine which coins the wallet can select and release expired input freezes.
#include "wallet_state_files.hpp"
#include "specie/wallet/recovery_scan.h"
#include "wallet_scan.hpp"
#include "wallet_coins.hpp"

#include "wallet_log.hpp"
#include "wallet_replay.hpp"
#include "wallet_rpc.hpp"
#include "wallet_spend.hpp"

#include <crypto/hex_base.h>
#include <rpc/protocol.h>
#include <rpc/request.h>

#include <algorithm>
#include <iterator>
#include <map>
#include <set>
#include <string>

namespace specie::walletd {
using namespace specie::wallet;

const char* const RECOVERY_WARNING =
    "RECOVERY_RISK (withheld-signature residual): one or more inputs predate this wallet's restore from a "
    "recovery phrase and are NOT cleared by a binding vault (Tier-2 restore). If you ever spent such a coin "
    "on a previous device and that spend did not confirm before you restored, re-spending it now supplies "
    "the second signature that completes a forgery — theft. No check proves safety: a withheld signature is "
    "not circulating, so its absence from mempools/history is not evidence of absence. Consolidating a "
    "suspect coin after the cool-down is a bounded race, not a safe operation — use a generous fee at low "
    "congestion, watch for a competing spend of the same input (its appearance CONFIRMS disclosure), and "
    "know that once your consolidation confirms to depth the withheld material dies permanently. Importing "
    "your binding vault (Tier-1) clears coins whose keys provably never signed. Coins received after the "
    "restore are unaffected. "
    "IMPORTANT — this all trusts your node's view of the chain: the fence, floor, and mempool checks come from "
    "one node, so if that node is not showing you the real chain, spending a pre-restore coin can reuse an "
    "already-consumed key. Before you arm a pre-restore spend on a high-value wallet, verify your node's chain "
    "independently (the Reserve Verification page, or a block explorer for your balance/history at a recent "
    "height). A wallet talking to your own trusted, fully-synced node is not exposed to this.";

bool coin_pre_recovery(const WalletContext& w, uint64_t coin_height) {
  return w.recovered_height >= 0 && int64_t(coin_height) <= w.recovered_height;
}
static bool coin_settling(const WalletContext& w, uint64_t coin_height, uint64_t tip) {
  return coin_pre_recovery(w, coin_height) && tip < uint64_t(w.recovered_height) + RECOVERY_SETTLE_BLOCKS;
}
int64_t settle_blocks_left(const WalletContext& w, uint64_t tip) {
  const int64_t target = w.recovered_height + int64_t(RECOVERY_SETTLE_BLOCKS);
  return tip < uint64_t(target) ? target - int64_t(tip) : 0;
}
bool coin_vault_cleared(const WalletContext& w, const Coin& c) {
  if (!w.vault_synced || !w.signer || !w.km)
    return false;
  auto p = w.km->locate_owner(c.owner);
  return p && !w.signer->is_address_used(p->first, p->second);
}
bool coin_quarantined(const WalletContext& w, const Coin& c, uint64_t tip) {
  return coin_settling(w, c.height, tip) && !coin_vault_cleared(w, c);
}
bool coin_unlocking(const Coin& c, uint64_t tip) {
  return !c.confirmed(tip, CONFIRM_DEPTH_D);
}
const char* listcoins_status(const Coin& c, uint64_t tip, bool maturing, bool settling, bool committed) {
  if (maturing)
    return "maturing";
  if (settling)
    return "settling";
  if (committed)
    return "in_flight";
  return coin_unlocking(c, tip) ? "unlocking" : "spendable";
}
SpendableSplit split_spendable(const WalletContext& w, const std::vector<Coin>& spendable, uint64_t tip) {
  SpendableSplit s;
  for (const auto& c : spendable) {
    s.spendable += c.amount;
    if (coin_quarantined(w, c, tip))
      s.settling += c.amount;
  }
  return s;
}
bool coin_warns_withheld(const WalletContext& w, const Coin& c) {
  return coin_pre_recovery(w, c.height) && !coin_vault_cleared(w, c);
}
bool spends_withheld_risk(const WalletContext& w, const Tx& tx) {
  for (const auto& in : tx.inputs)
    if (coin_warns_withheld(w, in.coin))
      return true;
  return false;
}

bool coin_bound_in_replay(const WalletContext& w, const Hash& commitment) {
  return w.signer &&
         w.signer->has_input_reservation(commitment, settled_expiry_height(w.highwater.last_scanned_height));
}

bool coin_committed(const WalletContext& w, const Coin& c) {
  if (w.km && w.signer) {
    auto owner = w.km->locate_owner(c.owner);
    if (owner && w.signer->owner_conflicted(owner->first, owner->second))
      return true;
  }
  return w.pending_spends.count(c.commitment) != 0 || w.used_coins.count(c.commitment) != 0 ||
         coin_bound_in_replay(w, c.commitment);
}

std::set<Hash> conflicted_owner_coins(const std::vector<Coin>& coins,
                                      const KeyManager& km,
                                      const std::set<std::pair<uint32_t, uint32_t>>& owners) {
  std::set<Hash> matches;
  for (const auto& coin : coins) {
    const auto path = km.locate_owner(coin.owner);
    if (path && owners.contains(*path))
      matches.insert(coin.commitment);
  }
  return matches;
}

static std::set<Hash> conflicted_owner_coins(const WalletContext& w) {
  if (!w.signer || !w.tracker || !w.km)
    return {};
  const auto owners = w.signer->frozen_owners();
  return owners.empty() ? std::set<Hash>{} : conflicted_owner_coins(w.tracker->coins(), *w.km, owners);
}

std::vector<Hash> reconcile_conflicted_coins(WalletContext& w) {
  const auto frozen = conflicted_owner_coins(w);
  std::vector<Hash> added;
  std::set_difference(frozen.begin(),
                      frozen.end(),
                      w.used_coins.begin(),
                      w.used_coins.end(),
                      std::back_inserter(added));
  if (!added.empty()) {
    auto updated = w.used_coins;
    updated.insert(added.begin(), added.end());
    persist_used(w, updated);
    w.used_coins.swap(updated);
  }
  return added;
}

std::vector<Coin> exclude_pending(std::vector<Coin> coins, const WalletContext& w) {
  std::map<Hash, size_t> available;
  for (const auto& coin : coins)
    ++available[coin.commitment];
  std::set<Hash> incomplete;
  for (const auto& [commitment, count] : available)
    if (w.tracker && count != w.tracker->live_count(commitment))
      incomplete.insert(commitment);
  coins.erase(std::remove_if(coins.begin(),
                             coins.end(),
                             [&](const Coin& c) { return incomplete.count(c.commitment) || coin_committed(w, c); }),
              coins.end());
  return coins;
}

std::vector<Coin> unattended_pool(const WalletContext& w, uint64_t tip) {
  std::vector<Coin> pool = w.tracker->spendable(tip);
  pool.erase(std::remove_if(pool.begin(),
                            pool.end(),
                            [&](const Coin& c) { return coin_quarantined(w, c, tip) || coin_warns_withheld(w, c); }),
             pool.end());
  return exclude_pending(pool, w);
}

size_t release_expired_freezes(WalletContext& w, uint64_t tip) {
  if (!w.signer || !w.tracker)
    return 0;
  std::map<Hash, uint64_t> latest_expiry;
  auto unprovable = conflicted_owner_coins(w);
  std::set<std::string> dead_txids;
  for (const auto& [path, b] : w.signer->bindings()) {
    (void)path;
    const ReplayBlob& rb = b.replay;
    for (const auto& cin : rb.inputs) {
      if (rb.expiry_height == 0)
        unprovable.insert(cin);
      else {
        auto& e = latest_expiry[cin];
        if (rb.expiry_height > e)
          e = rb.expiry_height;
      }
    }
    if (binding_expired(rb, tip))
      dead_txids.insert(HexStr(b.dig));
  }
  std::vector<Hash> release;
  auto consider = [&](const Hash& c) {
    auto it = latest_expiry.find(c);
    if (it == latest_expiry.end() || unprovable.count(c))
      return;
    if (it->second > settled_expiry_height(tip))
      return;
    if (w.tracker->live_count(c) == 0)
      return;
    release.push_back(c);
  };
  for (const auto& c : w.used_coins)
    consider(c);
  for (const auto& c : w.pending_spends)
    if (!w.used_coins.count(c))
      consider(c);
  for (const auto& txid : dead_txids)
    prune_wire(w, txid);
  if (release.empty())
    return 0;
  for (const auto& c : release) {
    w.used_coins.erase(c);
    w.pending_spends.erase(c);
  }
  persist_used(w);
  wlog(LogLevel::Info,
       "expiry",
       "released " + std::to_string(release.size()) +
           " frozen input(s) whose spend expired >= " + std::to_string(EXPIRY_RELEASE_MARGIN_BLOCKS) +
           " blocks below the synced tip " + std::to_string(tip) + " — re-spendable under a fresh leaf");
  return release.size();
}
void guard_inputs_not_quarantined(const WalletContext& w, const Tx& tx) {
  const int64_t tip = current_tip(w);
  for (const auto& in : tx.inputs) {
    const bool risky = tip >= 0 ? coin_quarantined(w, in.coin, uint64_t(tip))
                                : (coin_pre_recovery(w, in.coin.height) && !coin_vault_cleared(w, in.coin));
    if (risky)
      throw JSONRPCError(
          RPC_WALLET_ERROR,
          std::string("COIN_SETTLING: this coin is under the post-restore cool-down (a pre-restore spend "
                      "of it may still be in flight). Wait for the cool-down to clear or import this seed's vault "
                      "(Tier-1) before spending it.") +
              (tip < 0 ? " [the node tip is unmeasurable, so the cool-down cannot be confirmed cleared —"
                         " refusing rather than risk re-signing a one-time key. This CANNOT be overridden with"
                         " allow_recovery_risk; bring the node online or import the Tier-1 vault]"
                       : ""));
  }
}

void guard_withheld_risk(const WalletContext& w, const Tx& tx, bool armed) {
  if (armed || !spends_withheld_risk(w, tx))
    return;
  throw JSONRPCError(
      RPC_WALLET_ERROR,
      std::string(
          "RECOVERY_RISK_NOT_ARMED: this spend includes a coin that predates a recovery-phrase "
          "restore and is not cleared by a binding vault. Re-spending it can complete a one-time-key forgery if "
          "a prior spend of it is still in flight (theft) — AND the leaf-safety checks that would catch a reused "
          "leaf (restore fence, chain floor) trust your node's chain view, so a dishonest/eclipsing node can hide "
          "the reuse. This is a deliberate, irreversible race — verify your node's chain independently, then pass "
          "allow_recovery_risk=true to proceed on purpose. ") +
          RECOVERY_WARNING);
}

void guard_inputs_no_pending_spend(WalletContext& w, const Tx& tx) {
  if (w.recovered_height < 0)
    return;
  bool any_recovered = false;
  for (const auto& in : tx.inputs)
    if (coin_pre_recovery(w, in.coin.height) && !coin_vault_cleared(w, in.coin)) {
      any_recovered = true;
      break;
    }
  if (!any_recovered)
    return;
  std::set<Hash> spent;
  if (!w.chain)
    throw JSONRPCError(RPC_WALLET_ERROR, "MEMPOOL_UNAVAILABLE: connect to the node before spending a recovered coin.");
  try {
    spent = pending_spend_commitments(*w.chain);
  } catch (const std::exception& e) {
    throw JSONRPCError(RPC_WALLET_ERROR, e.what());
  }
  for (const auto& in : tx.inputs)
    if (coin_pre_recovery(w, in.coin.height) && spent.count(in.coin.commitment))
      throw JSONRPCError(
          RPC_WALLET_ERROR,
          "COIN_QUARANTINED: a spend of this recovered coin is already visible in the node mempool — its "
          "one-time key has signed, so re-signing it would disclose the key (theft). This is definitive "
          "and overrides allow_recovery_risk: wait for that spend to confirm (the coin is then genuinely "
          "spent) rather than racing it.");
}

}
