// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet rescans for seed recovery, mnemonic reclaim, and routine chain reconciliation.
#include "node_tx.hpp"
#include "wallet_scan.hpp"

#include "wallet_rpc.hpp"
#include "wallet_coins.hpp"
#include "wallet_log.hpp"
#include "specie/wallet/recovery_scan.h"

#include <rpc/protocol.h>
#include <rpc/request.h>
#include <univalue.h>

#include <algorithm>
#include <utility>

namespace specie::walletd {
using namespace specie::wallet;

// A locked wallet can scan watched roots. Checkpoint their observations once the seed is available.
bool collect_observed_leaves(const WalletContext& w,
                             const CoinTracker& tracker,
                             HighWater& next,
                             RecoveryLeafMap& observed) {
  if (!w.km)
    return false;
  bool raised = false;
  for (uint32_t change = 0; change <= 1; ++change) {
    const auto ranges = effective_ranges(w.ranges, w.device_id, change);
    for (const auto& [index, owner] : w.km->allocated_roots(change)) {
      if (const auto bits = tracker.observed_recovery_leaves(owner))
        observed[{change, index}] |= *bits;
      const auto floor = tracker.observed_leaf_floor(owner, ranges);
      if (floor && !(w.signer && w.signer->recovery_destination()))
        raised |= next.raise(change, index, floor);
    }
  }
  return raised;
}

void checkpoint_highwater(WalletContext& w, HighWater next) {
  if (w.km && !w.highwater_path.empty()) {
    auto seed_for = [&w](const Path& p) { return w.km->derive_path_seed(p.change, p.index); };
    highwater_store(w.highwater_path, next, seed_for);
  }
  w.highwater = std::move(next);
}

void require_wallet_tip_floor(const WalletContext& w, uint64_t tip) {
  if (w.highwater.last_scanned_height > tip)
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "NODE_REGRESSED: the node tip (" + std::to_string(tip) +
                           ") is below the height the wallet already "
                           "scanned (" +
                           std::to_string(w.highwater.last_scanned_height) +
                           ") — the node rolled back. Refusing "
                           "to sign until it re-syncs past that height (never signing against a shorter chain).");
}

// A recovery fence covers the history of the wallet's network through a synced tip.
static void require_recovery_node(WalletContext& w) {
  if (!w.chain || !w.chain->node_network_synced())
    throw JSONRPCError(RPC_WALLET_ERROR, "NODE_NOT_SYNCED: wait for node sync before restoring the wallet.");
  require_wallet_network(w);
}

static Hash synced_recovery_tip(WalletContext& w) {
  require_recovery_node(w);
  const uint64_t count = w.chain->get_block_count();
  if (!count)
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_UNFENCED: recovery requires block history from genesis.");
  return w.chain->get_block_hash(count - 1);
}

RecoveryResult scan_wallet(WalletContext& w, bool is_restore) {
  const Hash start_hash = is_restore ? synced_recovery_tip(w) : Hash{};
  specie::wallet::ScanRecoveryView view(*w.chain);
  if (is_restore && view.tip_hash() != start_hash)
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_TIP_CHANGED: retry the recovery scan at the new tip.");
  const auto* destination = w.signer && w.signer->recovery_destination() ? &*w.signer->recovery_destination() : nullptr;
  if (destination && w.km->locate_owner(*destination))
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_DESTINATION_OWNED: the destination belongs to this wallet");
  try {
    return apply_wallet_scan(w,
                             is_restore,
                             view,
                             w.km->recover_against(view, g_coinbase_maturity, GAP_LIMIT, destination));
  } catch (const RecoveryDestinationOwned& owned) {
    // Preserve this discovery even though the scan refuses. Quotes and replay also consult the keychain.
    RecoveryResult discovery;
    discovery.touched_roots.emplace(owned.address, *destination);
    try {
      w.km->adopt_recovered(discovery);
    } catch (...) {
      wallet_lock(w);
      throw;
    }
    throw JSONRPCError(RPC_WALLET_ERROR, owned.what());
  }
}

RecoveryResult apply_wallet_scan(WalletContext& w, bool is_restore, const ScanRecoveryView& view, RecoveryResult rr) {
  const uint64_t tip = view.tip_height();
  if (is_restore && !rr.unfenced_spent.empty())
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "RESTORE_UNFENCED: the node did not report a valid leaf_index for a spend of an address this "
                       "wallet owns (a node bug, a pruned node, or an eclipse), so its one-time-key cursor cannot "
                       "be safely fenced. Refusing to enable signing — a cursor left at 0 would re-sign "
                       "already-used leaves and DISCLOSE the key. Point the wallet at a fully-synced, non-pruned "
                       "node and rescan again.");
  bool whole_tree_owned = true;
  for (const auto& rec : w.ranges) {
    if (rec.device_id != w.device_id || rec.range.lo != 0 || rec.range.hi != specie::wallet::LEAF_CAPACITY) {
      whole_tree_owned = false;
      break;
    }
  }
  // On a first vault-less (Tier-2) single-device restore, jump every touched address past
  // leaves that may have signed expired unconfirmed or unbroadcast transactions.
  if (is_restore && !(w.signer && w.signer->recovery_destination()) && !w.vault_synced &&
      (!w.restore_fence_applied || w.provenance_unknown) && whole_tree_owned) {
    size_t strided = 0;
    for (uint32_t change = 0; change <= 1; ++change) {
      const auto it = rr.highest_index.find({w.account, change});
      if (it == rr.highest_index.end())
        continue;
      for (uint32_t idx = 0; idx <= it->second; ++idx) {
        const specie::wallet::FenceKey fk{w.account, change, idx};
        const auto fit = rr.leaf_fence.find(fk);
        const uint64_t base = fit == rr.leaf_fence.end() ? 0 : fit->second;
        rr.leaf_fence[fk] = specie::wallet::tier2_restore_leaf_fence(base);
        ++strided;
      }
    }
    if (strided > 0)
      wlog(LogLevel::Info,
           "rescan",
           "Tier-2 vault-less restore: applied leaf safety stride (+" +
               std::to_string(specie::wallet::TIER2_RESTORE_LEAF_STRIDE) + ") to " + std::to_string(strided) +
               " touched address(es)");
  }
  auto scanned = *w.tracker;
  for (const auto& owner : w.km->all_roots())
    scanned.watch_owner(owner);
  for (const auto& [key, root] : rr.touched_roots)
    scanned.watch_owner(root);
  if (!whole_tree_owned)
    for (const auto& [key, fence] : rr.leaf_fence)
      scanned.watch_owner(w.km->tree_for(key.change, key.index).root());
  scanned.rescan_through(*w.chain, tip);
  const Hash active_hash = is_restore ? synced_recovery_tip(w) : w.chain->get_block_hash(tip);
  if (scanned.scanned_hash_at(tip) != view.tip_hash() || active_hash != view.tip_hash())
    throw JSONRPCError(RPC_WALLET_ERROR, "RESTORE_TIP_CHANGED: retry the recovery scan at the new tip.");
  if (tip < w.highwater.last_scanned_height)
    throw JSONRPCError(RPC_WALLET_ERROR, "NODE_BEHIND: rescan did not reach the saved wallet checkpoint.");
  HighWater next = w.highwater;
  RecoveryLeafMap observed;
  collect_observed_leaves(w, scanned, next, observed);
  for (auto& [key, fence] : rr.leaf_fence) {
    if (w.signer && w.signer->recovery_destination()) {
      // This role discovers addresses and records used bits; it cannot advance an ordinary signer.
      fence = 0;
      continue;
    }
    if (!whole_tree_owned) {
      const auto& owner = w.km->tree_for(key.change, key.index).root();
      const auto ranges = effective_ranges(w.ranges, w.device_id, key.change);
      fence = std::max(scanned.observed_leaf_floor(owner, ranges), view.pending_leaf_floor(owner, ranges));
    }
    next.raise(key.change, key.index, fence);
  }
  next.last_scanned_height = tip;
  next.last_scanned_hash = view.tip_hash();
  try {
    // The tracker deliberately remembers disconnected spends. Report only
    // this scan's evidence, including already allocated roots beyond the gap.
    for (uint32_t branch = 0; branch <= 1; ++branch)
      for (const auto& [index, owner] : w.km->allocated_roots(branch))
        for (auto leaf : view.recovery_leaves(owner))
          rr.observed_recovery_leaves[{w.account, branch, index}].set(leaf - DISASTER_LEAF_BEGIN);
    for (const auto& [key, bits] : rr.observed_recovery_leaves) {
      if (key.account != w.account || key.change > 1)
        throw std::runtime_error("recovery observation belongs to another account or branch");
      observed[{key.change, key.index}] |= bits;
    }
    if (!observed.empty()) {
      if (!w.signer)
        throw std::runtime_error("cannot persist observed recovery leaves without the signing journal");
      w.signer->adopt_bindings({}, observed);
    }
    checkpoint_highwater(w, std::move(next));
    w.km->adopt_recovered(rr);
    persist_watchonly(w);
  } catch (...) {
    wallet_lock(w);
    throw;
  }
  *w.tracker = std::move(scanned);
  reconcile_conflicted_coins(w);
  w.chain_diverged = false;
  w.chain_check_pending = false;
  if (is_restore) {
    if (!w.restore_fence_applied || w.recovered_height < 0) {
      w.recovered_height = std::max(w.recovered_height, int64_t(tip));
      persist_recovered(w);
      persist_fence_applied(w);
      w.restore_fence_applied = true;
      w.provenance_unknown = false;
    }
    wlog(LogLevel::Info,
         "rescan",
         "restore marker armed at height " + std::to_string(w.recovered_height) +
             " — spends of pre-restore coins will warn");
  }
  wlog(LogLevel::Info,
       "rescan",
       "recovered " + std::to_string(rr.spendable.size()) + " coin(s), balance=" + std::to_string(rr.balance) +
           "u to tip " + std::to_string(tip));
  return rr;
}

uint64_t sync_logged(WalletContext& w, std::chrono::milliseconds budget) {
  const uint64_t tip = w.tracker->sync(*w.chain, SYNC_CHUNK_BLOCKS, std::chrono::steady_clock::now() + budget);
  wlog(LogLevel::Debug,
       "scan",
       "body-scan to tip " + std::to_string(tip) + "; coins known=" + std::to_string(w.tracker->coins().size()));
  if (!w.pending_spends.empty())
    for (const auto& c : w.tracker->coins())
      if (c.spent)
        w.pending_spends.erase(c.commitment);
  maybe_mark_recovery_pending(w);
  reconcile_conflicted_coins(w);
  release_expired_freezes(w, tip);
  if (w.chain && w.chain_check_pending) {
    try {
      const specie::wallet::Hash at = w.chain->get_block(w.highwater.last_scanned_height).hash;
      w.chain_check_pending = false;
      if (at != w.highwater.last_scanned_hash) {
        w.chain_diverged = true;
        wlog(LogLevel::Info,
             "scan",
             "NODE_FORKED: the node's block at height " + std::to_string(w.highwater.last_scanned_height) +
                 " is not the block this wallet scanned — signing refused until a rescan re-establishes the record");
      }
    } catch (...) {
    }
  }
  HighWater next = w.highwater;
  RecoveryLeafMap observed;
  const bool raised = collect_observed_leaves(w, *w.tracker, next, observed);
  if (w.signer && !observed.empty())
    w.signer->adopt_bindings({}, observed);
  const bool advanced = tip > next.last_scanned_height && !w.chain_diverged && !w.chain_check_pending;
  if (advanced) {
    next.last_scanned_height = tip;
    if (auto hh = w.tracker->scanned_hash_at(tip))
      next.last_scanned_hash = *hh;
    else
      next.last_scanned_hash = w.chain->get_block(tip).hash;
  }
  if (raised || advanced)
    checkpoint_highwater(w, std::move(next));
  if (advanced && w.km && w.recovered_height < 0 && !w.provenance_unknown)
    persist_origin_fresh(w, false);
  return tip;
}

std::string wallet_network_issue(const WalletContext& w) {
  const NodeStatus status = w.chain ? w.chain->node_status() : NodeStatus{};
  if (!status.known || status.chain.empty())
    return "NODE_CHAIN_UNKNOWN: cannot verify the node's network. Check the node connection and retry.";
  const char* expected = node_chain_name(w.net);
  if (status.chain != expected)
    return "NODE_CHAIN_MISMATCH: the node reports chain '" + status.chain + "' but the wallet is configured for '" +
           expected + "'. Connect to the wallet's network.";
  return {};
}

void require_wallet_network(const WalletContext& w) {
  if (const auto issue = wallet_network_issue(w); !issue.empty())
    throw JSONRPCError(RPC_WALLET_ERROR, issue);
}

int64_t current_tip(const WalletContext& w) {
  if (!w.chain)
    return -1;
  try {
    uint64_t c = w.chain->get_block_count();
    return c ? int64_t(c) - 1 : 0;
  } catch (...) {
    return -1;
  }
}

}
