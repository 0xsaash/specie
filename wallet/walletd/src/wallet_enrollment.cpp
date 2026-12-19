// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet device range ownership, enrollment, and durable assignment.
#include "wallet_enrollment.hpp"
#include "wallet_rpc.hpp"
#include "wallet_state_files.hpp"
#include "wallet_log.hpp"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <algorithm>

namespace specie::walletd {
using namespace specie::wallet;

std::set<uint32_t> frozen_branches_of(const WalletContext& w) {
  std::set<uint32_t> out = w.signer ? w.signer->frozen_branches() : std::set<uint32_t>{};
  out.insert(w.frozen_branches.begin(), w.frozen_branches.end());
  for (size_t i = 0; i < w.ranges.size(); ++i)
    for (size_t j = i + 1; j < w.ranges.size(); ++j)
      if (specie::wallet::ranges_conflict(w.ranges[i], w.ranges[j]))
        out.insert(w.ranges[i].change);
  return out;
}

std::vector<specie::wallet::RangeRecord> usable_ranges(const WalletContext& w) {
  const std::set<uint32_t> frozen = frozen_branches_of(w);
  if (frozen.empty())
    return w.ranges;
  std::vector<specie::wallet::RangeRecord> out;
  for (const auto& r : w.ranges)
    if (!frozen.count(r.change))
      out.push_back(r);
  return out;
}

bool single_device_topology(const WalletContext& w, uint64_t tip) {
  if (restore_tier(w) == 2 && settle_blocks_left(w, tip) > 0)
    return false;
  if (w.ranges.empty())
    return true;
  bool held0 = false, held1 = false;
  for (const auto& r : w.ranges) {
    if (r.device_id != w.device_id)
      return false;
    if (r.range.lo != 0 || r.range.hi != specie::wallet::LEAF_CAPACITY)
      return false;
    if (r.change == 0)
      held0 = true;
    else if (r.change == 1)
      held1 = true;
  }
  return held0 && held1;
}

bool ensure_device_enrolled(WalletContext& w, bool previously_enrolled) {
  using specie::wallet::LeafRange;
  using specie::wallet::RangeRecord;
  const std::set<uint32_t> frozen = frozen_branches_of(w);
  if (!frozen.empty()) {
    std::string br;
    for (uint32_t b : frozen)
      br += (br.empty() ? "" : ",") + std::to_string(b);
    wlog(
        LogLevel::Info,
        "vault",
        "*** BRANCH FROZEN *** branch(es) " + br +
            " carry overlapping leaf-range claims — signing there is frozen "
            "and this device will NOT self-enrol: a frozen branch is not an un-enrolled one. Resolve the conflict from "
            "the enrolled devices; do NOT restore the seed and sign.");
    return false;
  }
  auto held = [&](uint32_t br) {
    for (const auto& r : w.ranges)
      if (r.change == br && r.device_id == w.device_id)
        return true;
    return false;
  };
  const bool have_both = held(0) && held(1);
  if (have_both)
    return true;
  if (!w.ranges.empty()) {
    wlog(LogLevel::Info,
         "vault",
         "*** NOT ENROLLED *** this device holds no leaf range for every branch, and other devices "
         "are enrolled — refusing to sign under an unassigned range (wr:multidevice). Enrol this "
         "device from an enrolled one; do NOT restore the seed and sign.");
    return false;
  }
  if (previously_enrolled)
    throw std::runtime_error("missing recorded signing ranges for an existing wallet");
  for (uint32_t branch = 0; branch < 2; ++branch)
    for (const uint32_t index : w.km->allocated_indices(branch))
      if (w.km->tree_for(branch, index).cursor() != 0)
        throw std::runtime_error("missing recorded signing ranges for an existing signing tree");
  wlog(LogLevel::Info,
       "vault",
       "*** WHOLE-TREE SELF-ENROL *** device " + w.device_id +
           " is claiming the ENTIRE leaf tree "
           "([0, 2^H) on both branches) — no other device's range was visible. This is SAFE ONLY if this is the "
           "only device holding this seed. If you also loaded this recovery phrase on another device, STOP: "
           "enrol this device from that one (or import its vault) instead — concurrent signing would disclose keys.");
  for (uint32_t br = 0; br <= 1; br++)
    w.ranges.push_back(RangeRecord{w.device_id, br, LeafRange{0, specie::wallet::LEAF_CAPACITY}});
  store_ranges(w);
  autosave_vault(w, false, true);
  return true;
}

void save_range_assignment(WalletContext& w, bool checkpoint) {
  try {
    store_ranges(w);
    autosave_vault(w, checkpoint, true);
  } catch (...) {
    wallet_lock(w);
    throw;
  }
}

std::vector<specie::wallet::RangeGrant> enroll_device(WalletContext& w, const std::string& peer, uint64_t leaves) {
  if (w.signer && w.signer->recovery_destination())
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_ONLY: a recovery wallet cannot grant signing ranges");
  if (peer == w.device_id)
    throw JSONRPCError(RPC_INVALID_PARAMETER, "refusing to enrol THIS device: a device may not assign itself a range");
  std::vector<specie::wallet::RangeGrant> grants;
  if (const std::set<uint32_t> frozen = frozen_branches_of(w); !frozen.empty()) {
    std::string br;
    for (uint32_t b : frozen)
      br += (br.empty() ? "" : ",") + std::to_string(b);
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "enrolment refused: branch(es) " + br +
                           " carry overlapping leaf-range "
                           "claims and are FROZEN — a frozen branch cannot grant (reuse may already have occurred)");
  }
  const std::vector<specie::wallet::RangeRecord> usable = usable_ranges(w);
  try {
    for (uint32_t br = 0; br <= 1; br++) {
      uint64_t next = w.signer->next_leaf_for(br, 0);
      for (uint32_t idx : w.km->allocated_indices(br))
        if (idx != 0)
          next = std::max(next, w.signer->next_leaf_for(br, idx));
      grants.push_back(specie::wallet::carve_range(usable, w.device_id, peer, br, next, leaves));
    }
  } catch (const std::exception& e) {
    throw JSONRPCError(RPC_WALLET_ERROR, std::string("enrolment refused: ") + e.what());
  }
  for (const auto& g : grants)
    w.ranges.push_back(g.grantee);
  save_range_assignment(w, true);
  if (!frozen_branches_of(w).empty())
    throw JSONRPCError(RPC_WALLET_ERROR,
                       "Enrolment claims recorded locally and in the vault. Conflicting claims were found in the "
                       "replica. Signing is FROZEN on the affected branches.");
  return grants;
}

bool vault_replica_fresh(int64_t vault_sync_height, uint64_t tip) {
  return vault_sync_height >= 0 && tip <= uint64_t(vault_sync_height) + specie::wallet::FRESHNESS_WINDOW_W;
}
}
