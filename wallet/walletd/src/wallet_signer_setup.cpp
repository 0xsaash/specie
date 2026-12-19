// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Initialize local bindings, enrollment, replica freshness, and leaf floors at unlock.
#include "wallet_rpc.hpp"
#include "wallet_recovery_native.hpp"
#include "wallet_coins.hpp"
#include "wallet_enrollment.hpp"
#include "wallet_scan.hpp"
#include "wallet_spend.hpp"
#include "wallet_state_files.hpp"
#include "wallet_vault_store.hpp"
#include "wallet_log.hpp"
#include "specie/wallet/atomic_file.h"
#include <crypto/hex_base.h>
#include <sodium.h>
#include <algorithm>

namespace specie::walletd {
using namespace specie::wallet;
namespace sfs = std::filesystem;

static bool whole_tree_claim(const RangeRecord& r, const std::string& owner) {
  return r.device_id == owner && r.range.lo == 0 && r.range.hi == LEAF_CAPACITY;
}

static bool backup_needs_refresh(const WalletContext& w, const VaultReplicas& replicas) {
  if (!replicas.own)
    return true;
  const auto journal = w.signer->journal_snapshot();
  const auto& own = replicas.contents.front();
  return own.bindings != journal.bindings || own.recovery_leaves != journal.recovery_leaves ||
         own.freezes.owners != journal.freezes.owners || own.freezes.branches != frozen_branches_of(w) ||
         own.ranges.size() != w.ranges.size();
}

static void adopt_tracker_observations(WalletContext& w) {
  if (!w.tracker)
    return;
  HighWater next = w.highwater;
  RecoveryLeafMap observed;
  const bool raised = collect_observed_leaves(w, *w.tracker, next, observed);
  if (!observed.empty())
    w.signer->adopt_bindings({}, observed);
  if (raised)
    checkpoint_highwater(w, std::move(next));
}

void build_bind_signer(WalletContext& w, uint32_t initial_receive_index, bool require_grants) {
  if (!w.km_store)
    return;
  load_used(w);
  load_invoices(w);
  specie::wallet::KeyManager* kmp = w.km_store.get();
  WalletContext* wp = &w;
  auto seed_for = [kmp](const specie::wallet::Path& p) { return kmp->derive_path_seed(p.change, p.index); };
  if (!w.highwater_path.empty()) {
    if (auto h = specie::wallet::highwater_load(w.highwater_path, seed_for)) {
      w.highwater = *h;
      w.chain_check_pending = (h->last_scanned_hash != specie::wallet::Hash{});
      w.chain_diverged = false;
    }
  }
  const auto destination = w.installation_device ? w.installation_device->recovery_destination : std::nullopt;
  w.signer = std::make_unique<specie::wallet::BindOnceSigner>(
      seed_for,
      w.binding_path,
      destination,
      w.installation_device ? w.installation_device->recovery_head : std::filesystem::path{},
      destination ? wallet::native_recovery_signature : nullptr);
  w.signer->set_tree_provider(
      [kmp](uint32_t change, uint32_t index) -> specie::wallet::XmssTree& { return kmp->tree_for(change, index); },
      [kmp, wp](uint32_t change, uint32_t index, const std::vector<uint8_t>& st) {
        kmp->persist_tree_state(change, index, st);
        const uint64_t cursor = kmp->tree_for(change, index).cursor();
        HighWater next = wp->highwater;
        if (next.raise(change, index, cursor))
          checkpoint_highwater(*wp, std::move(next));
      },
      [kmp](uint32_t change, uint32_t index) {
        const auto& owners = kmp->allocated_roots(change);
        const auto it = owners.find(index);
        if (it != owners.end())
          return it->second;
        // A vault can restore a binding before this address has been rediscovered locally.
        const auto seed = kmp->derive_path_seed(change, index);
        return specie::wallet::XmssTree::owner_root_for_seed(seed);
      });
  if (destination) {
    load_ranges(w);
    if (w.vault_directory)
      throw std::runtime_error("RECOVERY_ONLY: a recovery wallet cannot use a shared vault directory");
    w.vault_path.clear();
    w.vault_synced = false;
    w.vault_replica_expected = false;
    w.vault_sync_height = -1;
    w.device_id = w.installation_device->id;
    if (!w.km->has_root(initial_receive_index))
      w.km->generate(initial_receive_index);
    adopt_tracker_observations(w);
    return;
  }
  if (w.vault_path.empty() && !w.keys_dir.empty())
    w.vault_path = (sfs::path(w.keys_dir).parent_path() / "vault.bin").string();
  const std::string idp = w.keys_dir.empty() ? std::string() : w.keys_dir + "/device_id";
  if (has_state_file(idp) && !has_state_file(range_store_path(w)))
    throw std::runtime_error("local signing-range and vault writer record is missing");
  if (has_state_file(w.vault_location_path))
    throw std::runtime_error("unsupported vault.location file");
  const bool have_range_record = load_ranges(w);
  const bool previously_enrolled = !w.ranges.empty() || !w.vault_sequences.empty() || has_state_file(idp) ||
                                   w.signer->size() != 0 || has_state_file(w.vault_synced_path);
  if (!w.signing_installation().empty() && !w.installation_device)
    throw std::runtime_error("wallet installation identity is unavailable");
  bool save_device_id = w.installation_device.has_value();
  bool changed_ticket = false;
  if (w.installation_device)
    w.device_id = w.installation_device->id;
  else if (w.device_id.empty()) {
    std::vector<uint8_t> raw;
    if (!idp.empty() && specie::wallet::read_file(idp, raw) && !raw.empty()) {
      w.device_id.assign(raw.begin(), raw.end());
    } else {
      std::array<uint8_t, 16> rnd{};
      randombytes_buf(rnd.data(), rnd.size());
      w.device_id = HexStr(rnd);
      save_device_id = !idp.empty();
    }
  }
  const auto local_dir = sfs::path(w.keys_dir).parent_path();
  const auto dir = w.vault_directory && !w.vault_directory->empty() ? sfs::path(*w.vault_directory) : local_dir;
  w.vault_path = (w.vault_directory ? writer_replica(w, dir) : dir / "vault.bin").string();
  if (!sfs::is_directory(dir))
    throw std::runtime_error("configured signing-range vault is missing: " + w.vault_path);
  auto replicas = read_replicas(w, w.vault_path);
  w.vault_replica_expected = replicas.own;
  if (w.installation_device) {
    auto& identity = *w.installation_device;
    if (identity.reclaiming) {
      if (w.highwater_path.empty() || w.recovered_path.empty() || w.fence_applied_path.empty() || !w.tracker)
        throw std::runtime_error("wallet reclaim requires durable recovery state");
      // Preserve the writer ID on immutable claims and bindings. Only a sole
      // whole-tree owner may pass its authority to a new installation ticket.
      auto check_owner = [&](const std::vector<RangeRecord>& records) {
        for (const auto& r : records) {
          if (identity.range_owner.empty())
            identity.range_owner = r.device_id;
          if (!whole_tree_claim(r, identity.range_owner))
            throw std::runtime_error("SOLE_DEVICE_CONFLICT: recorded device grants require enrolment");
        }
      };
      check_owner(w.ranges);
      for (const auto& replica : replicas.contents)
        check_owner(replica.ranges);
      if (identity.range_owner.empty()) {
        std::array<uint8_t, 16> writer{};
        randombytes_buf(writer.data(), writer.size());
        identity.range_owner = HexStr(writer);
      }
    }
    w.device_id = identity.range_owner.empty() ? identity.id : identity.range_owner;
    std::vector<uint8_t> display_id;
    const auto status = read_file_status(idp, display_id);
    if (status == ReadStatus::Unreadable)
      throw std::runtime_error("wallet device_id is unreadable");
    changed_ticket = status != ReadStatus::Ok || std::string(display_id.begin(), display_id.end()) != w.device_id;
    if (identity.primary && status == ReadStatus::Ok && changed_ticket)
      throw std::runtime_error("wallet device_id does not match the registered primary signer");
    if (require_grants || (!identity.primary && !identity.reclaiming)) {
      auto granted = [&](const std::vector<RangeRecord>& records) {
        return !effective_ranges(records, w.device_id, 0).empty() && !effective_ranges(records, w.device_id, 1).empty();
      };
      // An enrolled copy can retain its grants in the authenticated local range record.
      // A new identity needs a grant before autoload may modify the shared replica.
      if (!granted(w.ranges)) {
        if (std::none_of(replicas.contents.begin(), replicas.contents.end(), [&](const auto& replica) {
              return granted(replica.ranges);
            }))
          throw std::runtime_error("DEVICE_ENROLMENT_REQUIRED: enrol device " + w.device_id +
                                   " from an active wallet using enroldevice, place its authenticated vault at " +
                                   w.vault_path +
                                   (require_grants ? " and retry importmnemonic. " : " and retry unlock. ") +
                                   "If this is the only surviving wallet, "
                                   "use importmnemonic with sole_device=true and a synced node to reclaim it.");
      }
    }
  }
  const bool reclaiming = w.installation_device && w.installation_device->reclaiming;
  // A move changes the file's ticket suffix even when a sole-device reclaim keeps its old range owner.
  const bool new_writer = reclaiming || (w.installation_device && !w.installation_device->primary && changed_ticket);
  if (!replicas.own && previously_enrolled && (!new_writer || replicas.contents.empty()))
    throw std::runtime_error("configured signing-range vault is missing: restore this wallet's vault at " +
                             w.vault_path);
  // With no replica, first-time creation still has to write its fresh-origin record.
  if (!replicas.contents.empty())
    load_recovered(w);
  load_vault_synced(w);
  load_vault_fresh(w);
  load_replica_set(w, replicas);
  reconcile_conflicted_coins(w);
  const bool needs_grant = require_grants || (w.installation_device && !w.installation_device->primary && !reclaiming);
  // Enrolment checks every allocated signing tree before issuing the first ranges.
  // Make the initial receive root visible to that check after authenticating the vaults.
  if (!w.km->has_root(initial_receive_index))
    w.km->generate(initial_receive_index);
  if (!ensure_device_enrolled(w, previously_enrolled || needs_grant) && (needs_grant || reclaiming))
    throw std::runtime_error("DEVICE_ENROLMENT_REQUIRED: no usable grant for device " + w.device_id);
  if (reclaiming && !std::all_of(w.ranges.begin(), w.ranges.end(), [&](const RangeRecord& r) {
        return whole_tree_claim(r, w.device_id);
      }))
    throw std::runtime_error("SOLE_DEVICE_CONFLICT: recorded device grants require enrolment");
  adopt_tracker_observations(w);
  if (backup_needs_refresh(w, replicas))
    autosave_vault(w, false, true);
  if (save_device_id) {
    if (!have_range_record)
      store_ranges(w);
    const std::vector<uint8_t> id(w.device_id.begin(), w.device_id.end());
    std::vector<uint8_t> old;
    if (!specie::wallet::read_file(idp, old) || old != id)
      specie::wallet::atomic_write(idp, id);
  }
  {
    WalletContext* wr = &w;
    w.signer->set_device(w.device_id, [wr]() { return usable_ranges(*wr); });
  }
  w.signer->set_freshness([wp]() -> bool {
    int64_t tip = current_tip(*wp);
    if (tip < 0)
      return false;  // unread tip cannot show the replica is within W
    if (wp->vault_sync_height < 0) {
      wp->vault_sync_height = tip;
      persist_vault_fresh(*wp, uint64_t(tip));
      return true;
    }
    if (single_device_topology(*wp, uint64_t(tip))) {
      wp->vault_sync_height = std::max(wp->vault_sync_height, tip);
      return true;
    }
    return vault_replica_fresh(wp->vault_sync_height, uint64_t(tip));
  });
  w.signer->set_floor_provider([wp, kmp](uint32_t change, uint32_t index, bool) -> uint64_t {
    const auto floor = wp->highwater.high_water_for(change, index);
    if (!wp->tracker)
      return floor;
    const auto& owner = kmp->tree_for(change, index).root();
    if (wp->tracker->has_unindexed_spend(owner))
      throw std::runtime_error("Missing or invalid leaf_index for a confirmed wallet spend. Rescan before signing.");
    return std::max(floor,
                    wp->tracker->observed_leaf_floor(owner, effective_ranges(wp->ranges, wp->device_id, change)));
  });
  if (w.installation_device)
    admit_signing_account(*w.installation_device);
}
}
