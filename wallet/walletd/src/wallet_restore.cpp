// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Verify local recovery records and restore an installation from its mnemonic.
#include "wallet_rpc.hpp"
#include "wallet_state_files.hpp"
#include "wallet_vault_store.hpp"
#include "wallet_unlock.hpp"
#include "wallet_scan.hpp"
#include "wallet_log.hpp"
#include "specie/wallet/at_rest.h"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/bip39.h"
#include "specie/wallet/secure_wipe.h"
#include "specie/wallet/wallet_mac.h"
#include "specie/wallet/specie_wallet.h"
#include "specie/wallet/abi.h"
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <sodium.h>
#include <algorithm>

namespace specie::walletd {
using namespace specie::wallet;
namespace sfs = std::filesystem;

struct LocalRestoreState {
  bool verified = false;
  bool failed = false;
  std::string read_error;
};

// A valid MAC identifies records to preserve. Unlock still validates each record's
// format, network and contents before using it. A portable vault belongs to the
// enrolment path and cannot identify the wallet already installed here.
static LocalRestoreState local_restore_state(const WalletContext& w, const Bip39Seed& master) {
  const MarkerSeedFor seed_for = [&](const Path& p) {
    Seed seed{};
    if (specie_derive_seed(master.data(), w.account, p.change, p.index, seed.data()) != 1)
      throw std::runtime_error("cannot derive restore record key");
    return seed;
  };
  LocalRestoreState state;
  const auto bindings = binding_store_seed_matches(w.binding_path, seed_for);
  state.verified = bindings == SeedStoreMatch::Match;
  state.failed = bindings == SeedStoreMatch::Foreign || bindings == SeedStoreMatch::Unreadable;
  if (bindings == SeedStoreMatch::Unreadable)
    state.read_error = "BINDINGS_UNREADABLE: cannot verify bindings.dat; restore the file before importing";

  auto check_record = [&](const sfs::path& path) {
    if (path.empty())
      return;
    std::error_code ec;
    const auto type = sfs::symlink_status(path, ec).type();
    if (type == sfs::file_type::not_found)
      return;
    std::vector<uint8_t> record;
    if (ec || type != sfs::file_type::regular || !read_file(path.string(), record)) {
      state.failed = true;
      if (state.read_error.empty())
        state.read_error = "RESTORE_STATE_UNREADABLE: cannot read " + path.string();
    } else if (wallet_mac_verify_strip(record, seed_for)) {
      state.verified = true;
    } else {
      state.failed = true;
    }
  };
  for (const auto& path : {range_store_path(w),
                           w.highwater_path,
                           w.used_path,
                           w.invoices_path,
                           w.origin_fresh_path,
                           w.recovered_path,
                           w.fence_applied_path,
                           w.vault_synced_path,
                           w.vault_fresh_path,
                           w.backup_pending_path,
                           created_pending_path(w),
                           w.history_path}) {
    check_record(path);
  }
  if (!w.keys_dir.empty() && sfs::exists(w.keys_dir)) {
    check_record(sfs::path(w.keys_dir) / "keychain");
    for (const auto& entry : sfs::directory_iterator(w.keys_dir)) {
      const auto name = entry.path().filename().string();
      if (name.starts_with("tree") && name.size() > 4 && name.find_first_not_of("0123456789_", 4) == std::string::npos)
        check_record(entry.path());
    }
  }
  return state;
}

bool restore_from_mnemonic(WalletContext& w,
                           std::string mnemonic,
                           const std::string& passphrase,
                           std::string& err,
                           bool overwrite,
                           bool sole_device) {
  if (has_recovery_ticket(w.keys_dir)) {
    secure_wipe(mnemonic);
    err = "RECOVERY_ONLY: ordinary restore cannot replace a disaster recovery wallet";
    return false;
  }
  if (has_handoff_receiver_ticket(w.keys_dir)) {
    secure_wipe(mnemonic);
    err = "HANDOFF_AWAITING_ACTIVATION: ordinary restore cannot replace a prepared receiver";
    return false;
  }
  mnemonic = specie::wallet::bip39_canonicalize(mnemonic);
  ScopeWipe wipe_mnemonic(mnemonic);
  if (!specie::wallet::bip39_validate(mnemonic)) {
    sodium_memzero(mnemonic.data(), mnemonic.size());
    err = "invalid recovery phrase (unknown word or bad checksum)";
    return false;
  }
  std::vector<uint8_t> payload{'M'};
  payload.insert(payload.end(), mnemonic.begin(), mnemonic.end());
  ScopeWipe wipe_payload(payload);
  specie::wallet::Bip39Seed master = specie::wallet::bip39_to_seed(mnemonic);
  specie::wallet::ScopeWipe wipe_master(master);
  const VaultScope restore_scope{seed_fingerprint(master), w.net, w.account};
  const auto state = local_restore_state(w, master);
  const bool sealed_wallet = has_state_file(w.seed_path);
  const bool prior_wallet_exists = sealed_wallet || state.verified || state.failed || datadir_has_history(w);
  std::optional<bool> sealed_match;
  if (sealed_wallet) {
    if (auto blob = at_rest_read(w.seed_path, passphrase)) {
      ScopeWipe wipe_blob(*blob);
      if (!blob->empty() && blob->front() == 'R') {
        err = "RECOVERY_ONLY: ordinary restore cannot replace the sealed recovery wallet";
        return false;
      }
      if (!blob->empty() && blob->front() == 'H') {
        err = "HANDOFF_AWAITING_ACTIVATION: ordinary restore cannot replace a sealed receiver";
        return false;
      }
      if (auto installed = seed_from_blob(*blob, nullptr)) {
        ScopeWipe wipe_installed(*installed);
        sealed_match = *installed == master;
      }
    }
  }
  if ((state.verified && sealed_match == false) || (state.failed && (state.verified || sealed_match == true))) {
    err = "RESTORE_STATE_CONFLICT: wallet records disagree or could not all be verified with this phrase; "
          "preserve this directory and restore from a consistent backup";
    return false;
  }
  if (!state.read_error.empty())
    throw JSONRPCError(RPC_MISC_ERROR, state.read_error);
  bool enrol_from_vault = false;
  // A copied vault is independent of any wallet already sealed in this directory.
  // Enrolment preserves local state and can resume after an interrupted import.
  const auto keys = sfs::path(w.keys_dir);
  const bool ticket = !keys.empty() && has_state_file((keys / "device.ticket").string());
  const bool pending_import = !sealed_wallet && ticket && has_state_file(restore_pending_path(w));
  // Preserving a cursor does not grant the whole signing tree to a new device.
  const bool installed_device =
      ticket || has_state_file(range_store_path(w)) || (!keys.empty() && has_state_file((keys / "device_id").string()));
  const bool resume_device = state.verified && installed_device && !pending_import;
  if (!resume_device && !sole_device && !sealed_wallet && (!prior_wallet_exists || state.verified || pending_import) &&
      !keys.empty() && !w.signing_installation().empty()) {
    const auto path = sfs::path(w.keys_dir).parent_path() / "vault.bin";
    auto key = derive_vault_key(master);
    ScopeWipe wipe_key(key);
    try {
      enrol_from_vault = has_enrolment_vault(path, key, restore_scope);
    } catch (const std::exception& e) {
      err = e.what();
      return false;
    }
  }
  // A fingerprint alone can protect files from deletion, but grants no signing authority.
  const bool unmatched = !state.verified && sealed_match != true && !enrol_from_vault;
  const bool replace_local_state = unmatched && (sealed_match == false || !seed_fp_matches(w, master));
  const bool need_overwrite = unmatched && prior_wallet_exists && !overwrite;
  const bool need_sole = !resume_device && !enrol_from_vault && !sole_device;
  if (need_overwrite || need_sole) {
    sodium_memzero(payload.data(), payload.size());
    sodium_memzero(mnemonic.data(), mnemonic.size());
    err.clear();
    if (need_overwrite)
      err += "IMPORT_OVERWRITE_NOT_ARMED: existing wallet state could not be matched to this phrase. Restoring this "
             "phrase will PERMANENTLY overwrite it — any funds in it that you have not backed up become "
             "unrecoverable. A single mistyped word can pass the checksum yet decode to a different wallet, "
             "so double-check the phrase. Back up the existing wallet first (exportmnemonic), then pass "
             "overwrite=true to confirm.";
    if (need_sole)
      err += std::string(need_overwrite ? " " : "") +
             "SECOND_DEVICE_UNCONFIRMED: restoring this phrase will make this device claim the whole signing "
             "tree. That is safe ONLY if this is the ONLY device holding this recovery phrase. If the phrase "
             "is also loaded on another device, do NOT restore here — enrol this device from that one, or "
             "import that device's backup vault, so the two never sign the same keys (which would be theft). "
             "If this is your only device, pass sole_device=true to confirm.";
    return false;
  }
  try {
    if (const auto dir = w.signing_installation(); !dir.empty())
      reserve_wallet_network(dir, master, w.net, replace_local_state ? "" : w.keys_dir);
  } catch (const std::exception& e) {
    err = e.what();
    sodium_memzero(payload.data(), payload.size());
    sodium_memzero(mnemonic.data(), mnemonic.size());
    return false;
  }
  std::error_code ec;
  if (!resume_device && !enrol_from_vault && !w.recovered_path.empty()) {
    try {
      specie::wallet::atomic_write(restore_pending_path(w), std::vector<uint8_t>{'1'});
    } catch (const std::exception& e) {
      sodium_memzero(payload.data(), payload.size());
      sodium_memzero(mnemonic.data(), mnemonic.size());
      err = std::string("RESTORE_INTENT_FAILED: could not record the restore before touching the wallet: ") + e.what();
      return false;
    }
  }
  if (replace_local_state) {
    if (!w.keys_dir.empty()) {
      sfs::remove(handoff_stage_path(w.keys_dir));
      std::filesystem::remove(range_store_path(w));
      std::filesystem::remove(sfs::path(w.keys_dir) / "device_id");
      std::filesystem::remove(sfs::path(w.keys_dir) / "device.ticket");
      w.device_id.clear();
    }
    std::filesystem::remove(std::filesystem::path(w.keys_dir) / "keychain", ec);
    if (!w.watchonly_path.empty())
      std::filesystem::remove(w.watchonly_path, ec);
    if (!w.binding_path.empty())
      std::filesystem::remove(w.binding_path, ec);
    w.vault_replica_expected = false;
    w.vault_directory.reset();
    if (!w.vault_location_path.empty())
      sfs::remove(w.vault_location_path);
    w.vault_path = (sfs::path(w.keys_dir).parent_path() / "vault.bin").string();
    std::vector<uint8_t> existing_vault;
    if (read_file_status(w.vault_path, existing_vault) == ReadStatus::Ok &&
        !Vault::open(derive_vault_key(master), restore_scope, existing_vault)) {
      MarkerSeedFor seed_for = [&](const Path& p) {
        Seed s{};
        if (specie_derive_seed(master.data(), w.account, p.change, p.index, s.data()) != 1)
          throw std::runtime_error("cannot derive restore record key");
        return s;
      };
      std::vector<uint8_t> data{uint8_t(w.net), 1, 0};
      const auto ranges = Vault::encode_ranges({}, {});
      data.insert(data.end(), ranges.begin(), ranges.end());
      marker_frame_write(range_store_path(w), RANGE_LOCATION_MAGIC, data, seed_for);
    }
    if (!w.vault_synced_path.empty())
      std::filesystem::remove(w.vault_synced_path, ec);
    w.vault_synced = false;
    for (std::filesystem::directory_iterator it(w.keys_dir, ec), end; it != end; it.increment(ec)) {
      const std::string fn = it->path().filename().string();
      if (fn.rfind("tree", 0) == 0)
        std::filesystem::remove(it->path(), ec);
    }
    if (!w.used_path.empty())
      std::filesystem::remove(w.used_path, ec);
    w.used_coins.clear();
    if (!w.invoices_path.empty()) {
      std::filesystem::remove(w.invoices_path, ec);
      std::error_code ex;
      if (std::filesystem::exists(w.invoices_path, ex))
        throw JSONRPCError(
            RPC_MISC_ERROR,
            "WIPE_FAILED: could not delete the seed-keyed invoices.dat for the seed change; refusing to seal "
            "the new seed (it would brick every future unlock). Fix the file's permissions and retry.");
    }
    w.paid_invoices.clear();
    if (!w.recovered_path.empty())
      std::filesystem::remove(w.recovered_path, ec);
    w.recovered_height = -1;
    if (!w.origin_fresh_path.empty())
      std::filesystem::remove(w.origin_fresh_path, ec);
    clear_backup_pending(w);
    if (!w.pending_dir.empty())
      for (std::filesystem::directory_iterator it(w.pending_dir, ec), end; it != end; it.increment(ec))
        std::filesystem::remove(it->path(), ec);
    w.ranges.clear();
    w.frozen_branches.clear();
    if (const std::string fp = seed_fp_path(w); !fp.empty())
      std::filesystem::remove(fp, ec);
    if (!w.highwater_path.empty()) {
      std::filesystem::remove(w.highwater_path, ec);
      std::error_code ex;
      if (std::filesystem::exists(w.highwater_path, ex))
        throw JSONRPCError(
            RPC_MISC_ERROR,
            "WIPE_FAILED: could not delete the seed-keyed keys/highwater for the seed change; refusing to "
            "seal the new seed (it would brick every future unlock). Fix the file's permissions and retry.");
    }
    w.highwater = specie::wallet::HighWater{};
    if (w.tracker)
      w.tracker->reset();
    if (!w.fence_applied_path.empty())
      std::filesystem::remove(w.fence_applied_path, ec);
    w.restore_fence_applied = false;
  } else if (resume_device) {
    wlog(LogLevel::Info,
         "importmnemonic",
         "same-seed re-import — preserving used-key freeze, bindings, cursors, and vault (no wipe)");
  }
  if (replace_local_state)
    specie::wallet::at_rest_write(w.seed_path, passphrase, payload);
  sodium_memzero(mnemonic.data(), mnemonic.size());
  auto unlock_seed = master;
  ScopeWipe wipe_unlock(unlock_seed);
  const auto registration = enrol_from_vault ? DeviceRegistration::Enrol
                            : sole_device    ? DeviceRegistration::Reclaim
                                             : DeviceRegistration::Open;
  if (!unlock_seed_wallet(w, unlock_seed, err, registration))
    return false;
  const bool reclaim = w.installation_device && w.installation_device->reclaiming;
  try {
    if (reclaim) {
      // A backup may carry a valid fence and vault checkpoint from before the move.
      // Recompute the Tier-2 fence and cool-down for this transfer before publishing it.
      w.provenance_unknown = true;
      w.restore_fence_applied = false;
      w.vault_synced = false;
      scan_wallet(w, true);
      if (!w.vault_synced_path.empty())
        sfs::remove(w.vault_synced_path);
      sync_directory(sfs::path(w.recovered_path).parent_path().string());
    }
    if (!replace_local_state)
      specie::wallet::at_rest_write(w.seed_path, passphrase, payload);
    if (reclaim)
      finish_wallet_reclaim(*w.installation_device, w.keys_dir, master, w.net);
  } catch (const UniValue& e) {
    wallet_lock(w);
    err = e["message"].get_str();
    return false;
  } catch (const std::exception& e) {
    wallet_lock(w);
    err = e.what();
    return false;
  }
  if (!reclaim && !resume_device) {
    const int64_t tip = current_tip(w);
    if (tip >= 0) {
      w.recovered_height = tip;
      persist_recovered(w);
    }
    if (!w.origin_fresh_path.empty()) {
      std::error_code ec2;
      std::filesystem::remove(w.origin_fresh_path, ec2);
    }
    if (tip < 0)
      w.provenance_unknown = true;
  }
  wlog(LogLevel::Info,
       "importmnemonic",
       resume_device ? "wallet re-imported (same seed; safety state preserved) + unlocked"
                     : "wallet restored from recovery phrase + unlocked");
  return true;
}
}
