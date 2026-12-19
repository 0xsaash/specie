// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Load and persist the single-signer backup vault, and merge passive backup imports for replay and conflict detection.
#include "wallet_vault_store.hpp"
#include "wallet_rpc.hpp"
#include "wallet_coins.hpp"
#include "wallet_spend.hpp"
#include "wallet_scan.hpp"
#include "wallet_state_files.hpp"
#include "wallet_log.hpp"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/wallet_mac.h"
#include "specie/wallet/sha256.h"
#include <crypto/hex_base.h>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <algorithm>

namespace specie::walletd {
using namespace specie::wallet;
namespace sfs = std::filesystem;

static uint64_t last_sequence(const WalletContext& w, const std::string& id) {
  const auto it = w.vault_sequences.find(id);
  return it == w.vault_sequences.end() ? 0 : it->second;
}

static void remember_writer(WalletContext& w, const VaultContent& content) {
  if (content.writer && content.writer->sequence > last_sequence(w, content.writer->device_id)) {
    const auto path = range_store_path(w);
    if (path.empty())
      throw std::runtime_error("vault writer checkpoint has no durable path");
    auto next = w.vault_sequences;
    next[content.writer->device_id] = content.writer->sequence;
    write_range_state(w, next, w.vault_directory);
    w.vault_sequences = std::move(next);
  }
}

static void require_vault_writer(const WalletContext& w) {
  if (w.signer && w.signer->recovery_destination())
    throw std::runtime_error("RECOVERY_ONLY: a recovery wallet cannot write a signing backup");
}

std::vector<uint8_t> seal_writer_snapshot(WalletContext& w, VaultContent& content) {
  require_vault_writer(w);
  auto journal = w.signer->journal_snapshot();
  content.bindings = std::move(journal.bindings);
  content.recovery_leaves = std::move(journal.recovery_leaves);
  content.freezes = std::move(journal.freezes);
  // A range conflict may also be known by the daemon before a signer uses the branch.
  const auto branches = frozen_branches_of(w);
  content.freezes.branches.insert(branches.begin(), branches.end());
  content.ranges = w.ranges;
  const auto last = last_sequence(w, w.device_id);
  if (last == UINT64_MAX)
    throw std::runtime_error("vault writer sequence exhausted");
  VaultWriter writer{w.device_id, last + 1};
  if (w.tracker && w.tracker->last_scanned() >= 0) {
    const auto height = w.tracker->last_scanned();
    if (auto hash = w.tracker->scanned_hash_at(height)) {
      writer.scanned_height = height;
      writer.scanned_hash = *hash;
    }
  }
  content.writer = writer;
  // Reserve the sequence durably before any bytes can leave this device.
  remember_writer(w, content);
  return Vault::seal(w.vault_key, w.vault_scope(), content);
}

// A configured backup folder can hold snapshots for different seeds, accounts, and installations.
static std::string replica_prefix(const WalletContext& w) {
  std::vector<uint8_t> tag{'S', 'P', 'C', 'V', 'F', 'I', 'L', 'E', uint8_t(w.net)};
  wallet_mac_append(tag, marker_seed_for(w));
  return "vault-" + HexStr(std::span(tag).last(WALLET_MAC_LEN)) + "-";
}

sfs::path writer_replica_for(const WalletContext& w, const sfs::path& directory, const std::string& writer_id) {
  if (writer_id.empty())
    throw std::runtime_error("vault writer identity unavailable");
  const auto digest = sha256(reinterpret_cast<const uint8_t*>(writer_id.data()), writer_id.size());
  return directory / (replica_prefix(w) + HexStr(digest) + ".bin");
}

sfs::path writer_replica(const WalletContext& w, const sfs::path& directory) {
  const auto& id = w.installation_device ? w.installation_device->id : w.device_id;
  return writer_replica_for(w, directory, id);
}

std::optional<VaultContent> read_own_vault(const WalletContext& w, const sfs::path& own) {
  const auto type = sfs::symlink_status(own).type();
  if (type == sfs::file_type::not_found)
    return std::nullopt;
  std::vector<uint8_t> bytes;
  if (type != sfs::file_type::regular || read_file_status(own.string(), bytes) != ReadStatus::Ok)
    throw std::runtime_error("signing-range vault is unreadable: " + own.string());
  auto content = Vault::open(w.vault_key, w.vault_scope(), bytes);
  if (!content)
    throw std::runtime_error("signing-range vault is unreadable or unauthenticated: " + own.string());
  return content;
}

static size_t adopt_vault_payments(WalletContext& w, const VaultContent& merged) {
  const size_t added = w.signer->adopt_bindings(merged.bindings, merged.recovery_leaves);
  if (added)
    recover_paid_from_bindings(w);
  return added;
}

static auto merge_and_freeze(WalletContext& w,
                             VaultContent& local,
                             const VaultContent& incoming,
                             std::vector<RangeConflict>& ranges,
                             std::vector<Hash>* frozen_coins = nullptr) {
  try {
    auto conflicts = Vault::merge(local, incoming, &ranges);
    w.signer->freeze_conflicts(local.freezes.branches, local.freezes.owners);
    auto added = reconcile_conflicted_coins(w);
    if (frozen_coins)
      *frozen_coins = std::move(added);
    return conflicts;
  } catch (const VaultReplayConflict& error) {
    w.signer->freeze_conflicts(error.freezes.branches, error.freezes.owners);
    if (!error.recovery_leaves.empty())
      w.signer->adopt_bindings({}, error.recovery_leaves);
    reconcile_conflicted_coins(w);
    throw;
  }
}

void load_own_vault(WalletContext& w, const VaultContent& disk) {
  VaultContent local;
  local.bindings = w.signer->bindings();
  local.recovery_leaves = w.signer->recovery_leaves();
  local.ranges = w.ranges;
  std::vector<RangeConflict> range_conflicts;
  const auto conflicts = merge_and_freeze(w, local, disk, range_conflicts);
  (void)adopt_vault_payments(w, local);
  if (w.ranges.size() != local.ranges.size()) {
    w.ranges = std::move(local.ranges);
    store_ranges(w);
  }
  remember_writer(w, disk);
  if (!range_conflicts.empty() || !conflicts.empty())
    wlog(LogLevel::Info, "vault", "Conflicting vault claims or bindings found; affected branches or owners frozen");
}

void refresh_signing_replicas(WalletContext& w) {
  if (w.signer && w.signer->recovery_destination())
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_ONLY: ordinary and end-of-life spending are disabled");
  if (!w.signer || !w.vault_replica_expected)
    return;
  const auto own = read_own_vault(w, w.vault_path);
  if (!own)
    throw std::runtime_error("configured signing-range vault is missing: " + w.vault_path);
  load_own_vault(w, *own);
}

static std::vector<uint8_t> seal_vault_merged(WalletContext& w, const std::string& path, bool selecting = false) {
  std::vector<VaultContent> sources;
  if (auto target = read_own_vault(w, path))
    sources.push_back(std::move(*target));
  else if (path == w.vault_path && w.vault_replica_expected)
    throw std::runtime_error("configured signing-range vault is missing: " + path);
  if (selecting && path != w.vault_path && w.vault_replica_expected) {
    auto source = read_own_vault(w, w.vault_path);
    if (!source)
      throw std::runtime_error("configured signing-range vault is missing: " + w.vault_path);
    sources.push_back(std::move(*source));
  }
  VaultContent content;
  for (const auto& backup : sources) {
    load_own_vault(w, backup);
    content.pending_allocs.insert(content.pending_allocs.end(),
                                  backup.pending_allocs.begin(),
                                  backup.pending_allocs.end());
  }
  std::sort(content.pending_allocs.begin(), content.pending_allocs.end());
  content.pending_allocs.erase(std::unique(content.pending_allocs.begin(), content.pending_allocs.end()),
                               content.pending_allocs.end());
  return seal_writer_snapshot(w, content);
}

static void freeze_on_conflicts(WalletContext& w,
                                const std::vector<specie::wallet::RangeConflict>& rconf,
                                const char* where) {
  for (const auto& c : rconf) {
    wlog(LogLevel::Info,
         "vault",
         std::string("*** LEAF-RANGE CONFLICT *** (") + where + ") branch " + std::to_string(c.change) + ": " +
             c.device_a + " and " + c.device_b +
             " claim overlapping intervals — signing on this branch is "
             "FROZEN; reuse may already have occurred");
    w.frozen_branches.insert(c.change);
  }
}

bool vault_is_own_replica(const WalletContext& w, const std::vector<uint8_t>& blob) {
  const auto content = Vault::open(w.vault_key, w.vault_scope(), blob);
  return content && content->writer && content->writer->device_id == w.device_id;
}

void select_vault_directory(WalletContext& w, const std::string& dir) {
  if (w.signer && w.signer->recovery_destination())
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_ONLY: a recovery wallet cannot become a backup writer");
  const std::string new_path = writer_replica(w, dir).string();
  const std::string selected = dir == sfs::canonical(sfs::path(w.keys_dir).parent_path()) ? "" : dir;
  try {
    specie::wallet::atomic_write(new_path, seal_vault_merged(w, new_path, true));
  } catch (const std::exception& e) {
    throw JSONRPCError(RPC_MISC_ERROR, std::string("could not write the vault to that folder: ") + e.what());
  }
  write_range_state(w, w.vault_sequences, selected);
  w.vault_directory = selected;
  w.vault_path = new_path;
  w.vault_replica_expected = true;
}

void autosave_vault(WalletContext& w, bool checkpoint, bool required) {
  require_vault_writer(w);
  if (!w.signer || !w.vault_key_ready || w.vault_path.empty()) {
    if (required)
      throw std::runtime_error("signing-range vault unavailable");
    return;
  }
  try {
    const std::vector<uint8_t> blob = seal_vault_merged(w, w.vault_path);
    specie::wallet::atomic_write(w.vault_path, blob);
    w.vault_replica_expected = true;
    int64_t t = current_tip(w);
    if (checkpoint && t >= 0 && single_device_topology(w, uint64_t(t))) {
      const auto height = std::max(t, w.vault_sync_height);
      persist_vault_fresh(w, uint64_t(height));
      w.vault_sync_height = height;
    }
  } catch (const std::exception& e) {
    if (required)
      throw;
    wlog(LogLevel::Info,
         "vault",
         std::string("autosave failed (non-fatal; bindings.dat is authoritative): ") + e.what());
  }
}

VaultImportResult import_vault(WalletContext& w, const std::vector<uint8_t>& blob) {
  auto incoming = Vault::open(w.vault_key, w.vault_scope(), blob);
  if (!incoming)
    throw JSONRPCError(RPC_INVALID_PARAMETER, "vault open failed (wrong key / tampered / malformed)");
  const std::string predecessor = w.installation_device ? w.installation_device->handoff_predecessor : std::string{};
  const bool from_retired_source =
      !predecessor.empty() && incoming->writer && incoming->writer->device_id == predecessor &&
      !incoming->ranges.empty() &&
      std::all_of(incoming->ranges.begin(), incoming->ranges.end(), [&](const RangeRecord& r) {
        return r.device_id == predecessor && r.range.lo == 0 && r.range.hi == LEAF_CAPACITY;
      });
  if (from_retired_source)
    incoming->ranges.clear();
  VaultContent local;
  local.bindings = w.signer->bindings();
  local.recovery_leaves = w.signer->recovery_leaves();
  const size_t ranges_before = w.ranges.size();
  local.ranges = w.ranges;
  std::vector<specie::wallet::RangeConflict> rconf;
  VaultImportResult res;
  res.checkpoint_note = "Passive backup merged for replay and conflict detection without granting signing authority.";
  res.conflicts = merge_and_freeze(w, local, *incoming, rconf, &res.frozen_coins);
  res.added = adopt_vault_payments(w, local);
  if (w.signer->recovery_destination()) {
    // Passive backups contribute bindings, exclusions and freezes. Their writers cannot grant signing authority.
    if (local.ranges.size() != ranges_before) {
      w.ranges = std::move(local.ranges);
      try {
        store_ranges(w);
      } catch (...) {
        wallet_lock(w);
        throw;
      }
    }
    res.range_conflicts = rconf.size();
    res.checkpoint_note = "Passive recovery evidence cannot establish the last signing reservation.";
    return res;
  }
  w.ranges = local.ranges;
  const bool ranges_changed = w.ranges.size() != ranges_before;
  if (ranges_changed)
    save_range_assignment(w, false);
  if (!rconf.empty())
    freeze_on_conflicts(w, rconf, "importvault");
  res.range_conflicts = rconf.size();
  if (!ranges_changed)
    autosave_vault(w, true, false);
  if (!from_retired_source || !res.conflicts.empty())
    remember_writer(w, *incoming);
  if (!res.conflicts.empty() && w.tracker && w.km) {
    wlog(LogLevel::Info,
         "vault",
         "*** DOUBLE-SIGN ALARM ***: " + std::to_string(res.conflicts.size()) +
             " conflicting binding(s) — a one-time key was signed twice; froze " +
             std::to_string(res.frozen_coins.size()) + " coin(s) at the affected owner(s)");
  }
  return res;
}
}
