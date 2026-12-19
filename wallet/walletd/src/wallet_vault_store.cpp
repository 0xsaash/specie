// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Load and merge writer replicas, authenticate recovery checkpoints, and persist snapshots.
#include "wallet_vault_store.hpp"
#include "wallet_rpc.hpp"
#include "wallet_coins.hpp"
#include "wallet_spend.hpp"
#include "wallet_scan.hpp"
#include "wallet_enrollment.hpp"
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

static std::string vault_checkpoint_issue(const WalletContext& w, const VaultContent& content) {
  const auto& writer = *content.writer;
  if (writer.device_id == w.device_id)
    return "This device wrote the vault.";
  for (const auto branch : {0u, 1u})
    if (effective_ranges(content.ranges, writer.device_id, branch).empty())
      return "Vault writer has no effective signing grant on both branches.";
  if (writer.sequence <= last_sequence(w, writer.device_id))
    return "Vault writer sequence has already been seen or superseded.";
  try {
    if (!w.chain || !w.chain->node_network_synced())
      return "Wallet has no synced chain for verifying the vault scan checkpoint.";
    if (const auto issue = wallet_network_issue(w); !issue.empty())
      return issue;
    const uint64_t count = w.chain->get_block_count();
    if (!count || writer.scanned_height < 0 || uint64_t(writer.scanned_height) >= count ||
        (w.recovered_height >= 0 && uint64_t(w.recovered_height) >= count) ||
        count - 1 - uint64_t(writer.scanned_height) > FRESHNESS_WINDOW_W)
      return "Vault scan checkpoint is unavailable or outside the freshness window.";
    if (w.chain->get_block_hash(writer.scanned_height) != writer.scanned_hash)
      return "Vault scan checkpoint does not match the synced chain.";
  } catch (const std::exception&) {
    return "Wallet could not verify the vault scan checkpoint.";
  }
  return {};
}

static void require_vault_writer(const WalletContext& w) {
  if (w.signer && w.signer->recovery_destination())
    throw std::runtime_error("RECOVERY_ONLY: a recovery wallet cannot write a signing replica");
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

// A shared folder can contain several seeds, wallet accounts and writers.
static std::string replica_prefix(const WalletContext& w) {
  std::vector<uint8_t> tag{'S', 'P', 'C', 'V', 'F', 'I', 'L', 'E', uint8_t(w.net)};
  wallet_mac_append(tag, marker_seed_for(w));
  return "vault-" + HexStr(std::span(tag).last(WALLET_MAC_LEN)) + "-";
}

sfs::path writer_replica(const WalletContext& w, const sfs::path& directory) {
  const auto& id = w.installation_device ? w.installation_device->id : w.device_id;
  if (id.empty())
    throw std::runtime_error("vault writer identity unavailable");
  const auto digest = sha256(reinterpret_cast<const uint8_t*>(id.data()), id.size());
  return directory / (replica_prefix(w) + HexStr(digest) + ".bin");
}

enum class VaultRead { RequiredReplica, SharedDefault, EnrolmentProbe };

static std::optional<VaultContent> read_vault_file(const sfs::path& file,
                                                   const Seed& key,
                                                   VaultScope scope,
                                                   VaultRead purpose) {
  const auto type = sfs::symlink_status(file).type();
  if (type == sfs::file_type::not_found)
    return std::nullopt;
  std::vector<uint8_t> bytes;
  if (type != sfs::file_type::regular || read_file_status(file.string(), bytes) != ReadStatus::Ok)
    throw std::runtime_error("signing-range vault is unreadable: " + file.string());
  if (purpose == VaultRead::SharedDefault) {
    const auto match = Vault::scope_match(key, scope, bytes);
    if (match == VaultScopeMatch::Indeterminate)
      throw std::runtime_error("cannot determine account or network of vault: " + file.string());
    if (match == VaultScopeMatch::Unrelated)
      return std::nullopt;
  }
  auto replica = Vault::open(key, scope, bytes);
  if (!replica && purpose != VaultRead::EnrolmentProbe)
    throw std::runtime_error("signing-range vault is unreadable or unauthenticated: " + file.string());
  return replica;
}

VaultReplicas read_replicas(const WalletContext& w, const sfs::path& own) {
  VaultReplicas result;
  auto read = [&](const sfs::path& file, VaultRead purpose) {
    auto replica = read_vault_file(file, w.vault_key, w.vault_scope(), purpose);
    if (!replica)
      return false;
    result.contents.push_back(std::move(*replica));
    return true;
  };
  result.own = read(own, VaultRead::RequiredReplica);
  const auto dir = own.parent_path();
  const auto prefix = replica_prefix(w);
  std::vector<sfs::path> peers;
  for (const auto& entry : sfs::directory_iterator(dir)) {
    const auto name = entry.path().filename().string();
    if (entry.path() != own && name.starts_with(prefix) && name.ends_with(".bin") &&
        name.size() == prefix.size() + 64 + 4)
      peers.push_back(entry.path());
  }
  std::sort(peers.begin(), peers.end());
  for (const auto& peer : peers)
    read(peer, VaultRead::RequiredReplica);
  if (own.filename() != "vault.bin")
    read(dir / "vault.bin", VaultRead::SharedDefault);
  return result;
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
    reconcile_conflicted_coins(w);
    throw;
  }
}

static void merge_replica(WalletContext& w, const VaultContent& disk, bool allow_checkpoint) {
  const bool verified = allow_checkpoint && vault_checkpoint_issue(w, disk).empty();
  VaultContent local;
  local.bindings = w.signer->bindings();
  local.recovery_leaves = w.signer->recovery_leaves();
  local.ranges = w.ranges;
  std::vector<RangeConflict> range_conflicts;
  const auto conflicts = merge_and_freeze(w, local, disk, range_conflicts);
  const auto added = adopt_vault_payments(w, local);
  const bool ranges_changed = w.ranges.size() != local.ranges.size();
  if (ranges_changed) {
    w.ranges = std::move(local.ranges);
    store_ranges(w);
  }
  remember_writer(w, disk);
  if (!range_conflicts.empty() || !conflicts.empty())
    wlog(LogLevel::Info, "vault", "Conflicting vault claims or bindings found; affected branches or owners frozen");
  if (verified && !has_restore_history_gap(w)) {
    store_vault_checkpoint(w, added || ranges_changed ? disk.writer->scanned_height : -1);
    w.vault_synced = true;
  }
}

// A sync client can deliver more than one authenticated version of a writer's file.
// Only the newest candidate can authorize recovery. Older records still participate in the union.
void load_replica_set(WalletContext& w, const VaultReplicas& replicas) {
  VaultSequences latest;
  for (const auto& disk : replicas.contents)
    if (disk.writer) {
      auto& seq = latest[disk.writer->device_id];
      seq = std::max(seq, disk.writer->sequence);
    }
  for (const auto& disk : replicas.contents)
    merge_replica(w, disk, disk.writer && disk.writer->sequence == latest.at(disk.writer->device_id));
}

void refresh_signing_replicas(WalletContext& w) {
  if (w.signer && w.signer->recovery_destination())
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_ONLY: ordinary and end-of-life spending are disabled");
  if (!w.signer || !w.vault_replica_expected)
    return;
  const auto replicas = read_replicas(w, w.vault_path);
  if (!replicas.own)
    throw std::runtime_error("configured signing-range vault is missing: " + w.vault_path);
  load_replica_set(w, replicas);
}

static std::vector<uint8_t> seal_vault_merged(WalletContext& w, const std::string& path, bool selecting = false) {
  auto replicas = read_replicas(w, path);
  if (selecting && path != w.vault_path && w.vault_replica_expected) {
    auto source = read_replicas(w, w.vault_path);
    if (!source.own)
      throw std::runtime_error("configured signing-range vault is missing: " + w.vault_path);
    for (auto& replica : source.contents)
      replicas.contents.push_back(std::move(replica));
  }
  if (path == w.vault_path && w.vault_replica_expected && !replicas.own)
    throw std::runtime_error("configured signing-range vault is missing: " + path);
  VaultContent content;
  for (const auto& replica : replicas.contents) {
    merge_replica(w, replica, false);
    content.pending_allocs.insert(content.pending_allocs.end(),
                                  replica.pending_allocs.begin(),
                                  replica.pending_allocs.end());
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
  return content && content->writer->device_id == w.device_id;
}

bool vault_authorizes_tier1(const WalletContext& w, const std::vector<uint8_t>& blob) {
  const auto content = Vault::open(w.vault_key, w.vault_scope(), blob);
  return content && !has_restore_history_gap(w) && vault_checkpoint_issue(w, *content).empty();
}

void select_vault_directory(WalletContext& w, const std::string& dir) {
  if (w.signer && w.signer->recovery_destination())
    throw JSONRPCError(RPC_WALLET_ERROR, "RECOVERY_ONLY: a recovery wallet cannot become a replica writer");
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
      throw std::runtime_error("signing-range replica unavailable");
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
  VaultContent local;
  local.bindings = w.signer->bindings();
  local.recovery_leaves = w.signer->recovery_leaves();
  const size_t ranges_before = w.ranges.size();
  local.ranges = w.ranges;
  std::vector<specie::wallet::RangeConflict> rconf;
  VaultImportResult res;
  res.checkpoint_note = vault_checkpoint_issue(w, *incoming);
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
  if (!ranges_changed) {
    // The local write earns a checkpoint only if the merged ranges still prove sole ownership.
    // A candidate for Tier 1 also requires a successful merge with the on-disk replica.
    autosave_vault(w, true, res.checkpoint_note.empty());
  }
  if (incoming->writer && incoming->writer->sequence < last_sequence(w, incoming->writer->device_id))
    res.checkpoint_note = "Vault writer sequence has been superseded.";
  remember_writer(w, *incoming);
  if (res.checkpoint_note.empty()) {
    const int64_t height = res.added || ranges_changed ? incoming->writer->scanned_height : -1;
    if (has_restore_history_gap(w)) {
      res.checkpoint_note = "A backup cannot establish the last signing reservation after restore.";
      if (height > w.vault_sync_height) {
        persist_vault_fresh(w, uint64_t(height));
        w.vault_sync_height = height;
      }
    } else {
      store_vault_checkpoint(w, height);
      w.vault_synced = true;
      res.tier1_armed = true;
    }
  }
  if (!res.checkpoint_note.empty()) {
    wlog(LogLevel::Info, "vault", res.checkpoint_note + " Records merged without advancing recovery authority.");
  }
  if (!res.conflicts.empty() && w.tracker && w.km) {
    wlog(LogLevel::Info,
         "vault",
         "*** DOUBLE-SIGN ALARM ***: " + std::to_string(res.conflicts.size()) +
             " conflicting binding(s) — a one-time key was signed twice; froze " +
             std::to_string(res.frozen_coins.size()) + " coin(s) at the affected owner(s)");
  }
  return res;
}

bool has_enrolment_vault(const sfs::path& path, const Seed& key, VaultScope scope) {
  return read_vault_file(path, key, scope, VaultRead::EnrolmentProbe).has_value();
}
}
