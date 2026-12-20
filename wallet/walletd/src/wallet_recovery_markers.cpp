// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Recovery provenance, backup confirmation, and authenticated freshness checkpoints.
#include "wallet_rpc.hpp"
#include "wallet_scan.hpp"
#include "wallet_state_files.hpp"
#include "wallet_log.hpp"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/wallet_mac.h"
#include <cstring>
#include <sys/stat.h>
#include <unistd.h>
#include <cerrno>

namespace specie::walletd {
using namespace specie::wallet;

static constexpr char RCVR_MAGIC[8] = {'S', 'P', 'C', 'R', 'C', 'V', 'R', '1'};
static constexpr char VSYN_MAGIC[8] = {'S', 'P', 'C', 'V', 'S', 'Y', 'N', '1'};
static constexpr char FENC_MAGIC[8] = {'S', 'P', 'C', 'F', 'E', 'N', 'C', '1'};
static constexpr char FRSH_MAGIC[8] = {'S', 'P', 'C', 'F', 'R', 'S', 'H', '1'};
static constexpr char BKUP_MAGIC[8] = {'S', 'P', 'C', 'B', 'K', 'U', 'P', '1'};
static constexpr char VFRS_MAGIC[8] = {'S', 'P', 'C', 'V', 'F', 'R', 'S', '1'};

bool has_restore_history_gap(const WalletContext& w) {
  return w.provenance_unknown || w.recovered_height >= 0 || has_state_file(w.recovered_path) ||
         has_state_file(restore_pending_path(w));
}

int restore_tier(const WalletContext& w) {
  if (w.recovered_height < 0)
    return 0;
  return w.vault_synced ? 1 : 2;
}

bool should_arm_lost_freeze(int64_t recovered_height,
                            bool vault_synced,
                            size_t binding_count,
                            bool highwater_present,
                            size_t max_chain_spend_count) {
  if (recovered_height >= 0)
    return false;
  if (vault_synced)
    return false;
  if (binding_count > 0)
    return false;
  if (highwater_present)
    return false;
  return max_chain_spend_count > 0;
}

static std::string marker_cosmetic_payload(const WalletContext& w,
                                           const std::vector<uint8_t>& raw,
                                           const char magic[8]) {
  if (raw.size() <= 9 + WALLET_MAC_LEN || std::memcmp(raw.data(), magic, 7) != 0 || raw[7] != '2' ||
      raw[8] != uint8_t(w.net))
    return {};
  return std::string(raw.begin() + 9, raw.end() - WALLET_MAC_LEN);
}

void persist_recovered(const WalletContext& w) {
  if (w.recovered_path.empty() || !w.km)
    return;
  const std::string s = std::to_string(w.recovered_height);
  write_network_marker(w, w.recovered_path, RCVR_MAGIC, std::vector<uint8_t>(s.begin(), s.end()));
  if (const std::string sp = restore_pending_path(w); !sp.empty()) {
    std::error_code ec;
    std::filesystem::remove(sp, ec);
  }
  if (!w.origin_fresh_path.empty()) {
    std::error_code ec;
    std::filesystem::remove(w.origin_fresh_path, ec);
  }
}

bool trusted_highwater_present(const WalletContext& w) {
  if (w.highwater_path.empty() || !w.km)
    return false;
  try {
    return specie::wallet::highwater_load(w.highwater_path, marker_seed_for(w)).has_value();
  } catch (const std::exception&) {
    return false;
  }
}

void maybe_mark_recovery_pending(WalletContext& w) {
  if (!w.km || w.recovered_height >= 0)
    return;
  if (!should_arm_unknown_provenance(w.provenance_unknown, w.recovered_height)) {
    if (!w.tracker || !w.signer || w.highwater_path.empty())
      return;
    const bool have_highwater = trusted_highwater_present(w);
    size_t max_spend = 0;
    if (!have_highwater && !w.vault_synced && w.signer->size() == 0)
      for (const auto& owner : w.km->all_roots())
        max_spend = std::max(max_spend, w.tracker->distinct_spend_txids_for(owner));
    if (!should_arm_lost_freeze(w.recovered_height, w.vault_synced, w.signer->size(), have_highwater, max_spend))
      return;
  }
  // Persist the intent before sync can replace the missing high-water record.
  w.provenance_unknown = true;
  w.restore_fence_applied = false;
  const auto pending = restore_pending_path(w);
  if (!pending.empty() && !std::filesystem::exists(pending))
    specie::wallet::atomic_write(pending, {'1'});
}

void store_vault_checkpoint(WalletContext& w, int64_t height) {
  height = std::max(height, w.vault_sync_height);
  if (!w.vault_synced_path.empty() && w.km) {
    const std::string h = "h" + std::to_string(height);
    write_network_marker(w, w.vault_synced_path, VSYN_MAGIC, std::vector<uint8_t>(h.begin(), h.end()));
  }
  w.vault_sync_height = height;
}

void persist_vault_synced(WalletContext& w, bool advance_clock) {
  store_vault_checkpoint(w, advance_clock ? current_tip(w) : w.vault_sync_height);
}

void persist_vault_fresh(WalletContext& w, uint64_t tip) {
  if (w.vault_fresh_path.empty() || !w.km)
    return;
  const std::string h = std::to_string(tip);
  write_network_marker(w, w.vault_fresh_path, VFRS_MAGIC, std::vector<uint8_t>(h.begin(), h.end()));
}

void load_vault_fresh(WalletContext& w) {
  if (w.vault_fresh_path.empty() || !w.km)
    return;
  std::vector<uint8_t> raw;
  if (!specie::wallet::read_file(w.vault_fresh_path, raw))
    return;
  auto payload = read_network_marker(w, raw, VFRS_MAGIC);
  if (!payload) {
    wlog(LogLevel::Info, "unlock", "ignoring an unauthenticated or mis-domained vault.fresh (bad MAC or wrong magic)");
    return;
  }
  const std::string str(payload->begin(), payload->end());
  char* end = nullptr;
  const long long h = std::strtoll(str.c_str(), &end, 10);
  if (end == str.c_str() || h < 0)
    return;
  if (h > w.vault_sync_height)
    w.vault_sync_height = h;
}

void persist_fence_applied(WalletContext& w) {
  if (w.fence_applied_path.empty() || !w.km)
    return;
  write_network_marker(w, w.fence_applied_path, FENC_MAGIC, std::vector<uint8_t>{'1'});
}

bool backup_pending(const WalletContext& w) {
  if (w.backup_pending_path.empty() || !w.km)
    return false;
  std::vector<uint8_t> raw;
  if (!specie::wallet::read_file(w.backup_pending_path, raw) || raw.empty())
    return false;
  return marker_frame_read(raw, BKUP_MAGIC, marker_seed_for(w)).has_value();
}

void clear_backup_pending(const WalletContext& w) {
  if (w.backup_pending_path.empty())
    return;
  std::error_code ec;
  std::filesystem::remove(w.backup_pending_path, ec);
}

std::string restore_pending_path(const WalletContext& w) {
  return w.recovered_path.empty() ? std::string() : w.recovered_path + ".pending";
}

std::string created_pending_path(const WalletContext& w) {
  return w.origin_fresh_path.empty() ? std::string() : w.origin_fresh_path + ".pending";
}

static bool write_marker_under_seed(const WalletContext& w,
                                    const specie::wallet::Bip39Seed& seed,
                                    const std::string& p,
                                    const char magic[8],
                                    const char* what,
                                    std::string& err) {
  try {
    std::error_code ec;
    const std::filesystem::path scratch = std::filesystem::temp_directory_path(ec) /
                                          ("specie-walletd-creation-" + std::to_string(::getpid()) + "-" +
                                           std::to_string(std::chrono::steady_clock::now().time_since_epoch().count()));
    std::filesystem::create_directories(scratch, ec);
    struct Cleanup {
      std::filesystem::path d;
      ~Cleanup() {
        std::error_code e;
        std::filesystem::remove_all(d, e);
      }
    } _cl{scratch};
    auto tmp = specie::wallet::KeyManager::open(scratch.string(), seed, w.account);
    MarkerSeedFor seed_for = [&tmp](const specie::wallet::Path& q) { return tmp.derive_path_seed(q.change, q.index); };
    marker_frame_write(p, magic, std::vector<uint8_t>{'1'}, seed_for);
    return true;
  } catch (const std::exception& e) {
    err = std::string(what) + ": " + e.what();
    return false;
  }
}

bool declare_wallet_creation(const WalletContext& w, const specie::wallet::Bip39Seed& seed, std::string& err) {
  if (has_state_file(handoff_stage_path(w.keys_dir).string())) {
    err = "a staged wallet handoff exists here; use importmnemonic to restore or choose an empty wallet directory";
    return false;
  }
  try {
    if (const auto dir = w.signing_installation(); !dir.empty())
      reserve_wallet_network(dir, seed, w.net, w.keys_dir);
  } catch (const std::exception& e) {
    err = e.what();
    return false;
  }
  const std::string p = created_pending_path(w);
  if (p.empty())
    return true;
  return write_marker_under_seed(w,
                                 seed,
                                 p,
                                 CRTD_MAGIC,
                                 "CREATION_INTENT_FAILED: could not record the wallet creation before sealing the seed",
                                 err);
}

bool declare_backup_pending(const WalletContext& w, const specie::wallet::Bip39Seed& seed, std::string& err) {
  if (w.backup_pending_path.empty())
    return true;
  return write_marker_under_seed(w,
                                 seed,
                                 w.backup_pending_path,
                                 BKUP_MAGIC,
                                 "BACKUP_INTENT_FAILED: could not record the pending backup before sealing the seed",
                                 err);
}

bool datadir_has_history_excluding_creation(const WalletContext& w) {
  auto present = [](const std::string& p) {
    std::error_code ec;
    return !p.empty() && std::filesystem::exists(p, ec);
  };
  return present(w.recovered_path) || present(restore_pending_path(w)) || present(w.highwater_path) ||
         present(w.binding_path) || present(w.used_path) || present(w.origin_fresh_path) ||
         present(w.fence_applied_path) || present(w.vault_synced_path) ||
         has_state_file(handoff_stage_path(w.keys_dir).string());
}

bool datadir_has_history(const WalletContext& w) {
  std::error_code ec;
  return datadir_has_history_excluding_creation(w) ||
         (!created_pending_path(w).empty() && std::filesystem::exists(created_pending_path(w), ec));
}

bool datadir_in_creation_state(const WalletContext& w) {
  auto absent = [](const std::string& p) {
    if (p.empty())
      return true;
    struct stat st{};
    if (::lstat(p.c_str(), &st) == 0)
      return false;
    return errno == ENOENT;
  };
  auto dir_absent_or_empty = [](const std::string& p) {
    if (p.empty())
      return true;
    struct stat st{};
    if (::lstat(p.c_str(), &st) != 0)
      return errno == ENOENT;
    if (!S_ISDIR(st.st_mode))
      return false;
    std::error_code ec;
    auto it = std::filesystem::directory_iterator(p, ec);
    if (ec)
      return false;
    return it == std::filesystem::directory_iterator();
  };
  const std::string fp = w.keys_dir.empty() ? std::string{} : (std::filesystem::path(w.keys_dir) / "seed.fp").string();
  return absent(w.recovered_path) && absent(restore_pending_path(w)) && absent(w.origin_fresh_path) &&
         absent(w.highwater_path) && absent(w.binding_path) && absent(w.used_path) && absent(w.fence_applied_path) &&
         absent(w.vault_synced_path) && absent(w.vault_path) && absent(range_store_path(w)) &&
         absent(w.vault_path.empty() ? "" : w.vault_path + ".self") && absent(fp) && absent(w.history_path) &&
         absent(handoff_stage_path(w.keys_dir).string()) && dir_absent_or_empty(w.pending_dir);
}

void persist_origin_fresh(const WalletContext& w, bool first_keygen, bool creation_state) {
  if (w.origin_fresh_path.empty() || !w.km)
    return;
  if (w.recovered_height >= 0 || w.provenance_unknown)
    return;
  if (first_keygen) {
    std::vector<uint8_t> raw;
    if (!specie::wallet::read_file(created_pending_path(w), raw) || raw.empty() ||
        !marker_frame_read(raw, CRTD_MAGIC, marker_seed_for(w)))
      return;
    if (!creation_state)
      return;
  }
  std::vector<uint8_t> payload{'1'};
  payload.insert(payload.end(), w.highwater.last_scanned_hash.begin(), w.highwater.last_scanned_hash.end());
  write_network_marker(w, w.origin_fresh_path, FRSH_MAGIC, payload);
}

bool should_arm_unknown_provenance(bool provenance_unknown, int64_t recovered_height) {
  return provenance_unknown && recovered_height < 0;
}

static void resolve_no_restore_marker(WalletContext& w) {
  if (w.origin_fresh_path.empty() || !w.km)
    return;
  std::vector<uint8_t> raw;
  if (specie::wallet::read_file(w.origin_fresh_path, raw) && !raw.empty()) {
    auto p = read_network_marker(w, raw, FRSH_MAGIC);
    const auto& hw = w.highwater.last_scanned_hash;
    const bool shape_ok = p && p->size() == 1 + hw.size() && (*p)[0] == '1';
    const bool bound_ok = shape_ok && std::equal(p->begin() + 1, p->end(), hw.begin());
    if (bound_ok)
      return;
  }
  w.provenance_unknown = true;
  wlog(LogLevel::Info,
       "unlock",
       "provenance UNKNOWN: no valid recovered.marker and no valid origin.fresh — treating this as a restored "
       "wallet whose restore marker was removed; signing requires a recovery scan through a synced tip.");
}

void load_recovered(WalletContext& w) {
  w.recovered_height = -1;
  w.provenance_unknown = false;
  if (w.recovered_path.empty())
    return;
  std::vector<uint8_t> raw;
  const bool have_marker = specie::wallet::read_file(w.recovered_path, raw) && !raw.empty();
  if (w.km) {
    if (have_marker) {
      auto payload = read_network_marker(w, raw, RCVR_MAGIC);
      if (payload) {
        const std::string s(payload->begin(), payload->end());
        try {
          w.recovered_height = std::stoll(s);
          return;
        } catch (...) {
          w.recovered_height = -1;
        }
      }
      wlog(LogLevel::Info,
           "unlock",
           "ignoring an unauthenticated or mis-domained recovered.marker (bad MAC or wrong magic)");
    }
    if (std::error_code ec; std::filesystem::exists(restore_pending_path(w), ec)) {
      w.provenance_unknown = true;
      wlog(LogLevel::Info,
           "restore",
           "restore.pending sentinel present with no authenticated marker — provenance UNKNOWN (run a recovery scan)");
      return;
    }
    resolve_no_restore_marker(w);
    return;
  }
  if (have_marker) {
    const std::string s = marker_cosmetic_payload(w, raw, RCVR_MAGIC);
    try {
      w.recovered_height = std::stoll(s);
    } catch (...) {
      w.recovered_height = -1;
    }
  }
}

void load_vault_synced(WalletContext& w) {
  w.vault_synced = false;
  w.vault_sync_height = -1;
  if (w.vault_synced_path.empty())
    return;
  std::vector<uint8_t> raw;
  const auto status = read_file_status(w.vault_synced_path, raw);
  if (status == ReadStatus::Absent)
    return;
  std::string str;
  if (w.km) {
    if (status != ReadStatus::Ok || raw.size() <= 9 + WALLET_MAC_LEN || raw[7] != '2')
      throw std::runtime_error("invalid vault.synced record");
    auto payload = read_network_marker(w, raw, VSYN_MAGIC);
    if (!payload) {
      wlog(LogLevel::Info,
           "unlock",
           "ignoring an unauthenticated or mis-domained vault.synced (bad MAC or wrong magic) — staying Tier-2");
      return;
    }
    str.assign(payload->begin(), payload->end());
  } else {
    str = marker_cosmetic_payload(w, raw, VSYN_MAGIC);
  }
  int64_t height = -1;
  if (str.starts_with("h")) {
    const auto end = str.data() + str.size();
    const auto result = std::from_chars(str.data() + 1, end, height);
    if (result.ec == std::errc{} && result.ptr == end && height >= -1) {
      w.vault_sync_height = height;
      w.vault_synced = true;
      return;
    }
  }
  if (w.km)
    throw std::runtime_error("invalid vault.synced height");
}

void load_fence_applied(WalletContext& w) {
  w.restore_fence_applied = false;
  if (w.fence_applied_path.empty() || !w.km)
    return;
  std::vector<uint8_t> raw;
  if (!specie::wallet::read_file(w.fence_applied_path, raw) || raw.empty())
    return;
  auto payload = read_network_marker(w, raw, FENC_MAGIC);
  if (!payload || *payload != std::vector<uint8_t>{'1'}) {
    wlog(
        LogLevel::Info,
        "unlock",
        "ignoring an unauthenticated or mis-domained fence.applied marker (bad MAC, wrong magic, or bad payload) — fence pending");
    return;
  }
  w.restore_fence_applied = true;
}
}
