// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Authenticated wallet records, range storage, and seed fingerprint checks.
#include "wallet_state_files.hpp"
#include "wallet_rpc.hpp"
#include "specie/wallet/atomic_file.h"
#include "specie/wallet/wallet_mac.h"
#include <algorithm>
#include <cstring>
#include <cerrno>
#include <sys/stat.h>

namespace specie::walletd {
using namespace specie::wallet;
namespace sfs = std::filesystem;

MarkerSeedFor marker_seed_for(const WalletContext& w) {
  return [km = w.km](const specie::wallet::Path& p) { return km->derive_path_seed(p.change, p.index); };
}

void marker_frame_write(const std::string& path,
                        const char magic[8],
                        const std::vector<uint8_t>& payload,
                        const MarkerSeedFor& seed_for) {
  std::vector<uint8_t> body(magic, magic + 8);
  body.insert(body.end(), payload.begin(), payload.end());
  specie::wallet::wallet_mac_append(body, seed_for);
  specie::wallet::atomic_write(path, body);
}

std::optional<std::vector<uint8_t>> marker_frame_read(std::vector<uint8_t> raw,
                                                      const char magic[8],
                                                      const MarkerSeedFor& seed_for) {
  if (!specie::wallet::wallet_mac_verify_strip(raw, seed_for))
    return std::nullopt;
  if (raw.size() < 8 || std::memcmp(raw.data(), magic, 8) != 0)
    return std::nullopt;
  return std::vector<uint8_t>(raw.begin() + 8, raw.end());
}

void write_network_marker(const WalletContext& w,
                          const std::string& path,
                          const char magic[8],
                          std::vector<uint8_t> payload) {
  payload.insert(payload.begin(), uint8_t(w.net));
  char version[8];
  std::copy_n(magic, 8, version);
  version[7] = '2';
  marker_frame_write(path, version, payload, marker_seed_for(w));
}

std::optional<std::vector<uint8_t>> read_network_marker(const WalletContext& w,
                                                        std::vector<uint8_t> raw,
                                                        const char magic[8]) {
  char version[8];
  std::copy_n(magic, 8, version);
  version[7] = '2';
  auto payload = marker_frame_read(std::move(raw), version, marker_seed_for(w));
  if (!payload || payload->empty() || payload->front() != uint8_t(w.net))
    return std::nullopt;
  payload->erase(payload->begin());
  return payload;
}

std::string range_store_path(const WalletContext& w) {
  return w.keys_dir.empty() ? std::string{} : (sfs::path(w.keys_dir) / "ranges.dat").string();
}

sfs::path handoff_stage_path(const sfs::path& keys) {
  return keys.empty() ? sfs::path{} : sfs::absolute(keys).parent_path() / "handoff.stage";
}

bool has_state_file(const std::string& path) {
  if (path.empty())
    return false;
  struct stat st{};
  return ::lstat(path.c_str(), &st) == 0 || errno != ENOENT;
}

static std::vector<uint8_t> range_payload(const WalletContext& w,
                                          const VaultSequences& sequences,
                                          const std::optional<std::string>& directory) {
  std::vector<uint8_t> payload{uint8_t(w.net), uint8_t(directory.has_value())};
  if (directory)
    payload.insert(payload.end(), directory->begin(), directory->end());
  payload.push_back(0);
  const auto ranges = Vault::encode_ranges(w.ranges, sequences);
  payload.insert(payload.end(), ranges.begin(), ranges.end());
  return payload;
}

void write_range_state(const WalletContext& w,
                       const VaultSequences& sequences,
                       const std::optional<std::string>& directory) {
  marker_frame_write(range_store_path(w),
                     RANGE_LOCATION_MAGIC,
                     range_payload(w, sequences, directory),
                     marker_seed_for(w));
}

bool durable_ranges_match(const WalletContext& w) {
  std::vector<uint8_t> raw;
  if (read_file_status(range_store_path(w), raw) != ReadStatus::Ok)
    return false;
  return marker_frame_read(std::move(raw), RANGE_LOCATION_MAGIC, marker_seed_for(w)) ==
         range_payload(w, w.vault_sequences, w.vault_directory);
}

void store_ranges(const WalletContext& w) {
  const auto path = range_store_path(w);
  if (!path.empty())
    write_range_state(w, w.vault_sequences, w.vault_directory);
}

bool load_ranges(WalletContext& w) {
  w.vault_directory.reset();
  const auto path = range_store_path(w);
  w.ranges.clear();
  w.vault_sequences.clear();
  if (path.empty())
    return false;
  std::vector<uint8_t> raw;
  const auto status = read_file_status(path, raw);
  if (status == ReadStatus::Absent)
    return false;
  if (status != ReadStatus::Ok)
    throw std::runtime_error("local signing-range record is unreadable");
  auto payload = marker_frame_read(raw, RANGE_LOCATION_MAGIC, marker_seed_for(w));
  if (!payload || payload->size() < 3 || (*payload)[0] != uint8_t(w.net) || (*payload)[1] > 1)
    throw std::runtime_error("invalid signing-range record or network");
  const auto end = std::find(payload->begin() + 2, payload->end(), 0);
  // An explicitly selected empty directory stores named replicas in the wallet directory.
  if (end == payload->end() || (!(*payload)[1] && end != payload->begin() + 2))
    throw std::runtime_error("malformed signing-range location");
  if ((*payload)[1])
    w.vault_directory.emplace(payload->begin() + 2, end);
  payload->erase(payload->begin(), end + 1);
  auto ranges = Vault::decode_ranges(*payload, w.vault_sequences);
  if (!ranges)
    throw std::runtime_error("local signing-range record is malformed");
  w.ranges = std::move(*ranges);
  return true;
}

std::string seed_fp_path(const WalletContext& w) {
  return w.keys_dir.empty() ? std::string{} : (sfs::path(w.keys_dir) / "seed.fp").string();
}

bool seed_fp_matches(const WalletContext& w, const Bip39Seed& seed) {
  std::vector<uint8_t> stored;
  if (!read_file(seed_fp_path(w), stored))
    return false;
  const auto current = seed_fingerprint(seed);
  return std::equal(stored.begin(), stored.end(), current.begin(), current.end());
}
}
