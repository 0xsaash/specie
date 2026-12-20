// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Authenticated wallet records, range storage, and seed fingerprint checks.
#ifndef SPECIE_WALLETD_WALLET_STATE_FILES_HPP
#define SPECIE_WALLETD_WALLET_STATE_FILES_HPP

#include "specie/wallet/key_manager.h"
#include "specie/wallet/vault.h"
#include <filesystem>
#include <functional>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace specie::walletd {
struct WalletContext;

inline constexpr char CRTD_MAGIC[8] = {'S', 'P', 'C', 'C', 'R', 'T', 'D', '1'};
inline constexpr char RANGE_LOCATION_MAGIC[8] = {'S', 'P', 'C', 'R', 'N', 'G', 'E', '2'};

using MarkerSeedFor = std::function<specie::wallet::Seed(const specie::wallet::Path&)>;
void persist_used(const WalletContext& w, const std::set<wallet::Hash>& used);
void persist_used(const WalletContext& w);
std::set<wallet::Hash> read_used_coins(const WalletContext& w);
void load_used(WalletContext& w);
void persist_invoices(const WalletContext& w);
std::set<wallet::Hash> read_paid_invoices(const WalletContext& w);
void load_invoices(WalletContext& w);
MarkerSeedFor marker_seed_for(const WalletContext& w);
void marker_frame_write(const std::string& path,
                        const char magic[8],
                        const std::vector<uint8_t>& payload,
                        const MarkerSeedFor& seed_for);
std::optional<std::vector<uint8_t>> marker_frame_read(std::vector<uint8_t> raw,
                                                      const char magic[8],
                                                      const MarkerSeedFor& seed_for);
void write_network_marker(const WalletContext& w,
                          const std::string& path,
                          const char magic[8],
                          std::vector<uint8_t> payload);
std::optional<std::vector<uint8_t>> read_network_marker(const WalletContext& w,
                                                        std::vector<uint8_t> raw,
                                                        const char magic[8]);
std::string range_store_path(const WalletContext& w);
std::filesystem::path handoff_stage_path(const std::filesystem::path& keys);
bool has_state_file(const std::string& path);
void write_range_state(const WalletContext& w,
                       const wallet::VaultSequences& sequences,
                       const std::optional<std::string>& directory);
void store_ranges(const WalletContext& w);
bool load_ranges(WalletContext& w);
bool durable_ranges_match(const WalletContext& w);
std::string seed_fp_path(const WalletContext& w);
bool seed_fp_matches(const WalletContext& w, const wallet::Bip39Seed& seed);
}

#endif
