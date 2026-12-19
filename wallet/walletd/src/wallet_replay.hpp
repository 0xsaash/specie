// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Stored payment wires and exact replay of wallet bindings.
#ifndef SPECIE_WALLETD_WALLET_REPLAY_HPP
#define SPECIE_WALLETD_WALLET_REPLAY_HPP

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace specie::walletd {
struct WalletContext;

void persist_wire(const WalletContext& w, const std::string& txid_hex, const std::vector<uint8_t>& wire);
void prune_wire(const WalletContext& w, const std::string& txid_hex);
std::vector<std::pair<std::string, std::vector<uint8_t>>> load_pending_wires(const WalletContext& w);

struct ReplayResult {
  std::string txid;
  std::string status;
  std::size_t wire_bytes;
  std::optional<std::string> error;
};

// The caller holds the wallet lock and has synchronized the tracker to this node tip on the wallet's network.
std::vector<ReplayResult> replay_payments(WalletContext& w,
                                          uint64_t tip,
                                          const std::optional<std::string>& requested_txid);
}

#endif
