// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Stored payment wires and exact replay of wallet bindings.
#ifndef SPECIE_WALLETD_WALLET_REPLAY_HPP
#define SPECIE_WALLETD_WALLET_REPLAY_HPP

#include "specie/wallet/binding.h"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace specie::wallet {
class KeyManager;
}

namespace specie::walletd {
struct WalletContext;

void persist_wire(const WalletContext& w, const std::string& txid_hex, const std::vector<uint8_t>& wire);
void prune_wire(const WalletContext& w, const std::string& txid_hex);
std::vector<std::pair<std::string, std::vector<uint8_t>>> load_pending_wires(const WalletContext& w);

// One intent and its reserved leaves, grouped from a single journal snapshot.
struct ReplayReservation {
  wallet::Binding binding;
  std::map<std::pair<uint32_t, uint32_t>, wallet::Path> owners;
  bool consistent = true;
  bool permitted_by(const wallet::BindOnceSigner& signer, const wallet::KeyManager& km) const;
};

std::vector<ReplayReservation> group_replay_reservations(std::map<wallet::Path, wallet::Binding> bindings);

struct ReservedReplayInput {
  wallet::Coin coin;
  wallet::Path path;
};
std::optional<std::vector<ReservedReplayInput>> resolve_replay_inputs(
    const wallet::KeyManager& km,
    const ReplayReservation& reservation,
    const std::map<wallet::Hash, std::vector<wallet::Coin>>& coins);

struct ReplayResult {
  std::string txid;
  std::string status;
  std::size_t wire_bytes;
  std::optional<std::string> error;
};

// The caller holds the wallet lock and has synchronized the tracker to this node tip on the wallet's network.
std::vector<ReplayResult> replay_payments(WalletContext& w, uint64_t tip, std::optional<std::string> requested_txid);
}

#endif
