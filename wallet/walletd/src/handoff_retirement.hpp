// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Source retirement and restart-safe delivery to exactly one selected receiver.
#ifndef SPECIE_WALLETD_HANDOFF_RETIREMENT_HPP
#define SPECIE_WALLETD_HANDOFF_RETIREMENT_HPP

#include "handoff_stage.hpp"
#include "specie/wallet/key_manager.h"

namespace specie::walletd {
struct RetiredHandoff {
  std::string source, destination;
  StagedHandoff transfer;
  std::vector<uint8_t> authority;
};

// The caller holds the wallet RPC lock. The supplied seed must match the open source.
RetiredHandoff retire_handoff(WalletContext& w,
                              const wallet::Bip39Seed& seed,
                              const std::string& destination,
                              const std::string& request,
                              const std::string& id);
// Redelivery authenticates the retirement and does not open a signing wallet.
RetiredHandoff redeliver_retired_handoff(const WalletContext& w,
                                         const wallet::Bip39Seed& seed,
                                         const std::string& destination,
                                         const std::string& id);
bool verify_handoff_authority(const std::vector<uint8_t>& authority,
                              const wallet::VaultScope& scope,
                              const std::string& source,
                              const std::string& destination,
                              const std::string& id,
                              const std::function<wallet::Seed(const wallet::Path&)>& seed_for);
}
#endif
