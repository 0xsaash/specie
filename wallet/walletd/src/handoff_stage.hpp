// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// A staged transfer carries the reviewed signing state and grants no activation authority.
#ifndef SPECIE_WALLETD_HANDOFF_STAGE_HPP
#define SPECIE_WALLETD_HANDOFF_STAGE_HPP

#include "handoff_state.hpp"
#include <filesystem>

namespace specie::walletd {
struct StagedHandoff {
  std::string id;
  std::vector<uint8_t> bytes;
};

// The caller holds the wallet lock. An ID selects exact redelivery of the saved transfer.
StagedHandoff stage_handoff(WalletContext& w,
                            const std::string& destination,
                            const std::string& request,
                            const std::optional<std::string>& id);

StagedHandoff read_pinned_handoff(const std::filesystem::path& keys, const std::string& id);
void require_current_stage(const WalletContext& w, const HandoffAccountState& state, const std::string& id);

// Authenticate the staged snapshot against the expected participants, seed, network and account.
HandoffAccountState open_staged_handoff(const std::vector<uint8_t>& bytes,
                                        const wallet::VaultScope& scope,
                                        const std::string& source,
                                        const std::string& destination,
                                        const std::function<wallet::Seed(const wallet::Path&)>& seed_for);
}
#endif
