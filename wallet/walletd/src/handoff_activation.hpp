// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
#ifndef SPECIE_WALLETD_HANDOFF_ACTIVATION_HPP
#define SPECIE_WALLETD_HANDOFF_ACTIVATION_HPP

#include "handoff_retirement.hpp"

namespace specie::walletd {
// The caller holds the wallet lock. An exact redelivery returns false without rewriting signing state.
bool activate_handoff(WalletContext& w, const wallet::Bip39Seed& seed, const RetiredHandoff& delivery);
void require_empty_handoff_receiver(const WalletContext& w);
}
#endif
