// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Wallet device range ownership, enrollment, and durable assignment.
#ifndef SPECIE_WALLETD_WALLET_ENROLLMENT_HPP
#define SPECIE_WALLETD_WALLET_ENROLLMENT_HPP

namespace specie::walletd {
struct WalletContext;

bool ensure_device_enrolled(WalletContext& w, bool previously_enrolled);
void save_range_assignment(WalletContext& w, bool checkpoint);
}

#endif
