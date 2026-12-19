// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Signing and required backup for new wallet spends.
#ifndef SPECIE_WALLETD_WALLET_SPEND_HPP
#define SPECIE_WALLETD_WALLET_SPEND_HPP

#include "specie/wallet/tx_sign.h"

namespace specie::walletd {
struct WalletContext;
enum class SpendKind { Payment, BridgeLock, Consolidation, OwnerSweep };

// Call after spend eligibility checks. Only the owner sweep can use end-of-life leaves.
wallet::SignedTx sign_and_backup(WalletContext& w, const wallet::Tx& tx, SpendKind kind);

void load_used(WalletContext& w);
void persist_used(const WalletContext& w);
}

#endif
