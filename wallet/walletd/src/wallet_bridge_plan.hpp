// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unsigned bridge lock and its destination commitment for preview and signing.
#ifndef SPECIE_WALLETD_WALLET_BRIDGE_PLAN_HPP
#define SPECIE_WALLETD_WALLET_BRIDGE_PLAN_HPP

#include "specie/wallet/tx_builder.h"

namespace specie::walletd {
struct WalletContext;

struct BridgeLockPlan {
  wallet::Tx tx;
  wallet::Hash mint_commitment;
  uint64_t nonce_leaf;
};

BridgeLockPlan plan_bridge_lock(WalletContext& w, wallet::BridgeLockRequest br, uint64_t tip, bool change_is_own);
}

#endif
