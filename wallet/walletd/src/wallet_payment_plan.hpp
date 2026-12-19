// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Unsigned wallet payments shared by preview and send.
#ifndef SPECIE_WALLETD_WALLET_PAYMENT_PLAN_HPP
#define SPECIE_WALLETD_WALLET_PAYMENT_PLAN_HPP

#include "specie/wallet/tx.h"

#include <cstdint>
#include <optional>
#include <string>

class UniValue;
namespace specie::wallet {
class CoinTracker;
}

namespace specie::walletd {
struct WalletContext;

uint64_t required_base_fee(const WalletContext& w);
std::string coin_selector(const wallet::CoinTracker& tracker, const wallet::Coin& coin);
wallet::Tx plan_tx(WalletContext& w,
                   const UniValue& params,
                   uint64_t tip,
                   const wallet::OwnerRoot& recipient,
                   wallet::OwnerRoot* out_change_owner,
                   std::optional<wallet::Salt> invoice_salt);
wallet::Hash preview_pin_digest(WalletContext& w, const wallet::Tx& tx);
}

#endif
