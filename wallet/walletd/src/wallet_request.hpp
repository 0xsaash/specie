// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Resolve caller-supplied payment IDs from durable signing reservations.
#ifndef SPECIE_WALLETD_WALLET_REQUEST_HPP
#define SPECIE_WALLETD_WALLET_REQUEST_HPP

#include "specie/wallet/binding.h"
#include <univalue.h>

namespace specie::walletd {
struct WalletContext;
void require_request_history(const WalletContext& w);
std::array<uint8_t, 32> payment_id_hash(const UniValue& id);
std::optional<wallet::PaymentRequest> payment_request(const UniValue& params, const wallet::OwnerRoot& recipient);
std::optional<UniValue> recorded_payment(const WalletContext& w,
                                         const wallet::PaymentRequest& request,
                                         const UniValue& params,
                                         const wallet::OwnerRoot& recipient,
                                         const std::optional<wallet::Hash>& invoice);
}

#endif
