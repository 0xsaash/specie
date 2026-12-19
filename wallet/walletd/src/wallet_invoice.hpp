// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Shared invoice salt and amount formatting.
#ifndef SPECIE_WALLETD_WALLET_INVOICE_HPP
#define SPECIE_WALLETD_WALLET_INVOICE_HPP

#include "specie/wallet/coin.h"
#include <string>

namespace specie::walletd {
wallet::Salt decode_invoice_salt(const std::string& hex);
std::string units_to_coins(uint64_t units);
}

#endif
