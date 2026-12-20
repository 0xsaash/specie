// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Account-scoped receiver requests for a read-only handoff preview.
#ifndef SPECIE_WALLETD_HANDOFF_REQUEST_HPP
#define SPECIE_WALLETD_HANDOFF_REQUEST_HPP

#include "specie/wallet/key_manager.h"

namespace specie::walletd {
struct WalletContext;
bool valid_destination_id(const std::string& id);
// The same prepared receiver can redeliver its request after a restart.
std::string make_handoff_request(const wallet::Bip39Seed& seed,
                                 wallet::Network network,
                                 uint32_t account,
                                 const std::string& destination);
// Checks the request against the destination selected by the operator.
bool verify_handoff_request(const WalletContext& source, const std::string& destination, const std::string& request);
}
#endif
