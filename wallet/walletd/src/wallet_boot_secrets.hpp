// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Read wallet daemon startup secrets from a seed argument or a private passphrase file.
#ifndef SPECIE_WALLETD_WALLET_BOOT_SECRETS_HPP
#define SPECIE_WALLETD_WALLET_BOOT_SECRETS_HPP

#include "specie/wallet/key_manager.h"
#include <string>

namespace specie::walletd {
bool parse_hex_seed(const std::string& hex, wallet::Bip39Seed& out);
std::string read_passphrase_file(const std::string& path);
}

#endif
