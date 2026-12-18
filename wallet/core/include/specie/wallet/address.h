// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Specie address codec: bech32m (BIP-350) over the 48-byte owner Word.
// Human-readable prefixes are spc (mainnet), tspc (testnet) and rspc (regtest).
// Wallet-owned encoding, not consensus crypto. Decoding checks the bech32m checksum and that
// every little-endian 32-bit limb of the payload is below the field prime p (a canonical Word).

#ifndef SPECIE_WALLET_ADDRESS_H
#define SPECIE_WALLET_ADDRESS_H

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

#include "specie/wallet/owner.h"

namespace specie::wallet {

enum class Network { Mainnet, Testnet, Regtest };

// Returns the address prefix for a network: spc, tspc or rspc.
const char* hrp_for(Network net);

// Builds a bech32m string from 5-bit groups; exposed so tests can make malformed payloads.
std::string bech32m_encode(const std::string& hrp, const std::vector<uint8_t>& data5);

std::string encode_address(Network net, const OwnerRoot& owner);

// Returns the owner root if addr is a valid canonical address for net, else nullopt.
std::optional<OwnerRoot> decode_address(Network net, const std::string& addr);

// The node rejects non-canonical Words, so any Word the wallet signs over must pass this
// before a one-time leaf is bound.
// True iff every little-endian u32 limb of the 48-byte Word is below p (0x7F000001).
bool canonical_word(const OwnerRoot& w);
inline constexpr uint32_t WORD_FIELD_PRIME = 0x7F00'0001;

}

#endif
