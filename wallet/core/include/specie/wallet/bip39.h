// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// BIP39 mnemonic <-> entropy <-> seed conversion.
// The mnemonic is the human-facing backup secret; the 64-byte seed (the key manager's master)
// is derived from it with PBKDF2-HMAC-SHA512 (2048 iterations).
// Only the English wordlist (ASCII) is supported, so NFKD normalization is the identity.

#ifndef SPECIE_WALLET_BIP39_H
#define SPECIE_WALLET_BIP39_H

#include <array>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace specie::wallet {

// The official 2048-word English wordlist; its order is fixed.
extern const char* const BIP39_WORDLIST[2048];

// Generates a mnemonic from 128-256 bits of entropy (12-24 words); throws on a bad size.
std::string bip39_generate(int entropy_bits = 256);

// Converts 16/20/24/28/32 entropy bytes to a mnemonic; throws on a bad length.
std::string bip39_from_entropy(const std::vector<uint8_t>& entropy);

// Recovers entropy, checking wordlist membership and checksum; nullopt if invalid.
std::optional<std::vector<uint8_t>> bip39_to_entropy(const std::string& mnemonic);

// True iff the mnemonic has a valid word count, wordlist words and checksum.
bool bip39_validate(const std::string& mnemonic);

// Validation accepts any whitespace run but the seed hashes the raw bytes, so uncanonical
// spacing validates yet derives a different seed; canonicalize before sealing.
// Rejoins the words with single ASCII spaces and no outer whitespace; does not validate.
std::string bip39_canonicalize(const std::string& mnemonic);

// Derives the 64-byte seed via PBKDF2-HMAC-SHA512, 2048 rounds, salt "mnemonic"+passphrase.
std::array<uint8_t, 64> bip39_to_seed(const std::string& mnemonic, const std::string& passphrase = "");

}

#endif
