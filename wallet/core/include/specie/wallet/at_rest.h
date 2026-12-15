// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Passphrase-based authenticated encryption for the wallet's at-rest secrets.
// Argon2id (libsodium) derives a 32-byte key from the passphrase and a random salt; the secret is
// sealed with XChaCha20-Poly1305 under a random 24-byte nonce.
// The blob is self-describing: MAGIC | VER | opslimit | memlimit | salt | nonce | ciphertext+tag.
// The whole header is authenticated as additional data, so tampering (including a KDF downgrade)
// is detected. KDF cost parameters live in the blob, so tuning stays backward-decryptable.
// The cryptography is libsodium's; this file owns only framing and file lifecycle.

#ifndef SPECIE_WALLET_AT_REST_H
#define SPECIE_WALLET_AT_REST_H

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace specie::wallet {

// Seals plaintext under the passphrase into a self-describing blob; throws only on libsodium failure.
std::vector<uint8_t> at_rest_seal(const std::string& passphrase, const std::vector<uint8_t>& plaintext);

// Opens a sealed blob; nullopt on wrong passphrase, tamper, truncation or bad header.
std::optional<std::vector<uint8_t>> at_rest_open(const std::string& passphrase, const std::vector<uint8_t>& blob);

// Seals the secret and durably writes the blob to path; throws on IO or crypto error.
void at_rest_write(const std::string& path, const std::string& passphrase, const std::vector<uint8_t>& secret);

// Reads and opens the file; nullopt if missing, wrong passphrase or tampered.
std::optional<std::vector<uint8_t>> at_rest_read(const std::string& path, const std::string& passphrase);

}

#endif
