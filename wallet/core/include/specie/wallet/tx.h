// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The wallet's unsigned-transaction model: up to MAX_INPUTS inputs and MAX_OUTPUTS outputs
// (consensus constants). The builder (tx_builder.h) assembles a Tx from spendable coins; signing,
// canonical serialization and dig(tx) are handled elsewhere.
// A Tx covers ordinary transfers (version 1) and BRIDGE_LOCK (version 2).

#ifndef SPECIE_WALLET_TX_H
#define SPECIE_WALLET_TX_H

#include <cstdint>
#include <vector>

#include "specie/wallet/coin.h"

namespace specie::wallet {

struct TxOut {
  uint64_t amount = 0;
  OwnerRoot owner{};
  Salt salt{};
};

struct TxIn {
  Coin coin;
};

// Unsigned transaction: inputs, outputs, signed fee ceiling, expiry, signing domain, bridge fields.
struct Tx {
  std::vector<TxIn> inputs;
  std::vector<TxOut> outputs;
  uint64_t fee = 0;
  // Signed in dig(tx); 0 is the coinbase sentinel, so every build path must set tip + expiry delta.
  uint64_t expiry_height = 0;
  // Signing domain (network_id, fork_id): not wire fields; chosen once at build, reused on re-emit.
  // 0/0 means unset and the digester refuses it.
  uint32_t network_id = 0;
  uint32_t fork_id = 0;
  uint8_t version = 1;
  Hash chain_id{};
  uint64_t a_lock = 0;
  uint32_t mint_selector = 0;
  Hash dest{};
  Hash nonce{};

  uint64_t input_sum() const {
    uint64_t s = 0;
    for (const auto& in : inputs)
      s += in.coin.amount;
    return s;
  }
  uint64_t output_sum() const {
    uint64_t s = 0;
    for (const auto& o : outputs)
      s += o.amount;
    return s;
  }
  // True when inputs equal outputs plus locked amount plus fee (no minting).
  bool conserves() const { return input_sum() == output_sum() + a_lock + fee; }
};

}

#endif
