// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Assembles an unsigned Tx from spendable coins: at most MAX_INPUTS inputs, two outputs, a size-based
// fee at or above the fee floor, and a required self-change last output at or above FLOOR.
// The node recomputes (floats) the last output, so the recipient is always a fixed non-last output
// and a sub-FLOOR remainder is an error, never folded into the fee. Selection is greedy
// largest-first; there is no fee bump, because re-signing a one-time key would be unsafe.
// Pure value logic: no signing or serialization here.

#ifndef SPECIE_WALLET_TX_BUILDER_H
#define SPECIE_WALLET_TX_BUILDER_H

#include <optional>
#include <stdexcept>
#include <vector>

#include "specie/wallet/coin.h"
#include "specie/wallet/salt_source.h"
#include "specie/wallet/tx.h"

namespace specie::wallet {

// Parameters of an ordinary send: recipient, amount, change owner, optional salts, fee, height.
struct BuildRequest {
  OwnerRoot recipient{};
  uint64_t amount = 0;
  OwnerRoot change_owner{};
  std::optional<Salt> recipient_salt;
  uint64_t fee = 0;
  std::optional<Salt> change_salt;
  uint64_t height = 0;
};

// Parameters of a BRIDGE_LOCK: locked amount, mint opening fields, change owner and fee inputs.
struct BridgeLockRequest {
  uint64_t a_lock = 0;
  OwnerRoot change_owner{};
  uint64_t fee = 0;
  Hash chain_id{};
  uint32_t mint_selector = 0;
  Hash dest{};
  Hash nonce{};
  std::optional<Salt> change_salt;
  uint64_t height = 0;
  uint64_t base_fee = 0;
};

// Thrown when a request cannot be satisfied within consensus limits.
struct BuildError : std::runtime_error {
  using std::runtime_error::runtime_error;
};

class TxBuilder {
public:
  explicit TxBuilder(SaltSource& salts) : salts_(salts) {}

  // Selects inputs greedily and builds a send with a floating self-change last output.
  Tx build(const std::vector<Coin>& spendable, const BuildRequest& req);

  // Like build(), but iterates selection and fee sizing to a fixpoint on the input count.
  Tx build_autosized(const std::vector<Coin>& spendable, const BuildRequest& req, uint64_t base_fee);

  // Builds a send from an explicit caller-chosen input set (coin control).
  Tx build_from(const std::vector<Coin>& selected, const BuildRequest& req);

  // Builds a version-2 BRIDGE_LOCK tx from an explicit input set, with optional floating change.
  Tx build_bridge_lock(const std::vector<Coin>& selected, const BridgeLockRequest& req);

private:
  SaltSource& salts_;
};

}

#endif
