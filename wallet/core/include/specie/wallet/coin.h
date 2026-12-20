// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The wallet's structured view of the chain: parsed blocks, transactions and outputs,
// plus the Coin and Invoice records.
// An adapter parses real block bodies into these types. Because the chain is transparent, block
// bodies carry each output's full opening (amount, owner, salt).

#ifndef SPECIE_WALLET_COIN_H
#define SPECIE_WALLET_COIN_H

#include <algorithm>
#include <array>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <vector>

#include "specie/wallet/consts.h"
#include "specie/wallet/owner.h"

namespace specie::wallet {

using Hash = std::array<uint8_t, 48>;
using Salt = std::array<uint8_t, 48>;

// A tx output as revealed in a block body: the opening of the commitment it creates.
struct WOutput {
  uint64_t amount = 0;
  OwnerRoot owner{};
  Salt salt{};
  std::optional<uint32_t> slot;
};

// A tx input, referencing the coin it spends by commitment, with the spent coin's owner.
struct WInput {
  Hash commitment{};
  OwnerRoot owner{};
  std::optional<uint32_t> leaf_index;
  std::optional<uint32_t> slot;
};

struct WTx {
  Hash txid{};
  bool coinbase = false;
  std::vector<WInput> inputs;
  std::vector<WOutput> outputs;
};

// A bridge-in release coin minted by a block (post-ramp, height > AGG_LAG).
// `amount` is the net minted coin amount (gross - release_fee); `salt` is the derived coin salt
// (`bridge_derived_salt(nf)`), so `specie_commit(amount, owner, salt)` equals the consensus coin
// commitment.
struct WRelease {
  uint64_t amount = 0;
  OwnerRoot owner{};
  Salt salt{};
  Hash nf{};
  Hash chain_id{};
  uint64_t gross = 0;
  uint64_t fee = 0;
  uint32_t slot = 0;

  WOutput output() const { return {amount, owner, salt, slot}; }
};

struct WBlock {
  uint64_t height = 0;
  Hash hash{};
  Hash prev_hash{};
  int64_t time = 0;
  int64_t mediantime = 0;
  std::vector<WTx> txs;
  std::vector<uint32_t> matured_slots;
  std::vector<WRelease> releases;
};

// A coin owned by this wallet, discovered by scanning block bodies.
struct Coin {
  Hash commitment{};
  uint64_t amount = 0;
  OwnerRoot owner{};
  Salt salt{};
  Hash txid{};
  uint32_t vout = 0;
  uint64_t height = 0;
  Hash block_hash{};
  bool coinbase = false;
  bool spent = false;
  uint64_t spent_height = 0;
  Hash spent_txid{};
  std::optional<uint32_t> slot;
  uint32_t tx_position = 0;
  uint32_t spent_tx_position = 0;
  uint32_t spent_input = 0;

  uint32_t placement_slot() const {
    if (!slot)
      throw std::invalid_argument("INPUT_SLOT_REQUIRED: the wallet has no confirmed placement for this input");
    return *slot;
  }

  // True when the coin is not a coinbase, or the coinbase has reached maturity depth.
  bool mature(uint64_t tip) const {
    if (!coinbase)
      return true;
    // Depth form avoids overflow: a hostile height near UINT64_MAX must not read as mature.
    return tip >= height && tip - height >= g_coinbase_maturity;
  }
  // True when the coin is deep enough (d blocks, or maturity for coinbase) to be signed.
  bool confirmed(uint64_t tip, uint64_t d) const {
    const uint64_t need = coinbase ? (g_coinbase_maturity > d ? g_coinbase_maturity : d) : d;
    return tip >= height && tip - height >= need;
  }
  // Blocks of maturity reached, capped at the maturity depth, for the UI progress line.
  uint64_t maturity_progress(uint64_t tip) const {
    if (!coinbase)
      return g_coinbase_maturity;
    uint64_t age = tip >= height ? tip - height : 0;
    return std::min<uint64_t>(g_coinbase_maturity, age);
  }
};

// A precomputed expected payment (one commitment) the wallet watches for.
struct Invoice {
  uint64_t amount = 0;
  OwnerRoot owner{};
  Salt salt{};
  Hash commitment{};
  bool paid = false;
  uint64_t paid_height = 0;
};

}

#endif
