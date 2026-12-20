// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// One-shot sweep selection for a planted or reused owner.
// A reused owner may rest several coins, but its one-time key signs exactly once, so the only safe
// multi-coin spend is a single transaction taking a subset of them together. A signed but
// unbuildable sweep would burn the owner's only message and strand every input, so the selection
// is a pure, heavily tested function.

#ifndef SPECIE_WALLET_SWEEP_H
#define SPECIE_WALLET_SWEEP_H

#include <vector>

#include "specie/wallet/coin.h"

namespace specie::wallet {

// Gross input value, fee ceiling, and the minimum amount at each output in wire order.
struct SweepAmounts {
  uint64_t value = 0;
  uint64_t fee = 0;
  std::vector<uint64_t> outputs;
};

uint64_t sweep_output_count(uint64_t value);
SweepAmounts plan_sweep_amounts(const std::vector<Coin>& selected, uint64_t tip, uint64_t base_fee);

// Take the most valuable subset fitting n_out*A_max + fee, not the top MAX_INPUTS coins,
// which overflows capacity for near-A_max coins.
// Selects the coins a single sweep to n_out self outputs may spend (depth-gated, grouped by commitment).
std::vector<Coin> select_sweep(std::vector<Coin> at_owner, uint64_t tip, int n_out, uint64_t base_fee = 0);

}

#endif
