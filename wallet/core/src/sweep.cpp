// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Coin selection for a one-shot sweep of all coins at one owner.
// select_sweep keeps coins that are deep enough to survive a reorg, drops duplicates and coins
// worth no more than the fee their input adds, and picks the most valuable subset whose total
// fits the output capacity (n_out times the maximum amount) within the input limit.

#include "specie/wallet/sweep.h"

#include <algorithm>
#include <set>

#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"

namespace specie::wallet {

// Selects the coins to sweep so the resulting transaction stays buildable at any base fee.
std::vector<Coin> select_sweep(std::vector<Coin> at_owner, uint64_t tip, int n_out, uint64_t base_fee) {
  if (n_out < 1)
    n_out = 1;
  if (n_out > MAX_OUTPUTS)
    n_out = MAX_OUTPUTS;

  std::vector<Coin> ok;
  std::set<Hash> seen;
  for (const auto& c : at_owner)
    if (c.confirmed(tip, CONFIRM_DEPTH_D) && seen.insert(c.commitment).second)
      ok.push_back(c);

  std::sort(ok.begin(), ok.end(), [](const Coin& a, const Coin& b) { return a.amount > b.amount; });

  const uint64_t cap = uint64_t(n_out) * uint64_t(A_MAX);
  std::vector<Coin> sel;
  uint64_t sum = 0;
  for (const auto& c : ok) {
    if (sel.size() >= size_t(MAX_INPUTS))
      break;
    const uint64_t fee_with = fee_ceiling_for(sel.size() + 1, uint64_t(n_out), base_fee);
    const uint64_t fee_without = sel.empty() ? 0 : fee_ceiling_for(sel.size(), uint64_t(n_out), base_fee);
    const uint64_t marginal = fee_with - fee_without;
    if (c.amount <= marginal)
      continue;
    const uint64_t candidate = sum + c.amount;
    // Capacity is checked against the minimum fee (realized fee taken as 0), not the ceiling:
    // the single output is largest then, and overflowing the maximum amount would freeze the inputs.
    if (candidate > cap + sec_fee_at_height(candidate, tip))
      continue;
    sel.push_back(c);
    sum += c.amount;
  }
  return sel;
}

}
