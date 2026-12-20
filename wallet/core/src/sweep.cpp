// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Coin selection for a one-shot sweep of all coins at one owner.
// select_sweep keeps coins that are deep enough to survive a reorg, drops duplicates and coins
// worth no more than the fee their input adds, and picks the most valuable subset whose total
// fits the output capacity (n_out times the maximum amount) within the input limit.

#include "specie/wallet/sweep.h"

#include <algorithm>
#include <set>
#include <map>
#include <tuple>

#include "specie/wallet/tx_builder.h"

#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"

namespace specie::wallet {

// Cover the gross value even if the fee at inclusion falls below the quoted ceiling.
uint64_t sweep_output_count(uint64_t value) {
  return value == 0 ? 1 : 1 + (value - 1) / uint64_t(A_MAX);
}

SweepAmounts plan_sweep_amounts(const std::vector<Coin>& selected, uint64_t tip, uint64_t base_fee) {
  if (selected.empty() || selected.size() > size_t(MAX_INPUTS))
    throw BuildError("invalid sweep input count");
  SweepAmounts plan;
  for (const auto& coin : selected) {
    if (coin.amount > uint64_t(A_MAX))
      throw BuildError("invalid sweep input amount");
    plan.value += coin.amount;
  }
  const auto count = sweep_output_count(plan.value);
  if (count > uint64_t(MAX_OUTPUTS))
    throw BuildError("TWIN_OUTPUT_LIMIT: sweep exceeds the available output capacity");
  plan.fee = fee_ceiling_for(selected.size(), count, base_fee) + security_fee_ceiling(plan.value, tip);
  const uint64_t fixed = plan.value / count;
  if (plan.fee > uint64_t(A_MAX) || fixed < plan.fee + uint64_t(FLOOR_UNITS))
    throw BuildError("NOTHING_TO_SWEEP: swept value does not clear fee + FLOOR + security fee");
  for (uint64_t j = 0; j < count; ++j)
    plan.outputs.push_back(fixed + (j < plan.value % count ? 1 : 0));
  plan.outputs.back() -= plan.fee;
  return plan;
}

// Selects the coins to sweep so the resulting transaction stays buildable at any base fee.
std::vector<Coin> select_sweep(std::vector<Coin> at_owner, uint64_t tip, int n_out, uint64_t base_fee) {
  if (n_out < 1)
    n_out = 1;
  if (n_out > MAX_OUTPUTS)
    n_out = MAX_OUTPUTS;

  std::map<Hash, std::vector<Coin>> groups;
  std::set<std::tuple<Hash, uint64_t, Hash, uint32_t, uint32_t, std::optional<uint32_t>>> seen;
  for (const auto& c : at_owner) {
    if (!c.spent && seen.emplace(c.commitment, c.height, c.txid, c.tx_position, c.vout, c.slot).second)
      groups[c.commitment].push_back(c);
  }
  std::vector<const std::vector<Coin>*> order;
  for (const auto& [commitment, group] : groups)
    order.push_back(&group);
  std::stable_sort(order.begin(), order.end(), [](const auto* a, const auto* b) {
    if ((a->size() > 1) != (b->size() > 1))
      return a->size() > 1;
    return a->front().amount > b->front().amount;
  });
  const uint64_t cap = uint64_t(n_out) * uint64_t(A_MAX);
  std::vector<Coin> sel;
  uint64_t sum = 0;
  for (const auto* group : order) {
    if (std::any_of(group->begin(), group->end(), [&](const Coin& c) { return !c.confirmed(tip, CONFIRM_DEPTH_D); }))
      continue;
    if (group->size() > size_t(MAX_INPUTS))
      throw BuildError("TWIN_INPUT_LIMIT: equal-commitment coins exceed MAX_INPUTS");
    if (sel.size() + group->size() > size_t(MAX_INPUTS))
      continue;
    const uint64_t value = group->front().amount * group->size();
    const uint64_t fee_with = fee_ceiling_for(sel.size() + group->size(), uint64_t(n_out), base_fee);
    const uint64_t fee_without = sel.empty() ? 0 : fee_ceiling_for(sel.size(), uint64_t(n_out), base_fee);
    const uint64_t candidate = sum + value;
    if (value <= fee_with - fee_without || candidate > cap + sec_fee_at_height(candidate, tip))
      continue;
    sel.insert(sel.end(), group->begin(), group->end());
    sum = candidate;
  }
  return sel;
}

}
