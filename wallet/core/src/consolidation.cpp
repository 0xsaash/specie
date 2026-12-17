// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Consolidation planner: merges many small coins into few larger ones to keep the wallet spendable.
// Each round groups coins into batches of at most MAX_INPUTS whose sum stays within the maximum
// amount, and emits one transaction per batch paying the sum minus the fee to a destination owner.
// Rounds repeat on the outputs until the target coin count is reached or the budget runs out.
// Batches whose output would fall below the dust floor are carried forward unconsolidated.

#include "specie/wallet/consolidation.h"

#include <algorithm>
#include <stdexcept>

#include "specie/wallet/abi.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"

namespace specie::wallet {

namespace {
struct Item {
  Hash commitment;
  uint64_t amount;
};
}

ConsolidationPlan ConsolidationPlanner::plan(const std::vector<Coin>& spendable,
                                             const OwnerRoot& dest,
                                             const ConsolidationBudget& budget) {
  std::vector<Item> work;
  work.reserve(spendable.size());
  for (const auto& c : spendable)
    work.push_back(Item{c.commitment, c.amount});

  ConsolidationPlan p;
  uint32_t round = 0;

  while (work.size() > budget.target_count) {
    std::vector<Item> next;
    bool progressed = false;
    bool stop = false;

    std::stable_sort(work.begin(), work.end(), [](const auto& a, const auto& b) {
      return a.commitment < b.commitment;
    });
    for (size_t i = 0; i < work.size();) {
      const size_t avail = std::min<size_t>(size_t(MAX_INPUTS), work.size() - i);
      size_t batch = 0;
      uint64_t sum = 0;
      while (batch < avail && sum + work[i + batch].amount <= uint64_t(A_MAX)) {
        sum += work[i + batch].amount;
        ++batch;
      }
      // Move a boundary that would split an equal-commitment group back to its first member.
      if (i + batch < work.size())
        while (batch && work[i + batch - 1].commitment == work[i + batch].commitment)
          --batch;
      if (!batch) {
        size_t end = i + 1;
        while (end < work.size() && work[end].commitment == work[i].commitment)
          ++end;
        if (end - i > size_t(MAX_INPUTS))
          throw std::runtime_error("TWIN_INPUT_LIMIT: consolidation group exceeds MAX_INPUTS");
        next.insert(next.end(), work.begin() + i, work.begin() + end);
        i = end;
        continue;
      }
      if (batch < 2) {
        next.push_back(work[i]);
        i += 1;
        continue;
      }

      // tx.fee is a signed ceiling: the node burns a size-scaled realized fee that must not exceed it.
      // A flat ceiling would be rejected for multi-input transactions.
      uint64_t fee = fee_ceiling_for(uint64_t(batch), 1, budget.base_fee);
      if (p.txs.size() + 1 > budget.max_txs || p.total_fee + fee > budget.max_total_fee) {
        p.budget_limited = true;
        stop = true;
        for (size_t j = i; j < work.size(); ++j)
          next.push_back(work[j]);
        break;
      }

      const uint64_t sec = sec_fee_at_height(sum, budget.height);
      // The node floats the output to sum - realized fee - security fee; at the ceiling it must still
      // be at least FLOOR, or the signed inputs become unspendable.
      if (sum < fee + uint64_t(FLOOR_UNITS) + sec) {
        for (size_t j = 0; j < batch; ++j)
          next.push_back(work[i + j]);
        i += batch;
        continue;
      }
      ConsolidationTx tx;
      tx.round = round;
      for (size_t j = 0; j < batch; ++j)
        tx.input_commitments.push_back(work[i + j].commitment);
      tx.fee = fee;
      tx.output_amount = sum - fee;
      tx.output_owner = dest;
      tx.output_salt = salts_.next();
      if (specie_commit(tx.output_amount, dest.data(), tx.output_salt.data(), tx.output_commitment.data()) !=
          SPECIE_SIG_VALID)
        throw std::runtime_error("consolidation: specie_commit failed (non-canonical amount/owner/salt)");

      p.txs.push_back(tx);
      p.total_fee += fee;
      next.push_back(Item{tx.output_commitment, tx.output_amount});
      progressed = true;
      i += batch;
    }

    work.swap(next);
    round++;
    if (stop)
      break;
    if (!progressed)
      break;
  }

  p.rounds = round;
  p.projected_coin_count = work.size();
  return p;
}

}
