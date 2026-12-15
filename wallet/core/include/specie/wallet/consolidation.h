// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The consolidation planner.
// Fan-in is bounded to MAX_INPUTS per tx, so reducing many coins to few takes a MAX_INPUTS-ary tree
// executed across blocks; a round's outputs are spent in the next, never in the same block.
// The planner is pure logic over the spendable coins: it emits the consolidation txs (each with up
// to MAX_INPUTS inputs and one output to a destination owner, size-based fee), projects the
// resulting coins, and honors the budget caps.

#ifndef SPECIE_WALLET_CONSOLIDATION_H
#define SPECIE_WALLET_CONSOLIDATION_H

#include <cstdint>
#include <vector>

#include "specie/wallet/coin.h"
#include "specie/wallet/salt_source.h"

namespace specie::wallet {

// One planned consolidation tx: its inputs, the single output, fee and projected commitment.
struct ConsolidationTx {
  uint32_t round = 0;
  std::vector<Hash> input_commitments;
  uint64_t output_amount = 0;
  OwnerRoot output_owner{};
  Salt output_salt{};
  uint64_t fee = 0;
  Hash output_commitment{};
};

// Limits for a plan: target coin count, tx count, total fee, plus fee-sizing inputs.
struct ConsolidationBudget {
  uint64_t target_count = 1;
  uint32_t max_txs = 0xFFFFFFFFu;
  uint64_t max_total_fee = ~0ull;
  uint64_t height = 0;
  uint64_t base_fee = 0;
};

// The planned txs with round count, total fee, projected coin count and budget flag.
struct ConsolidationPlan {
  std::vector<ConsolidationTx> txs;
  uint32_t rounds = 0;
  uint64_t total_fee = 0;
  uint64_t projected_coin_count = 0;
  bool budget_limited = false;
};

// Builds consolidation plans from spendable coins.
class ConsolidationPlanner {
public:
  explicit ConsolidationPlanner(SaltSource& salts) : salts_(salts) {}

  // Plans consolidating spendable into dest down to the target count or until a cap is hit.
  ConsolidationPlan plan(const std::vector<Coin>& spendable, const OwnerRoot& dest, const ConsolidationBudget& budget);

private:
  SaltSource& salts_;
};

}

#endif
