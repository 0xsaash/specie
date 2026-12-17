// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the consolidation planner.
// Covers MAX_INPUTS-ary (32-ary) cross-block reduction, target_count, budget caps, carrying a
// singleton coin forward, and value conservation across the whole plan.

#include <cstdint>
#include <map>
#include <vector>

#include "test_util.h"
#include "specie/wallet/consolidation.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"

using namespace specie::wallet;

class CounterSalt : public SaltSource {
public:
  Salt next() override {
    Salt s{};
    uint32_t v = ++ctr_;
    for (int b = 0; b < 4; b++)
      s[b] = uint8_t(v >> (8 * b));
    return s;
  }
  uint32_t ctr_ = 0;
};

static OwnerRoot mkowner(uint8_t b) {
  OwnerRoot o{};
  o[0] = b;
  return o;
}
static std::vector<Coin> coins_n(int n, uint64_t each) {
  std::vector<Coin> v;
  for (int i = 0; i < n; i++) {
    Coin c;
    c.amount = each;
    c.commitment[0] = uint8_t(i + 1);
    c.commitment[1] = uint8_t((i + 1) >> 8);
    c.owner = mkowner(0xA0);
    v.push_back(c);
  }
  return v;
}

static bool conserves(const std::vector<Coin>& start, const ConsolidationPlan& p) {
  std::map<Hash, uint64_t> amt;
  for (const auto& c : start)
    amt[c.commitment] = c.amount;
  for (const auto& tx : p.txs) {
    uint64_t s = 0;
    for (const auto& ic : tx.input_commitments) {
      auto it = amt.find(ic);
      if (it == amt.end())
        return false;
      s += it->second;
    }
    if (s != tx.output_amount + tx.fee)
      return false;
    amt[tx.output_commitment] = tx.output_amount;
  }
  return true;
}

int main() {
  const OwnerRoot DEST = mkowner(0xDD);

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    auto start = coins_n(2 * MAX_INPUTS + 2, 20000);
    auto p = planner.plan(start, DEST, ConsolidationBudget{});
    CHECK(p.txs.size() == 4);
    CHECK(p.rounds == 2);
    CHECK(p.projected_coin_count == 1);
    uint64_t expected_fees = 0;
    for (const auto& tx : p.txs)
      expected_fees += fee_for(tx.input_commitments.size(), 1) + sec_fee_at_height(tx.output_amount + tx.fee, 0);
    CHECK(p.total_fee == expected_fees);
    CHECK(!p.budget_limited);
    CHECK(conserves(start, p));
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    auto start = coins_n(MAX_INPUTS, 10'000'000);
    auto p0 = planner.plan(start, DEST, ConsolidationBudget{});
    ConsolidationBudget bh;
    bh.base_fee = 20000;
    auto ph = planner.plan(start, DEST, bh);
    const uint64_t security = sec_fee_at_height(MAX_INPUTS * 10'000'000ull, 0);
    CHECK_MSG(p0.total_fee == fee_for(MAX_INPUTS, 1) + security &&
                  ph.total_fee == realized_fee_for(MAX_INPUTS, 1, 22500) + security && ph.total_fee > p0.total_fee,
              "high baseFee raises the consolidation fee_max ceiling (was: rate-1 -> frozen)");
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    auto start = coins_n(2 * MAX_INPUTS + 2, 20000);
    ConsolidationBudget b;
    b.target_count = 3;
    auto p = planner.plan(start, DEST, b);
    CHECK(p.projected_coin_count == 3);
    CHECK(p.rounds == 1);
    CHECK(p.txs.size() == 3);
    CHECK(conserves(start, p));
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    auto start = coins_n(2 * MAX_INPUTS + 2, 20000);
    ConsolidationBudget b;
    b.max_txs = 2;
    auto p = planner.plan(start, DEST, b);
    CHECK(p.txs.size() == 2);
    CHECK(p.budget_limited);
    CHECK(p.projected_coin_count == 4);
    CHECK(conserves(start, p));
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    auto start = coins_n(MAX_INPUTS + 1, 20000);
    auto p = planner.plan(start, DEST, ConsolidationBudget{});
    CHECK(p.txs.size() == 2);
    CHECK(p.rounds == 2);
    CHECK(p.projected_coin_count == 1);
    CHECK(conserves(start, p));
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    auto start = coins_n(1, 20000);
    auto p = planner.plan(start, DEST, ConsolidationBudget{});
    CHECK(p.txs.empty());
    CHECK(p.rounds == 0);
    CHECK(p.projected_coin_count == 1);
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    auto start = coins_n(2 * MAX_INPUTS + 2, 20000);
    auto p = planner.plan(start, DEST, ConsolidationBudget{});
    for (const auto& tx : p.txs) {
      CHECK(tx.input_commitments.size() >= 2 && tx.input_commitments.size() <= size_t(MAX_INPUTS));
      CHECK(tx.output_amount >= uint64_t(FLOOR_UNITS));
      CHECK(tx.output_owner == DEST);
    }
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    auto dust = coins_n(2 * MAX_INPUTS, 100);
    auto p = planner.plan(dust, DEST, ConsolidationBudget{});
    CHECK_MSG(p.txs.empty(), "no consolidation tx is produced for a pure-dust set (was: underflowed output)");
    CHECK_MSG(p.projected_coin_count == dust.size(), "dust coins are carried forward, none lost");
    for (const auto& tx : p.txs)
      CHECK(tx.output_amount <= uint64_t(A_MAX));
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    std::vector<Coin> mixed;
    {
      Coin big;
      big.amount = 50'000'000;
      big.commitment[0] = 0xEE;
      big.owner = mkowner(0xA0);
      mixed.push_back(big);
    }
    auto dust = coins_n(MAX_INPUTS - 1, 100);
    for (auto& c : dust)
      mixed.push_back(c);
    auto p = planner.plan(mixed, DEST, ConsolidationBudget{});
    CHECK_MSG(!p.txs.empty(), "a batch clearing fee+FLOOR consolidates (dust included via the aggregate)");
    for (const auto& tx : p.txs)
      CHECK(tx.output_amount <= uint64_t(A_MAX) && tx.output_amount > 0);
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    auto start = coins_n(int(MAX_INPUTS), uint64_t(A_MAX) / 3);
    auto p = planner.plan(start, DEST, ConsolidationBudget{});
    bool overflow = false;
    for (const auto& tx : p.txs)
      if (tx.output_amount > uint64_t(A_MAX))
        overflow = true;
    CHECK_MSG(!overflow, "no output exceeds A_max (uncapped, a full MAX_INPUTS batch overflowed the field)");
    CHECK_MSG(!p.txs.empty(), "the A_max-capped batch still consolidates a sub-A_max group");
    CHECK(conserves(start, p));
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    const uint64_t total = fee_for(2, 1) + uint64_t(FLOOR_UNITS) + 5;
    std::vector<Coin> start;
    {
      Coin a;
      a.amount = total / 2;
      a.commitment[0] = 0xC1;
      a.owner = mkowner(0xA0);
      start.push_back(a);
    }
    {
      Coin b;
      b.amount = total - total / 2;
      b.commitment[0] = 0xC2;
      b.owner = mkowner(0xA0);
      start.push_back(b);
    }
    ConsolidationBudget b0;
    b0.height = 0;
    const auto p0 = planner.plan(start, DEST, b0);
    CHECK_MSG(
        p0.txs.empty() && p0.projected_coin_count == 2,
        "epoch 0 (4 bps from genesis): batch just over fee+FLOOR has output-sec < FLOOR -> carried forward (was: sec=0 consolidated)");
    ConsolidationBudget b6;
    b6.height = 6 * 210000;
    const auto p6 = planner.plan(start, DEST, b6);
    CHECK_MSG(p6.txs.empty() && p6.projected_coin_count == 2,
              "epoch 6: a batch whose output−sec < FLOOR is carried forward, NOT minted BelowFloor (frozen)");
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    const uint64_t total = fee_for(2, 1) + uint64_t(FLOOR_UNITS);
    std::vector<Coin> two;
    {
      Coin a;
      a.amount = total / 2;
      a.commitment[0] = 0xB1;
      a.owner = mkowner(0xA0);
      two.push_back(a);
    }
    {
      Coin b;
      b.amount = total - total / 2;
      b.commitment[0] = 0xB2;
      b.owner = mkowner(0xA0);
      two.push_back(b);
    }
    ConsolidationBudget b0;
    b0.height = 0;
    const auto p = planner.plan(two, DEST, b0);
    CHECK_MSG(p.txs.empty(),
              "Σ == fee+FLOOR: output - sec < FLOOR -> carried forward (was: sec=0 minted output == FLOOR)");
  }

  {
    CounterSalt salts;
    ConsolidationPlanner planner(salts);
    auto coins = coins_n(MAX_INPUTS, 20000);
    coins.push_back(coins.back());
    const auto twin = coins.back().commitment;
    auto plan = planner.plan(coins, DEST, ConsolidationBudget{});
    bool paired = false;
    for (const auto& tx : plan.txs) {
      auto count = std::count(tx.input_commitments.begin(), tx.input_commitments.end(), twin);
      CHECK(count != 1);
      paired |= count == 2;
    }
    CHECK(paired);
  }

  TU_DONE();
}
