// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests select_sweep, the coin selection of the one-shot planted-owner sweep (spec §planted).
// A wrong subset would strand the owner's coins, so each rule is pinned: depth gate, dedup by
// commitment, base-fee-aware marginal cost, MAX_INPUTS cap, output capacity (A_MAX per output),
// skipping coins whose sum would overflow the output at any fee, value ordering, empty input,
// and clamping of n_out to MAX_OUTPUTS.

#include <cstdint>
#include <vector>

#include "test_util.h"
#include "specie/wallet/consts.h"
#include "specie/wallet/fee_model.h"
#include "specie/wallet/sweep.h"
#include "specie/wallet/tx_builder.h"

using namespace specie::wallet;

namespace {
Coin mkcoin(uint64_t amount, uint64_t height, uint8_t cid) {
  Coin c;
  c.amount = amount;
  c.height = height;
  c.coinbase = false;
  c.owner.fill(0x7A);
  c.commitment.fill(cid);
  return c;
}
uint64_t total(const std::vector<Coin>& v) {
  uint64_t s = 0;
  for (const auto& c : v)
    s += c.amount;
  return s;
}
bool has(const std::vector<Coin>& v, uint8_t cid) {
  for (const auto& c : v)
    if (c.commitment[0] == cid)
      return true;
  return false;
}
}

int main() {
  const uint64_t TIP = 1000;
  const uint64_t DEEP = 100;
  const uint64_t SHALLOW = TIP;
  const uint64_t AM = uint64_t(A_MAX);

  {
    auto sel = select_sweep({mkcoin(1000000, DEEP, 1), mkcoin(1000000, SHALLOW, 2)}, TIP, 1);
    CHECK(sel.size() == 1 && has(sel, 1) && !has(sel, 2));
  }

  {
    auto sel = select_sweep({mkcoin(1000000, DEEP, 5), mkcoin(1000000, DEEP, 5)}, TIP, 1);
    CHECK(sel.size() == 1);
  }

  {
    auto lo = select_sweep({mkcoin(10000, DEEP, 9)}, TIP, 1, 0);
    auto hi = select_sweep({mkcoin(10000, DEEP, 9)}, TIP, 1, 20000);
    CHECK(lo.size() == 1 && hi.empty());
  }

  {
    std::vector<Coin> coins;
    for (int i = 0; i < int(MAX_INPUTS) + 5; i++)
      coins.push_back(mkcoin(1000000, DEEP, uint8_t(i)));
    auto sel = select_sweep(coins, TIP, 1);
    CHECK(sel.size() == size_t(MAX_INPUTS));
  }

  {
    auto one = select_sweep({mkcoin(AM, DEEP, 1), mkcoin(AM, DEEP, 2)}, TIP, 1);
    CHECK(one.size() == 1 && total(one) <= AM + fee_for(1, 1));
    auto two = select_sweep({mkcoin(AM, DEEP, 1), mkcoin(AM, DEEP, 2)}, TIP, 2);
    CHECK(two.size() == 2 && total(two) <= 2 * AM + fee_for(2, 2));
  }

  {
    auto sel =
        select_sweep({mkcoin(AM - 1000, DEEP, 1), mkcoin(AM, DEEP, 2), mkcoin(500, DEEP, 3), mkcoin(999, DEEP, 4)},
                     TIP,
                     1);
    CHECK(has(sel, 2));
    CHECK(!has(sel, 1));
    CHECK(total(sel) <= AM);
  }

  {
    auto sel = select_sweep({mkcoin(AM, DEEP, 1), mkcoin(2500000, DEEP, 2)}, TIP, 1);
    CHECK_MSG(sel.size() == 1 && has(sel, 1),
              "sweep SKIPS the coin that pushes Σ past A_max + sec (was: included -> output overflows at low fee)");
    CHECK_MSG(total(sel) <= AM + sec_fee_at_height(total(sel), TIP),
              "swept Σ ≤ A_max + sec, so the floating output cannot overflow at any realized fee");
  }

  {
    auto sel = select_sweep({mkcoin(1000000, DEEP, 1), mkcoin(100, DEEP, 2)}, TIP, 1);
    CHECK(sel.size() == 1 && has(sel, 1) && !has(sel, 2));
    CHECK(100 <= FEE_INPUT_VBYTES);
  }

  {
    auto sel = select_sweep({mkcoin(3000000, DEEP, 1), mkcoin(1000000, DEEP, 2), mkcoin(5000000, DEEP, 3)}, TIP, 1);
    CHECK(sel.size() == 3);
    CHECK(has(sel, 1) && has(sel, 2) && has(sel, 3));
  }

  {
    CHECK(select_sweep({}, TIP, 1).empty());
    CHECK(select_sweep({mkcoin(1000000, SHALLOW, 1)}, TIP, 1).empty());
  }

  {
    std::vector<Coin> coins = {mkcoin(3000000, DEEP, 1), mkcoin(1000000, DEEP, 2), mkcoin(5000000, DEEP, 3)};
    auto huge = select_sweep(coins, TIP, 1 << 30, 0);
    auto capped = select_sweep(coins, TIP, MAX_OUTPUTS, 0);
    CHECK(huge.size() == capped.size());
    CHECK(huge.size() == 3);
  }

  {
    Coin a = mkcoin(1000000, DEEP, 5), b = a;
    a.slot = 0;
    b.slot = 8;
    const auto swept = select_sweep({a, b}, TIP, 1);
    CHECK(swept.size() == 2 && total(swept) == 2000000);
    b.height = SHALLOW;
    CHECK(select_sweep({a, b}, TIP, 1).empty());
  }
  {
    auto plan = plan_sweep_amounts({mkcoin(AM, DEEP, 1), mkcoin(AM - 1, DEEP, 2)}, TIP, 0);
    CHECK(plan.outputs.size() == 2 && plan.value == 2 * AM - 1);
    CHECK(plan.fee == fee_ceiling_for(2, 2, 0) + security_fee_ceiling(plan.value, TIP));
    CHECK(plan.outputs[0] == AM && plan.outputs[1] == AM - 1 - plan.fee);
    bool refused = false;
    try {
      (void)plan_sweep_amounts({mkcoin(FLOOR_UNITS, DEEP, 1)}, TIP, 0);
    } catch (const BuildError&) {
      refused = true;
    }
    CHECK_MSG(refused, "an uneconomic sweep cannot produce a quote");
  }
  TU_DONE();
}
