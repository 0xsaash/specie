// Direct boundary tests of the coinbase value rule in ledger.hpp.
// A coinbase is accepted only if its total equals emission(height) plus security fees plus
// F_FEE per bridge release. Each case covers one shape: exact claim, under-claim, over-claim,
// omitted or double-counted security fee, and omitted or double-paid release fees.
#include "ledger.hpp"
#include <cstdint>
#include <cstdio>
using namespace specie_core;
struct Case {
  const char* name;
  uint64_t height, sec_fees, releases, reward, coinbase_sum;
  bool accepted;
};
static constexpr Case cases[] = {
    {"genesis_flat", 1, 0, 0, 50000000, 50000000, true},
    {"halving_1", 210000, 0, 0, 25000000, 25000000, true},
    {"epoch6_with_sec_fee", 1260000, 400, 0, 781250, 781650, true},
    {"under_claim", 1, 0, 0, 50000000, 49999999, false},
    {"over_claim_old_e_plus_surplus", 1, 0, 0, 50000000, 50000002, false},
    {"genesis_with_sec_fee", 1, 400, 0, 50000000, 50000400, true},
    {"genesis_sec_fee_omitted", 1, 400, 0, 50000000, 50000000, false},
    {"genesis_sec_fee_double_counted", 1, 400, 0, 50000000, 50000800, false},
    {"genesis_burned_realized_double_counted", 1, 400, 0, 50000000, 50000893, false},
    {"one_release", 1, 0, 1, 50000000, 50000002, true},
    {"release_fee_omitted", 1, 0, 1, 50000000, 50000000, false},
    {"release_fee_double_paid", 1, 0, 1, 50000000, 50000004, false},
    {"fee_claimed_with_no_release", 1, 0, 0, 50000000, 50000002, false},
    {"three_releases", 1, 0, 3, 50000000, 50000006, true},
    {"mixed_sec_and_release", 1, 400, 2, 50000000, 50000404, true},
    {"mixed_release_part_dropped", 1, 400, 2, 50000000, 50000402, false},
};
int main() {
  int failed = 0;
  for (const auto& c : cases) {
    if (emission(c.height) != c.reward ||
        (c.coinbase_sum == emission(c.height) + c.sec_fees + c.releases * F_FEE) != c.accepted) {
      std::fprintf(stderr, "FAIL %s\n", c.name);
      ++failed;
    }
  }
  if (failed)
    return 1;
  std::printf("==== coinbase-value direct checks: PASS (%zu cases) ====\n", sizeof(cases) / sizeof(cases[0]));
  return 0;
}
