// Checks block emission and cumulative issued supply at the halving boundaries.
// Emission starts at 50000000 units, halves every HALVING_INTERVAL (210000) heights and reaches 0
// at height 5460000. Pinned heights are compared against emission(), and a loop that sums emission
// over heights is compared with known cumulative totals, including the terminal supply.
#include "ledger.hpp"
#include <algorithm>
#include <cstdint>
#include <cstdio>
using namespace specie_core;
struct Point {
  uint64_t height, units;
};
static constexpr Point emission_cases[] = {
    {0, 50000000},
    {1, 50000000},
    {209999, 50000000},
    {210000, 25000000},
    {210001, 25000000},
    {419999, 25000000},
    {420000, 12500000},
    {1260000, 781250},
    {5459999, 1},
    {5460000, 0},
};
static constexpr Point issued_cases[] = {
    {1, 50000000},
    {2, 100000000},
    {210000, 10499975000000},
    {420000, 15749962500000},
    {840000, 19687453125000},
    {13440000, 20999947480000},
};
static uint64_t issued(uint64_t f) {
  uint64_t total = 0, h = 1;
  while (h <= f) {
    const uint64_t end = std::min((h / HALVING_INTERVAL + 1) * HALVING_INTERVAL - 1, f);
    total += (end - h + 1) * emission(h);
    h = end + 1;
  }
  return total;
}
int main() {
  int failed = 0;
  auto check = [&](const char* name, bool ok) {
    if (!ok) {
      std::fprintf(stderr, "FAIL %s\n", name);
      ++failed;
    }
  };
  check("initial", EMISSION_INITIAL == 50000000);
  check("halving interval", HALVING_INTERVAL == 210000);
  for (const auto& c : emission_cases)
    check("emission", emission(c.height) == c.units);
  for (const auto& c : issued_cases)
    check("issued", issued(c.height) == c.units);
  check("terminal", issued(64 * HALVING_INTERVAL) == 20999947480000ULL);
  if (failed)
    return 1;
  std::puts("==== emission-supply direct checks: PASS ====");
  return 0;
}
