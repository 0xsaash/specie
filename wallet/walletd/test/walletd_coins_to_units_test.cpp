// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests coins_to_units, which parses a decimal coin amount into integer micro-units (1e6 per coin).
//
// Well-formed amounts parse exactly. Anything else throws instead of returning a wrong number:
// more than six fractional digits, signs, whitespace, hex, exponents, empty or garbage input,
// and values whose conversion overflows 64 bits.

#include "wallet_rpc.hpp"

#include <cstdio>
#include <string>

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

static bool throws(const std::string& s) {
  try {
    (void)specie::walletd::coins_to_units(s);
    return false;
  } catch (...) {
    return true;
  }
}

int main() {
  using specie::walletd::coins_to_units;

  Check(coins_to_units("12.5") == 12'500'000, "\"12.5\" -> 12_500_000");
  Check(coins_to_units("1") == 1'000'000, "\"1\" -> 1_000_000");
  Check(coins_to_units("0") == 0, "\"0\" -> 0");
  Check(coins_to_units("0.000001") == 1, "\"0.000001\" -> 1 unit");
  Check(coins_to_units("12.34567") == 12'345'670, "\"12.34567\" -> pads to 6 frac digits (5 digits given)");
  Check(coins_to_units("0.123456") == 123'456, "exactly 6 frac digits accepted");
  Check(throws("1.9999999"), "\">6 fractional digits\" REJECTED (was: silently truncated to 6)");

  Check(throws("-1"), "\"-1\" REJECTED (was: strtoull wrapped it to a huge u64)");
  Check(throws("abc"), "\"abc\" REJECTED (was: parsed as 0)");
  Check(throws("1.2.3"), "\"1.2.3\" REJECTED");
  Check(throws("1e6"), "\"1e6\" REJECTED (no scientific notation)");
  Check(throws("0x10"), "\"0x10\" REJECTED (no hex)");
  Check(throws(" 1"), "leading space REJECTED");
  Check(throws("1 "), "trailing space REJECTED");
  Check(throws("+1"), "\"+1\" REJECTED (no sign)");
  Check(throws(""), "empty string REJECTED");
  Check(throws("1.5.-"), "garbage frac REJECTED");
  Check(throws("99999999999999999999999"), "u64 overflow (whole) REJECTED");
  Check(throws("18446744073710"), "whole*1e6 overflow REJECTED");

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
