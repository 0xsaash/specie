// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the status that listcoins reports for each coin, and that it matches what the send path
// can actually select.
// A confirmed coin shallower than the spend-depth gate reports "unlocking", not "spendable".
// The test pins the boundary at depth D - 1 versus D.
// A coin already committed to a spend reports "in_flight", including a coin frozen in the
// persisted used set after a restart. getbalance available_units excludes such coins.
// Reporting and selection share one predicate, coin_committed, so they cannot drift apart.

#include "wallet_rpc.hpp"

#include "specie/wallet/coin.h"
#include "specie/wallet/consts.h"

#include <cstdio>
#include <string_view>

using specie::wallet::Coin;
using specie::wallet::CONFIRM_DEPTH_D;
using specie::wallet::Hash;
using specie::walletd::coin_committed;
using specie::walletd::coin_unlocking;
using specie::walletd::listcoins_status;
using specie::walletd::WalletContext;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

static Coin at_height(uint64_t height, bool coinbase = false) {
  Coin c{};
  c.height = height;
  c.coinbase = coinbase;
  return c;
}

int main() {
  std::printf("[listcoins-status] coin_unlocking boundary vs CONFIRM_DEPTH_D=%llu\n",
              (unsigned long long)CONFIRM_DEPTH_D);

  const uint64_t H = 100;
  const Coin c = at_height(H);

  auto status =
      [&](const Coin& coin, uint64_t tip, bool maturing = false, bool settling = false, bool committed = false) {
        return std::string_view(listcoins_status(coin, tip, maturing, settling, committed));
      };
  Check(status(c, H) == "unlocking", "same-block (0 depth): unlocking");
  Check(status(c, H + CONFIRM_DEPTH_D - 1) == "unlocking", "one block below depth D: unlocking");
  Check(status(c, H + CONFIRM_DEPTH_D) == "spendable", "exactly at depth D: spendable");
  Check(status(c, H + CONFIRM_DEPTH_D + 50) == "spendable", "well past depth D: spendable");
  Check(status(c, H + CONFIRM_DEPTH_D - 1, true, true) == "maturing", "maturing takes precedence");
  Check(status(c, H + CONFIRM_DEPTH_D - 1, false, true) == "settling", "settling takes precedence");

  const uint64_t deep = H + CONFIRM_DEPTH_D + 50;
  Check(status(c, deep, false, false, true) == "in_flight", "deep + committed: in_flight (not spendable)");
  Check(status(c, deep, false, false, false) == "spendable", "deep + not committed: still spendable");
  Check(status(c, deep, true, false, true) == "maturing", "maturing beats in_flight");
  Check(status(c, deep, false, true, true) == "settling", "settling beats in_flight");
  Check(status(c, H, false, false, true) == "in_flight", "shallow + committed: in_flight beats unlocking");

  Check(status(c, H - 1) == "unlocking", "coin above tip (reorg/unseen): unlocking");

  const Coin cb = at_height(H, true);
  Check(coin_unlocking(cb, H + CONFIRM_DEPTH_D),
        "shallow coinbase: !confirmed at depth D (maturing branch wins in listcoins)");

  std::printf("[parity] coin_committed over a post-restart used_coins freeze\n");
  Coin a = at_height(H);
  a.commitment.fill(0xAA);
  a.amount = 1000;
  Coin b = at_height(H);
  b.commitment.fill(0xBB);
  b.amount = 2000;
  WalletContext w;
  w.used_coins.insert(b.commitment);
  Check(!coin_committed(w, a), "free coin: not committed");
  Check(coin_committed(w, b), "used coin (used_coins, pending_spends empty): committed");
  Check(status(a, deep, false, false, coin_committed(w, a)) == "spendable", "free deep coin: spendable");
  Check(status(b, deep, false, false, coin_committed(w, b)) == "in_flight", "frozen deep coin: in_flight");
  WalletContext wp;
  wp.pending_spends.insert(b.commitment);
  Check(coin_committed(wp, b), "in-flight coin (pending_spends): committed");

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
