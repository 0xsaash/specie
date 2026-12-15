// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks node_sync_ok, the node-sync decision that gates signing.
// The node must be at the network tip (not in initial block download and blocks == headers) and report
// at least min_peers connections. This stops a single malicious peer from eclipsing the wallet onto a
// fork whose chain floor undercounts, which would lead to XMSS leaf reuse.
// The predicate is pure, so the test needs no node and no key generation.

#include "specie/wallet/chain_client.h"

#include <cstdio>

using specie::wallet::node_sync_ok;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

int main() {
  Check(node_sync_ok(false, 100, 100, 5, 3), "at tip + 5 peers >= min 3 -> synced");
  Check(node_sync_ok(false, 100, 100, 3, 3), "exactly min_peers -> synced (>=)");

  Check(!node_sync_ok(true, 100, 100, 5, 3), "initial-block-download -> NOT synced");
  Check(!node_sync_ok(false, 99, 100, 5, 3), "blocks < headers (node behind its own headers) -> NOT synced");
  Check(!node_sync_ok(false, 100, 100, 2, 3),
        "only 2 peers < min 3 -> NOT synced (raise the bar against a single-peer eclipse)");
  Check(!node_sync_ok(false, 100, 100, 1, 3), "1 peer < min 3 -> NOT synced (the old nconn>=1 gap)");

  Check(node_sync_ok(false, 100, 100, 0, 0), "regtest min_peers 0 -> peer count irrelevant, still at tip");
  Check(!node_sync_ok(true, 100, 100, 0, 0), "regtest min_peers 0 but IBD -> still NOT synced");

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
