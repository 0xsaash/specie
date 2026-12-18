// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Node identity and empty mempool for tests that run a wallet against a simulated regtest chain.
#pragma once

#include "specie/wallet/chain_client.h"

namespace specie::wallet::test {
struct RegtestChainClient : ChainClient {
  NodeStatus node_status() override {
    const auto height = static_cast<int64_t>(get_block_count()) - 1;
    return {true, false, height, height, 1, "regtest"};
  }
  std::vector<WTx> get_mempool() override { return {}; }
};
}
