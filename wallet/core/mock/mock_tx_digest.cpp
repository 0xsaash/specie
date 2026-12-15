// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Mock transaction digest for standalone wallet-core tests.
// Serializes fee, counts, and every input coin and output, then fills a 48-byte Hash from two
// SHA-256 passes in counter mode. The result is deterministic and distinct per transaction;
// it is not the consensus digest.

#include "mock_tx_digest.h"

#include "specie/wallet/sha256.h"

#include <algorithm>
#include <cstdint>
#include <vector>

namespace specie::wallet::mock {

Hash digest_tx(const Tx& tx) {
  std::vector<uint8_t> m;
  auto put64 = [&](uint64_t v) {
    for (int i = 0; i < 8; i++)
      m.push_back(uint8_t(v >> (8 * i)));
  };
  put64(tx.fee);
  put64(tx.inputs.size());
  put64(tx.outputs.size());
  for (const auto& in : tx.inputs) {
    put64(in.coin.amount);
    m.insert(m.end(), in.coin.owner.begin(), in.coin.owner.end());
    m.insert(m.end(), in.coin.salt.begin(), in.coin.salt.end());
  }
  for (const auto& o : tx.outputs) {
    put64(o.amount);
    m.insert(m.end(), o.owner.begin(), o.owner.end());
    m.insert(m.end(), o.salt.begin(), o.salt.end());
  }
  Hash h{};
  auto b0 = sha256(m);
  m.push_back(1);
  auto b1 = sha256(m);
  std::copy(b0.begin(), b0.end(), h.begin());
  std::copy(b1.begin(), b1.begin() + 16, h.begin() + 32);
  return h;
}

}
