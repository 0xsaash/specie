// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// BitcoinSource over the Esplora REST API, so specie-anchord can follow public Bitcoin
// infrastructure without a local bitcoind. HTTP is an injected GET fetcher (the daemon wires curl,
// tests wire canned responses).
// Esplora is trusted for delivery only; SpvHeaderChain validates header proof of work. Esplora has
// no OP_RETURN index, so anchor scanning walks every transaction output and is capped; it suits
// bring-up, testnet and header tracking, while bitcoind RPC is the right source on mainnet.

#ifndef SPECIE_ANCHOR_ESPLORA_SOURCE_H
#define SPECIE_ANCHOR_ESPLORA_SOURCE_H

#include "anchor/anchor_sync.h"

#include <cstdint>
#include <functional>
#include <optional>
#include <string>

namespace specie::anchor {

// Reads Bitcoin blocks and their SPCA anchors from an Esplora HTTP endpoint.
class EsploraSource : public BitcoinSource {
public:
  using Fetch = std::function<std::string(const std::string& path)>;
  // Per-block transaction scan bound, above Bitcoin's consensus maximum of about 16,666.
  static constexpr int kMaxBlockTxScan = 20000;

  explicit EsploraSource(Fetch fetch,
                         int scan_tx_cap = kMaxBlockTxScan,
                         AnchorMagic expected_magic = ANCHOR_MAGIC_MAINNET)
      : m_fetch(std::move(fetch)), m_scan_tx_cap(scan_tx_cap), m_expected_magic(expected_magic) {}

  int64_t GetTipHeight() override;
  std::optional<SourceBlock> GetBlock(int64_t height) override;

private:
  void ScanAnchors(const std::string& block_hash, SourceBlock& sb);

  Fetch m_fetch;
  int m_scan_tx_cap;
  AnchorMagic m_expected_magic;
};

}

#endif
