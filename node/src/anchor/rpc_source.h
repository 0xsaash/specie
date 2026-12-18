// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// BitcoinSource backed by a Bitcoin JSON-RPC node, for the specie-anchord sidecar.
// The JSON to SourceBlock parsing is the pure ParseGetBlockResult, tested against a fixture;
// RpcBitcoinSource is the thin live wrapper that fetches the data and calls it.
// This is the sidecar's live-I/O seam. The parse (endianness, Merkle-branch construction, witness
// stripping) is where bugs would hide, so it is testable without a network.

#ifndef SPECIE_ANCHOR_RPC_SOURCE_H
#define SPECIE_ANCHOR_RPC_SOURCE_H

#include "anchor/anchor_sync.h"
#include "anchor/bitcoin_rpc.h"

#include <univalue.h>

#include <cstdint>
#include <optional>
#include <vector>

namespace specie::anchor {

// Parses a getblock verbosity-2 result and raw header into a SourceBlock; nullopt if header is bad.
std::optional<SourceBlock> ParseGetBlockResult(const UniValue& block,
                                               const std::vector<uint8_t>& header_bytes,
                                               int64_t height,
                                               const AnchorMagic& expected_magic = ANCHOR_MAGIC_MAINNET);

// Fetches blocks from a live Bitcoin RPC node; trusted for delivery only.
class RpcBitcoinSource : public BitcoinSource {
public:
  explicit RpcBitcoinSource(BitcoinRpc& rpc, AnchorMagic expected_magic = ANCHOR_MAGIC_MAINNET)
      : m_rpc(rpc), m_expected_magic(expected_magic) {}
  int64_t GetTipHeight() override;
  std::optional<SourceBlock> GetBlock(int64_t height) override;

private:
  BitcoinRpc& m_rpc;
  AnchorMagic m_expected_magic;
};

}

#endif
