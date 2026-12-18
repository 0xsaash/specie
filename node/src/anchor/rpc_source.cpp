// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bitcoin JSON-RPC BitcoinSource and the pure getblock parser it uses.
// ParseGetBlockResult turns a verbosity-2 getblock result plus the raw 80-byte header into a
// SourceBlock: for each transaction with an SPCA output it records the anchor, txid, Merkle
// branch, position and witness-stripped transaction bytes.
// RpcBitcoinSource fetches the header and block over RPC and hands them to the parser.

#include "anchor/rpc_source.h"

#include "anchor/anchor.h"
#include "anchor/anchor_verify.h"
#include "anchor/bitcoin_spv.h"

#include <script/script.h>
#include <util/strencodings.h>

#include <span>
#include <utility>

namespace specie::anchor {

namespace {
// RPC hashes are in display (big-endian) order; FromHex converts to internal byte order.
uint256 FromDisplayHex(const std::string& h) {
  return uint256::FromHex(h).value_or(uint256{});
}
}

std::optional<SourceBlock> ParseGetBlockResult(const UniValue& block,
                                               const std::vector<uint8_t>& header_bytes,
                                               int64_t height,
                                               const AnchorMagic& expected_magic) {
  const auto hdr = spv::BtcHeaderFromBytes(std::span<const uint8_t>(header_bytes.data(), header_bytes.size()));
  if (!hdr)
    return std::nullopt;

  SourceBlock sb;
  sb.header = *hdr;
  sb.block_hash = hdr->Hash();
  sb.height = height;

  if (!block.isObject())
    return sb;
  const UniValue& txs = block["tx"];
  if (!txs.isArray())
    return sb;

  std::vector<uint256> txids;
  txids.reserve(txs.size());
  for (size_t i = 0; i < txs.size(); ++i) {
    txids.push_back((txs[i].isObject() && txs[i].exists("txid") && txs[i]["txid"].isStr())
                        ? FromDisplayHex(txs[i]["txid"].get_str())
                        : uint256{});
  }

  for (size_t i = 0; i < txs.size(); ++i) {
    const UniValue& tx = txs[i];
    if (!tx.isObject())
      continue;
    const UniValue& vout = tx["vout"];
    if (!vout.isArray())
      continue;
    std::optional<std::vector<uint256>> branch;
    std::optional<std::vector<uint8_t>> raw_tx;
    for (size_t j = 0; j < vout.size(); ++j) {
      if (!vout[j].isObject())
        continue;
      const UniValue& spk = vout[j]["scriptPubKey"];
      if (!spk.isObject() || !spk.exists("hex") || !spk["hex"].isStr())
        continue;
      const auto sbytes = ParseHex(spk["hex"].get_str());
      const CScript script(sbytes.begin(), sbytes.end());
      const auto a = DecodeAnchorFromScript(script, expected_magic);
      if (!a)
        continue;
      if (!branch)
        branch = spv::ComputeMerkleBranch(txids, static_cast<uint32_t>(i));
      if (!raw_tx && tx.exists("hex") && tx["hex"].isStr())
        raw_tx = StripWitness(ParseHex(tx["hex"].get_str()));
      SourceBlock::FoundAnchor fa;
      fa.anchor = *a;
      fa.txid = txids[i];
      fa.merkle_position = static_cast<uint32_t>(i);
      fa.merkle_branch = *branch;
      if (raw_tx)
        fa.raw_tx = *raw_tx;
      sb.anchors.push_back(std::move(fa));
    }
  }
  return sb;
}

int64_t RpcBitcoinSource::GetTipHeight() {
  return m_rpc.GetBlockCount();
}

std::optional<SourceBlock> RpcBitcoinSource::GetBlock(int64_t height) {
  const std::string hash = m_rpc.GetBlockHash(height);
  UniValue hp(UniValue::VARR);
  hp.push_back(hash);
  hp.push_back(false);
  const std::string hdr_hex = m_rpc.Call("getblockheader", hp).get_str();
  const UniValue block = m_rpc.GetBlock(hash, 2);
  return ParseGetBlockResult(block, ParseHex(hdr_hex), height, m_expected_magic);
}

}
