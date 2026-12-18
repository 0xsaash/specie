// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Esplora-backed BitcoinSource: fetches Bitcoin headers and SPCA anchor transactions over the
// Esplora REST API (blockstream.info, mempool.space) through an injected GET fetcher.
// Header fetching costs two requests per block. Anchor scanning pages through the block's
// transactions, using the authoritative tx_count so it never requests a page past the end.
// The source is trusted for delivery only; every id it returns is validated before use in a URL.

#include "anchor/esplora_source.h"

#include "anchor/anchor.h"
#include "anchor/anchor_verify.h"
#include "anchor/bitcoin_spv.h"

#include <script/script.h>
#include <util/strencodings.h>
#include <univalue.h>

#include <cstdio>
#include <span>
#include <stdexcept>
#include <utility>

namespace specie::anchor {

namespace {
bool IsHex64Lower(const std::string& v) {
  if (v.size() != 64)
    return false;
  for (const char c : v)
    if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')))
      return false;
  return true;
}
}

namespace {
uint256 FromDisplayHex(const std::string& h) {
  return uint256::FromHex(h).value_or(uint256{});
}

std::string Trim(std::string s) {
  while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' '))
    s.pop_back();
  size_t i = 0;
  while (i < s.size() && (s[i] == ' ' || s[i] == '\n' || s[i] == '\r'))
    ++i;
  return s.substr(i);
}
}

int64_t EsploraSource::GetTipHeight() {
  return std::atoll(Trim(m_fetch("/blocks/tip/height")).c_str());
}

void EsploraSource::ScanAnchors(const std::string& block_hash, SourceBlock& sb) {
  if (m_scan_tx_cap <= 0)
    return;

  int64_t tx_count = 0;
  {
    UniValue meta;
    if (!meta.read(m_fetch("/block/" + block_hash)) || !meta.isObject() || !meta.exists("tx_count"))
      throw std::runtime_error("esplora: block " + block_hash + " metadata has no tx_count");
    tx_count = meta["tx_count"].getInt<int64_t>();
  }
  // A count above the scan bound is a fetch failure, not a truncated scan: no real Bitcoin
  // block holds that many transactions, so the source is not serving a real block.
  if (tx_count < 0 || tx_count > m_scan_tx_cap)
    throw std::runtime_error("esplora: block " + block_hash + " claims " + std::to_string(tx_count) +
                             " txs, over the " + std::to_string(m_scan_tx_cap) +
                             " scan bound — a "
                             "Bitcoin block cannot hold that many, so the source is not serving one");

  int64_t scanned = 0;
  while (scanned < tx_count) {
    UniValue page;
    if (!page.read(m_fetch("/block/" + block_hash + "/txs/" + std::to_string(scanned))) || !page.isArray())
      break;
    if (page.empty())
      break;
    for (size_t k = 0; k < page.size(); ++k) {
      const UniValue& tx = page[k];
      if (!tx.isObject() || !tx.exists("txid") || !tx["txid"].isStr())
        continue;
      const UniValue& vout = tx["vout"];
      if (!vout.isArray())
        continue;
      std::vector<Anchor> matched;
      for (size_t j = 0; j < vout.size(); ++j) {
        if (!vout[j].isObject())
          continue;
        const UniValue& spk = vout[j]["scriptpubkey"];
        if (!spk.isStr())
          continue;
        const auto sbytes = ParseHex(spk.get_str());
        const CScript script(sbytes.begin(), sbytes.end());
        if (const auto a = DecodeAnchorFromScript(script, m_expected_magic))
          matched.push_back(*a);
      }
      if (matched.empty())
        continue;
      const std::string txid = tx["txid"].get_str();
      // Attacker-chosen string that is interpolated into request URLs; validate before use.
      if (!IsHex64Lower(txid))
        continue;
      UniValue proof;
      if (!proof.read(m_fetch("/tx/" + txid + "/merkle-proof")) || !proof.isObject())
        continue;
      const uint256 txid_u = FromDisplayHex(txid);
      const uint32_t pos = proof.exists("pos") ? static_cast<uint32_t>(proof["pos"].getInt<int64_t>()) : 0;
      std::vector<uint256> merkle_branch;
      const UniValue& br = proof["merkle"];
      if (br.isArray())
        for (size_t m = 0; m < br.size(); ++m)
          merkle_branch.push_back(FromDisplayHex(br[m].get_str()));
      const std::vector<uint8_t> raw_tx = StripWitness(ParseHex(Trim(m_fetch("/tx/" + txid + "/hex"))));
      for (const auto& a : matched) {
        SourceBlock::FoundAnchor fa;
        fa.anchor = a;
        fa.txid = txid_u;
        fa.merkle_position = pos;
        fa.merkle_branch = merkle_branch;
        fa.raw_tx = raw_tx;
        sb.anchors.push_back(std::move(fa));
      }
    }
    scanned += static_cast<int64_t>(page.size());
  }
}

std::optional<SourceBlock> EsploraSource::GetBlock(int64_t height) {
  const std::string hash = Trim(m_fetch("/block-height/" + std::to_string(height)));
  if (!IsHex64Lower(hash))
    return std::nullopt;
  const auto hb = ParseHex(Trim(m_fetch("/block/" + hash + "/header")));
  const auto hdr = spv::BtcHeaderFromBytes(std::span<const uint8_t>(hb.data(), hb.size()));
  if (!hdr)
    return std::nullopt;

  SourceBlock sb;
  sb.header = *hdr;
  sb.block_hash = hdr->Hash();
  sb.height = height;
  ScanAnchors(hash, sb);
  return sb;
}

}
