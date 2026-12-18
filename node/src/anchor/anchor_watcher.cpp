// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implementation of anchor extraction from Bitcoin blocks and the AnchorState finality rules.
//
// Observe checks, in order: at or below the floor (flagging a confirmed id disagreement as a
// conflict), Bitcoin depth, local validation of height H, id match, then the Specie successor-depth
// gate (rule:btcfinality) before raising the floor.

#include "anchor/anchor_watcher.h"

#include <script/script.h>
#include <util/strencodings.h>

#include <cstring>

namespace specie::anchor {

std::vector<ObservedAnchor> ExtractAnchorsFromBlock(const UniValue& block, const AnchorMagic& expected_magic) {
  std::vector<ObservedAnchor> out;
  if (!block.isObject())
    return out;

  const int64_t btc_height = block.exists("height") ? block["height"].getInt<int64_t>() : 0;
  const int64_t confs = block.exists("confirmations") ? block["confirmations"].getInt<int64_t>() : 0;

  const UniValue& txs = block["tx"];
  if (!txs.isArray())
    return out;
  for (size_t i = 0; i < txs.size(); ++i) {
    const UniValue& tx = txs[i];
    if (!tx.isObject())
      continue;

    // RPC txids are in display (big-endian) order; FromHex converts to internal byte order, as the
    // RPC and Esplora sources do.
    uint256 txid{};
    if (tx.exists("txid") && tx["txid"].isStr())
      txid = uint256::FromHex(tx["txid"].get_str()).value_or(uint256{});

    const UniValue& vout = tx["vout"];
    if (!vout.isArray())
      continue;
    for (size_t j = 0; j < vout.size(); ++j) {
      const UniValue& o = vout[j];
      if (!o.isObject() || !o.exists("scriptPubKey"))
        continue;
      const UniValue& spk = o["scriptPubKey"];
      if (!spk.isObject() || !spk.exists("hex") || !spk["hex"].isStr())
        continue;

      const auto bytes = ParseHex(spk["hex"].get_str());
      const CScript script(bytes.begin(), bytes.end());
      if (const auto a = DecodeAnchorFromScript(script, expected_magic)) {
        out.push_back(ObservedAnchor{*a, txid, btc_height, confs});
      }
    }
  }
  return out;
}

Ingest AnchorState::Observe(const ObservedAnchor& o, const IdAtFn& id_at, uint64_t active_tip_height) {
  const uint64_t H = o.anchor.height;
  if (H <= m_floor) {
    if (o.confirmations >= m_min_confs) {
      const std::optional<AnchorId> mine_f = id_at(H);
      if (mine_f.has_value() && *mine_f != o.anchor.id)
        return Ingest::Conflict;
    }
    return Ingest::AlreadyFinal;
  }
  if (o.confirmations < m_min_confs)
    return Ingest::NotDeepEnough;

  const std::optional<AnchorId> mine = id_at(H);
  if (!mine.has_value())
    return Ingest::NotYetValidated;

  // Checked before the depth gate: a disagreement at a validated height is a security signal
  // regardless of how many successors exist. Never auto-reorg.
  if (*mine != o.anchor.id)
    return Ingest::Conflict;

  // spec: rule:btcfinality
  // The first clause guards the subtraction against underflow: H comes from the
  // attacker-supplied payload.
  if (active_tip_height < H || active_tip_height - H < static_cast<uint64_t>(m_min_specie_depth))
    return Ingest::AwaitingSpecieDepth;

  m_floor = H;
  return Ingest::Advanced;
}

}
