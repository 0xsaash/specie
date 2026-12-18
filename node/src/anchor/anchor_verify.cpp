// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// SPV verification of anchors against the tracked Bitcoin header chain, and node-side intake.
//
// Implements the checks declared in anchor_verify.h: header known, Merkle inclusion, best-chain depth,
// txid computation with witness stripping, strict anchor-output decoding, and the full
// NodeVerifyAnchor pipeline (header PoW, inclusion, decode, then AnchorState observation).

#include "anchor/anchor_verify.h"

#include "anchor/bitcoin_spv.h"

#include <hash.h>

namespace specie::anchor {

std::optional<VerifiedAnchor> VerifyAnchorAgainstChain(const spv::SpvHeaderChain& chain,
                                                       const Anchor& anchor,
                                                       const uint256& btc_txid,
                                                       const uint256& btc_block_hash,
                                                       const std::vector<uint256>& merkle_branch,
                                                       uint32_t merkle_position,
                                                       int64_t min_depth) {
  const auto header = chain.GetHeader(btc_block_hash);
  if (!header)
    return std::nullopt;

  if (!spv::VerifyTxInclusion(btc_txid, merkle_branch, merkle_position, header->merkleRoot)) {
    return std::nullopt;
  }

  // Depth() is nullopt for a block off the active chain, so anchors in stale Bitcoin forks are rejected.
  const auto depth = chain.Depth(btc_block_hash);
  if (!depth || *depth < min_depth)
    return std::nullopt;

  return VerifiedAnchor{anchor, btc_txid, btc_block_hash, *depth};
}

ObservedAnchor ToObserved(const VerifiedAnchor& v) {
  ObservedAnchor o;
  o.anchor = v.anchor;
  o.btc_txid = v.btc_txid;
  o.btc_height = 0;
  o.confirmations = v.btc_depth;
  return o;
}

uint256 BtcTxid(const std::vector<uint8_t>& raw_tx) {
  return Hash(StripWitness(raw_tx));
}

namespace {
bool ReadCompact(const std::vector<uint8_t>& b, size_t& pos, uint64_t& out) {
  if (pos >= b.size())
    return false;
  const uint8_t c = b[pos++];
  auto need = [&](size_t n, int shift_bytes) -> bool {
    if (pos + n > b.size())
      return false;
    out = 0;
    for (int i = 0; i < shift_bytes; ++i)
      out |= uint64_t(b[pos + i]) << (8 * i);
    pos += n;
    return true;
  };
  if (c < 0xfd) {
    out = c;
    return true;
  }
  if (c == 0xfd)
    return need(2, 2);
  if (c == 0xfe)
    return need(4, 4);
  return need(8, 8);
}
}

std::vector<uint8_t> StripWitness(const std::vector<uint8_t>& tx) {
  if (tx.size() < 10)
    return tx;
  if (!(tx[4] == 0x00 && tx[5] == 0x01))
    return tx;

  size_t pos = 6;
  uint64_t vin_count = 0;
  const size_t vin_start = pos;
  if (!ReadCompact(tx, pos, vin_count))
    return tx;
  auto advance = [&](uint64_t n) -> bool {
    if (n > tx.size() - pos)
      return false;
    pos += static_cast<size_t>(n);
    return true;
  };
  if (pos > tx.size())
    return tx;

  for (uint64_t i = 0; i < vin_count; ++i) {
    if (!advance(36))
      return tx;
    uint64_t slen = 0;
    if (!ReadCompact(tx, pos, slen))
      return tx;
    if (!advance(slen) || !advance(4))
      return tx;
  }
  uint64_t vout_count = 0;
  if (!ReadCompact(tx, pos, vout_count))
    return tx;
  for (uint64_t i = 0; i < vout_count; ++i) {
    if (!advance(8))
      return tx;
    uint64_t slen = 0;
    if (!ReadCompact(tx, pos, slen))
      return tx;
    if (!advance(slen))
      return tx;
  }
  const size_t vout_end = pos;
  if (vout_end < vin_start)
    return tx;
  if (vout_end > tx.size() || tx.size() < 4 || vout_end > tx.size() - 4)
    return tx;

  std::vector<uint8_t> legacy;
  legacy.reserve(4 + (vout_end - vin_start) + 4);
  legacy.insert(legacy.end(), tx.begin(), tx.begin() + 4);
  legacy.insert(legacy.end(), tx.begin() + vin_start, tx.begin() + vout_end);
  legacy.insert(legacy.end(), tx.end() - 4, tx.end());
  return legacy;
}

std::vector<Anchor> DecodeAnchorsFromBtcTx(const std::vector<uint8_t>& raw, const AnchorMagic& expected_magic) {
  std::vector<Anchor> out;
  if (raw.size() < 10)
    return out;
  const bool segwit = (raw[4] == 0x00 && raw[5] == 0x01);
  // Reject 64-byte legacy/stripped preimages (Bitcoin Merkle interior-node ambiguity).
  if ((!segwit && raw.size() == 64) || (segwit && StripWitness(raw).size() == 64))
    return out;
  size_t pos = segwit ? 6 : 4;
  auto advance = [&](uint64_t n) -> bool {
    if (pos > raw.size() || n > raw.size() - pos)
      return false;
    pos += static_cast<size_t>(n);
    return true;
  };
  uint64_t vin_count = 0;
  if (!ReadCompact(raw, pos, vin_count) || vin_count == 0)
    return {};
  for (uint64_t i = 0; i < vin_count; ++i) {
    if (!advance(36))
      return {};
    uint64_t slen = 0;
    if (!ReadCompact(raw, pos, slen))
      return {};
    if (!advance(slen) || !advance(4))
      return {};
  }
  uint64_t vout_count = 0;
  if (!ReadCompact(raw, pos, vout_count) || vout_count == 0)
    return {};
  for (uint64_t i = 0; i < vout_count; ++i) {
    if (!advance(8))
      return {};
    uint64_t slen = 0;
    if (!ReadCompact(raw, pos, slen))
      return {};
    if (pos > raw.size() || slen > raw.size() - pos)
      return {};
    const CScript spk(raw.begin() + pos, raw.begin() + pos + static_cast<size_t>(slen));
    pos += static_cast<size_t>(slen);
    if (auto a = DecodeAnchorFromScript(spk, expected_magic))
      out.push_back(*a);
  }
  if (!segwit) {
    if (!advance(4) || pos != raw.size())
      return {};
  } else if (raw.size() - pos < 4) {
    return {};
  }
  return out;
}

std::optional<Anchor> DecodeAnchorFromBtcTx(const std::vector<uint8_t>& raw, const AnchorMagic& expected_magic) {
  auto all = DecodeAnchorsFromBtcTx(raw, expected_magic);
  if (all.empty())
    return std::nullopt;
  return all.front();
}

std::vector<IntakeResult> NodeVerifyAnchors(const spv::BtcHeader& header,
                                            const std::vector<uint8_t>& btc_tx,
                                            const std::vector<uint256>& merkle_branch,
                                            uint32_t merkle_position,
                                            int64_t btc_depth,
                                            const uint256& btc_pow_limit,
                                            uint64_t current_floor,
                                            uint64_t active_tip_height,
                                            int min_confirmations,
                                            const AnchorState::IdAtFn& id_at,
                                            const AnchorMagic& expected_magic) {
  if (!spv::CheckHeaderPoW(header, btc_pow_limit))
    return {{IntakeStatus::BadPoW, {}}};

  const uint256 txid = BtcTxid(btc_tx);
  if (!spv::VerifyTxInclusion(txid, merkle_branch, merkle_position, header.merkleRoot)) {
    return {{IntakeStatus::NotIncluded, {}}};
  }

  const auto anchors = DecodeAnchorsFromBtcTx(btc_tx, expected_magic);
  if (anchors.empty())
    return {{IntakeStatus::NoAnchor, {}}};

  std::vector<IntakeResult> results;
  results.reserve(anchors.size());
  for (const auto& anchor : anchors) {
    ObservedAnchor obs;
    obs.anchor = anchor;
    obs.btc_txid = txid;
    obs.btc_height = 0;
    obs.confirmations = btc_depth;
    AnchorState st{current_floor, min_confirmations};
    IntakeStatus s = IntakeStatus::NoAnchor;
    switch (st.Observe(obs, id_at, active_tip_height)) {
    case Ingest::Advanced:
      s = IntakeStatus::Advanced;
      break;
    case Ingest::AlreadyFinal:
      s = IntakeStatus::AlreadyFinal;
      break;
    case Ingest::NotDeepEnough:
      s = IntakeStatus::NotDeepEnough;
      break;
    case Ingest::NotYetValidated:
      s = IntakeStatus::NotYetValidated;
      break;
    case Ingest::Conflict:
      s = IntakeStatus::Conflict;
      break;
    case Ingest::AwaitingSpecieDepth:
      s = IntakeStatus::AwaitingSpecieDepth;
      break;
    }
    results.push_back({s, anchor});
  }
  return results;
}

IntakeResult NodeVerifyAnchor(const spv::BtcHeader& header,
                              const std::vector<uint8_t>& btc_tx,
                              const std::vector<uint256>& merkle_branch,
                              uint32_t merkle_position,
                              int64_t btc_depth,
                              const uint256& btc_pow_limit,
                              uint64_t current_floor,
                              uint64_t active_tip_height,
                              int min_confirmations,
                              const AnchorState::IdAtFn& id_at,
                              const AnchorMagic& expected_magic) {
  const auto results = NodeVerifyAnchors(header,
                                         btc_tx,
                                         merkle_branch,
                                         merkle_position,
                                         btc_depth,
                                         btc_pow_limit,
                                         current_floor,
                                         active_tip_height,
                                         min_confirmations,
                                         id_at,
                                         expected_magic);
  if (results.empty())
    return {IntakeStatus::NoAnchor, {}};
  for (const auto& r : results) {
    if (r.status == IntakeStatus::Conflict)
      return r;
  }
  const IntakeResult* best_adv = nullptr;
  for (const auto& r : results) {
    if (r.status == IntakeStatus::Advanced && (!best_adv || r.anchor.height > best_adv->anchor.height))
      best_adv = &r;
  }
  if (best_adv)
    return *best_adv;
  for (const auto wanted : {IntakeStatus::AwaitingSpecieDepth,
                            IntakeStatus::NotYetValidated,
                            IntakeStatus::NotDeepEnough,
                            IntakeStatus::AlreadyFinal}) {
    for (const auto& r : results) {
      if (r.status == wanted)
        return r;
    }
  }
  return results.front();
}

}
