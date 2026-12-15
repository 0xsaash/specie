// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// History receipt verifier seam: a thin mirror of the specie_verify_history_receipt ABI, with spans
// in place of pointer+length pairs. It mirrors AggregateVerifier (aggregate_verifier.hpp).
// A Mock drives the routine tests (packing, validation, return codes, output id), separate from real
// cryptographic acceptance. The real verifier links libspecie_fold and is compiled only under
// SPECIE_HAVE_FOLD. The default is a null verifier that fails closed, so a build without the fold
// artifact never silently accepts.
#ifndef SPECIE_CONSENSUS_FOLD_HISTORY_RECEIPT_VERIFIER_HPP
#define SPECIE_CONSENSUS_FOLD_HISTORY_RECEIPT_VERIFIER_HPP

#include <consensus/fold/aggregate_verifier.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/history_w24.hpp>
#include <consensus/koalabear.hpp>
#include <ledger/word_codec.h>

#include <cstdint>
#include <cstring>
#include <memory>
#include <span>
#include <vector>

namespace specie::consensus::fold {

// Negative verdicts mean the node cannot judge locally: never a verdict on the receipt and never
// grounds to punish a peer. Positive ABI codes pass through unchanged, except rc 2 (VK decode).
using specie_core::W12;

// Verdict: the fold verifier is not installed or could not run (shared fail-closed sentinel).
inline constexpr int32_t HISTORY_VERIFIER_UNAVAILABLE = VERIFIER_UNAVAILABLE;
// Verdict: local data needed to assemble or serve the receipt is missing.
inline constexpr int32_t HISTORY_RECEIPT_UNAVAILABLE = -2;
// Verdict: no usable VK for this (rulesVersion, ring depth): none pinned or undecodable.
inline constexpr int32_t HISTORY_VK_UNAVAILABLE = -3;

// History ABI reject code for a VK that fails to decode; the seam maps it to HISTORY_VK_UNAVAILABLE.
inline constexpr int32_t HISTORY_ABI_VK_DECODE = 2;

// Interface over the history receipt ABI; out_id32 receives the recomputed claim id.
struct HistoryReceiptVerifier {
  virtual int32_t Verify(
      std::span<const uint8_t> vk,
      std::span<const uint8_t> tip_header,
      uint64_t height,
      std::span<const uint8_t> cum_work_be,
      std::span<const uint8_t> genesis_root48,
      std::span<const uint8_t> genesis_id32,
      std::span<const uint8_t> agg,
      uint64_t claim_height,
      std::span<const uint8_t> claim_header,
      std::span<const uint8_t> path_words,
      size_t path_len,
      // genesis_id32 and out_id32 are raw internal-order block ids (uint256::begin() order), not display
      // order. To compare with an RPC block hash, reverse all 32 bytes (or use uint256::GetHex()).
      uint8_t out_id32[32]) = 0;
  virtual ~HistoryReceiptVerifier() = default;
};

// Fail-closed default used when no fold artifact is linked; never accepts.
struct NullHistoryReceiptVerifier final : HistoryReceiptVerifier {
  int32_t Verify(std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 uint64_t,
                 std::span<const uint8_t>,
                 std::span<const uint8_t>,
                 size_t,
                 uint8_t[32]) override {
    return VERIFIER_UNAVAILABLE;
  }
};

inline bool HistWordCanonical(const W12& w) {
  for (uint32_t limb : w)
    if (limb >= specie_core::KB::P)
      return false;
  return true;
}
inline void HistPackWordLE(const W12& w, uint8_t out[48]) {
  specie::ledger::WordToBytes(w, out);
}

// Validates and packs the inputs, calls the verifier, and writes out_id32 only on rc 0.
inline int32_t CheckHistoryReceipt(HistoryReceiptVerifier& v,
                                   std::span<const uint8_t> vk,
                                   std::span<const uint8_t> tip_header,
                                   uint64_t height,
                                   std::span<const uint8_t> cum_work_be,
                                   std::span<const uint8_t> genesis_root48,
                                   std::span<const uint8_t> genesis_id32,
                                   std::span<const uint8_t> agg,
                                   uint64_t claim_height,
                                   std::span<const uint8_t> claim_header,
                                   const std::vector<W12>& path,
                                   uint8_t out_id32[32]) {
  if (out_id32 == nullptr)
    return 1;
  constexpr size_t kHdr = static_cast<size_t>(specie::consensus::HEADER_BYTES);
  if (tip_header.size() != kHdr || claim_header.size() != kHdr)
    return 1;
  if (cum_work_be.size() != 32 || genesis_root48.size() != 48 || genesis_id32.size() != 32)
    return 1;
  if (vk.empty() || agg.empty())
    return 1;
  if (path.size() > static_cast<size_t>(specie_core::HIST_PEAKS))
    return 1;
  // A non-canonical limb is a path-shape error (rc 8); other prechecks give rc 1.
  for (const W12& w : path)
    if (!HistWordCanonical(w))
      return 8;

  std::vector<uint8_t> pbytes(path.size() * 48);
  for (size_t i = 0; i < path.size(); ++i)
    HistPackWordLE(path[i], pbytes.data() + 48 * i);

  uint8_t tmp[32] = {0};
  const int32_t rc = v.Verify(vk,
                              tip_header,
                              height,
                              cum_work_be,
                              genesis_root48,
                              genesis_id32,
                              agg,
                              claim_height,
                              claim_header,
                              std::span<const uint8_t>(pbytes.data(), pbytes.size()),
                              path.size(),
                              tmp);
  if (rc == 0)
    std::memcpy(out_id32, tmp, 32);
  return rc;
}

// Creates the real export-calling verifier; defined only when built with SPECIE_HAVE_FOLD.
std::unique_ptr<HistoryReceiptVerifier> MakeFoldHistoryReceiptVerifier();

}

#endif
