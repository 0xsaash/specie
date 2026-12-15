// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// RealHistoryReceiptVerifier, the production HistoryReceiptVerifier: a thin passthrough to the
// specie_verify_history_receipt export. Compiled only under SPECIE_HAVE_FOLD (it links
// libspecie_fold), like FoldVerifier.
// All contract enforcement lives in CheckHistoryReceipt; this file only marshals
// the validated spans to the pointer+length ABI.
//
// It is defined out of line, not inline in the header, so the factory and the real symbol live in one
// translation unit with one SPECIE_HAVE_FOLD setting, avoiding ODR skew between targets.

#include "consensus/fold/history_receipt_verifier.hpp"
#include "consensus/fold/specie_fold.h"

namespace specie::consensus::fold {

namespace {
struct RealHistoryReceiptVerifier final : HistoryReceiptVerifier {
  int32_t Verify(std::span<const uint8_t> vk,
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
                 uint8_t out_id32[32]) override {
    return specie_verify_history_receipt(vk.data(),
                                         vk.size(),
                                         tip_header.data(),
                                         height,
                                         cum_work_be.data(),
                                         genesis_root48.data(),
                                         genesis_id32.data(),
                                         agg.data(),
                                         agg.size(),
                                         claim_height,
                                         claim_header.data(),
                                         path_words.empty() ? nullptr : path_words.data(),
                                         path_len,
                                         out_id32);
  }
};
}

// Creates the real history receipt verifier backed by libspecie_fold.
std::unique_ptr<HistoryReceiptVerifier> MakeFoldHistoryReceiptVerifier() {
  return std::make_unique<RealHistoryReceiptVerifier>();
}

}
