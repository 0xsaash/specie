// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// fee_model.h: the wallet's fee selection policy, shared by estimatefee, buildtx and send.
// It mirrors the client-side fee model so the live estimate equals the server's; the two must match.
// Fee tracks transaction size, and a one-time signature dominates each input, so the fee scales
// with input count. That is what gives coin control meaningful feedback and favors consolidation.
//
//   vsize = baseVbytes + inputCount*inputVbytes + outputCount*outputVbytes
//   fee   = max(F_FEE_UNITS, vsize * feeRate)
//
// The chain only requires fee >= F_FEE_UNITS; the wallet chooses a size-proportional fee above it.

#ifndef SPECIE_WALLET_FEE_MODEL_H
#define SPECIE_WALLET_FEE_MODEL_H

#include <algorithm>
#include <cstdint>

#include "specie/wallet/consts.h"

namespace specie::wallet {

// Must equal the node's fixed wire size; an under-count under-prices every tx and gets it evicted.
// Fixed wire bytes of a transaction: version, counts, fee_max and expiry_height.
inline constexpr uint64_t FEE_BASE_VBYTES = 19;
// spec: def:sig
// Wire bytes per input, dominated by the 7192-byte signature; matches the node's size.
inline constexpr uint64_t FEE_INPUT_VBYTES = 7300;
inline constexpr uint64_t FEE_OUTPUT_VBYTES = 104;
inline constexpr uint64_t FEE_RATE_DEFAULT = 1;
// Extra wire bytes of a version-2 (bridge lock) transaction.
inline constexpr uint64_t FEE_V2_EXTRA_VBYTES = 104;
// Extra wire bytes of a version-3 (bridge register) transaction.
inline constexpr uint64_t FEE_V3_EXTRA_VBYTES = 248;

// Security fee rate in basis points for halving epochs 0 to 10.
inline constexpr uint64_t SEC_FEE_BPS_BY_EPOCH[] = {4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19};
// Security fee rate in basis points for every epoch past the table.
inline constexpr uint64_t SEC_FEE_BPS_TERMINAL = 20;
inline constexpr uint64_t SEC_FEE_MAX_EPOCH = 10;

inline uint64_t sec_fee_bps(uint64_t epoch) {
  return epoch > SEC_FEE_MAX_EPOCH ? SEC_FEE_BPS_TERMINAL : SEC_FEE_BPS_BY_EPOCH[epoch];
}
// Security fee in units: floor(bps * gross input sum / 10000).
inline uint64_t sec_fee_units(uint64_t sum_in, uint64_t epoch) {
  return uint64_t((unsigned __int128)sec_fee_bps(epoch) * sum_in / 10000u);
}
inline constexpr uint64_t HALVING_INTERVAL_BLOCKS = 210000;
// Halving epoch of a block height.
inline uint64_t epoch_for_height(uint64_t height) {
  return height / HALVING_INTERVAL_BLOCKS;
}
// Security fee the node deducts at inclusion for the epoch of the given height.
inline uint64_t sec_fee_at_height(uint64_t sum_in, uint64_t height) {
  return sec_fee_units(sum_in, epoch_for_height(height));
}

// The security rate never decreases over the current schedule. Include the last valid block.
inline uint64_t security_fee_ceiling(uint64_t sum_in, uint64_t tip) {
  return sec_fee_at_height(sum_in, std::min(tip, uint64_t(A_MAX)) + EXPIRY_DELTA_BLOCKS);
}

inline uint64_t version_extra_vbytes(uint32_t version) {
  return version == 2 ? FEE_V2_EXTRA_VBYTES : (version == 3 ? FEE_V3_EXTRA_VBYTES : 0);
}
// Serialized transaction size in bytes for the given shape and version.
inline uint64_t vsize_for(uint64_t input_count, uint64_t output_count, uint32_t version = 1) {
  return FEE_BASE_VBYTES + version_extra_vbytes(version) + input_count * FEE_INPUT_VBYTES +
         output_count * FEE_OUTPUT_VBYTES;
}
// Wallet fee: the larger of the consensus floor and vsize times fee rate.
inline uint64_t fee_for(uint64_t input_count,
                        uint64_t output_count,
                        uint64_t fee_rate = FEE_RATE_DEFAULT,
                        uint32_t version = 1) {
  return std::max<uint64_t>(uint64_t(F_FEE_UNITS), vsize_for(input_count, output_count, version) * fee_rate);
}

// Reference transaction size against which the chain's base fee is scaled.
inline constexpr uint64_t VSIZE_REF = 7527;

// Size-scaled fee the node charges: base_fee * vsize / VSIZE_REF.
inline uint64_t realized_fee_for(uint64_t input_count, uint64_t output_count, uint64_t base_fee, uint32_t version = 1) {
  return uint64_t((unsigned __int128)base_fee * vsize_for(input_count, output_count, version) / VSIZE_REF);
}

// Reserve one full block of base-fee growth at twice the congestion target.
inline constexpr uint64_t BASE_FEE_CHANGE_DENOM = 8;
inline uint64_t fee_ceiling_for(uint64_t input_count, uint64_t output_count, uint64_t base_fee, uint32_t version = 1) {
  base_fee = std::min(base_fee, uint64_t(A_MAX));
  const uint64_t growth = std::max<uint64_t>(1, base_fee / BASE_FEE_CHANGE_DENOM);
  const uint64_t next = std::min(base_fee + growth, uint64_t(A_MAX));
  return std::max(fee_for(input_count, output_count, FEE_RATE_DEFAULT, version),
                  realized_fee_for(input_count, output_count, next, version));
}

}

#endif
