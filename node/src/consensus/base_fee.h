// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// EIP-1559 style base-fee update kernel.
// BaseFeeNext is a pure function of the parent block's baseFee, payload length and signature load;
// it steers on whichever of bytes or load is more congested. A block's header.baseFee must equal
// BaseFeeNext over its parent's values; genesis carries BASE_FEE_GENESIS. Only scalars are used, so
// the validity check and any block producer compute the identical value.
// The check is deferred until the parent's body is available, because payload length and load are
// body-derived; checking earlier would make validity depend on receipt order.

#ifndef SPECIE_CONSENSUS_BASE_FEE_H
#define SPECIE_CONSENSUS_BASE_FEE_H

#include <consensus/consensus_constants.h>

#include <cstdint>

namespace specie::consensus {

// Signature-load steering target: half of TOP_SIG_CLASS (256).
inline constexpr uint64_t TARGET_LOAD = static_cast<uint64_t>(TOP_SIG_CLASS) / 2;

// Returns the child's baseFee from the parent's baseFee, payload length and signature load.
inline uint64_t BaseFeeNext(uint64_t b,
                            uint64_t payload_len,
                            uint64_t load,
                            uint64_t payload_target = static_cast<uint64_t>(TARGET_PAYLOAD_BYTES),
                            uint64_t load_target = TARGET_LOAD) noexcept {
  if (payload_target == 0)
    payload_target = static_cast<uint64_t>(TARGET_PAYLOAD_BYTES);
  if (load_target == 0)
    load_target = TARGET_LOAD;
  unsigned __int128 used, tau;
  if (static_cast<unsigned __int128>(payload_len) * load_target >=
      static_cast<unsigned __int128>(load) * payload_target) {
    used = payload_len;
    tau = payload_target;
  } else {
    used = load;
    tau = load_target;
  }
  const unsigned __int128 d = static_cast<unsigned __int128>(BASE_FEE_MAX_CHANGE_DENOM);
  const unsigned __int128 bb = b;
  const uint64_t f_fee = static_cast<uint64_t>(F_FEE_UNITS);
  const uint64_t bfmax = static_cast<uint64_t>(BASE_FEE_MAX);

  uint64_t next;
  if (used == tau) {
    next = b;
  } else if (used > tau) {
    unsigned __int128 delta = bb * (used - tau) / (tau * d);
    if (delta < 1)
      delta = 1;
    const unsigned __int128 sum = bb + delta;
    next = sum > static_cast<unsigned __int128>(bfmax) ? bfmax : static_cast<uint64_t>(sum);
  } else {
    unsigned __int128 delta = bb * (tau - used) / (tau * d);
    if (delta < 1)
      delta = 1;
    next = static_cast<uint64_t>(delta >= bb ? 0 : bb - delta);
  }
  if (next < f_fee)
    next = f_fee;
  if (next > bfmax)
    next = bfmax;
  return next;
}

}

#endif
