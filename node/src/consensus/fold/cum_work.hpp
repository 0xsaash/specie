// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// cum_work: the 32-byte big-endian cumulative-work encoding that the aggregate ABI binds against
// (rule:aggproof; cum_work_be is the node's own cumulative work at the ancestor).
// The node keeps work in CBlockIndex::nChainWork (arith_uint256), whose bytes via ArithToUint256 are
// little-endian, while specie_verify_aggregate expects big-endian, so CumWorkBE reverses them.
// The fold known-answer test pins this: CumWorkBE(arith_uint256(4)) must equal the fixture's
// cum_work_be (00..04 at height 2), and the fixture must verify when fed the derived value.
#ifndef SPECIE_CONSENSUS_FOLD_CUM_WORK_HPP
#define SPECIE_CONSENSUS_FOLD_CUM_WORK_HPP

#include <arith_uint256.h>
#include <uint256.h>

#include <array>
#include <cstdint>

namespace specie::consensus::fold {

// Converts cumulative work to 32 big-endian bytes, most significant byte first.
inline std::array<uint8_t, 32> CumWorkBE(const arith_uint256& work) {
  const uint256 le = ArithToUint256(work);
  std::array<uint8_t, 32> be{};
  for (int i = 0; i < 32; ++i)
    be[i] = le.begin()[31 - i];
  return be;
}

}

#endif
