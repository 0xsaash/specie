// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Consensus and policy constants the wallet needs.
// The consensus ones must mirror conformance/consensus_constants.json. The drift guard is
// consts_test, which reads the JSON and asserts equality, so a divergence from the pinned export
// fails the suite rather than reaching a release. The guard runs at test time, not compile time:
// an edit here builds fine and is caught only when tests run.

#ifndef SPECIE_WALLET_CONSTS_H
#define SPECIE_WALLET_CONSTS_H

#include <cstdint>

namespace specie::wallet {

inline constexpr int64_t UNITS_PER_COIN = 1000000;
inline constexpr int64_t A_MAX = (int64_t(1) << 32) - 1;
inline constexpr int64_t F_FEE_UNITS = 2;
inline constexpr int64_t FLOOR_UNITS = 21000;
inline constexpr int64_t MIN_LOCK_AMOUNT_UNITS = 21084;
inline constexpr int MAX_INPUTS = 32;
inline constexpr int MAX_OUTPUTS = 32;
inline constexpr uint64_t COINBASE_MATURITY_BLOCKS = 128;
// Runtime coinbase maturity depth, set from the chain at startup; defaults to mainnet's 128.
inline uint64_t g_coinbase_maturity = COINBASE_MATURITY_BLOCKS;
// Minimum depth before an ordinary input may be signed.
inline constexpr uint64_t CONFIRM_DEPTH_D = 6;
// Blocks a reappeared coin stays unspendable after a restore, bounding the deep-reorg horizon.
inline constexpr uint64_t RECOVERY_SETTLE_BLOCKS = 128;
// Must cover the withholding-channel horizon; the durable clock advances only on a vault
// import, so a wallet past the window stays blocked until it re-imports.
// Max blocks since the last vault sync before a new key binding is refused.
inline constexpr uint64_t FRESHNESS_WINDOW_W = 2016;
// Blocks added to the tip to set a new tx's expiry height.
inline constexpr uint64_t EXPIRY_DELTA_BLOCKS = 2016;
// Consecutive untouched addresses at which a seed restore stops scanning.
inline constexpr int GAP_LIMIT = 1;
inline constexpr int XMSS_TREE_HEIGHT = 16;
inline constexpr uint64_t XMSS_MAX_LEAF = uint64_t(1) << 16;

// Tx version carrying a bridge lock and its mint opening on the wire.
inline constexpr uint8_t TX_VERSION_V2 = 2;

}

#endif
