// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Block-assembly fee arithmetic shared by every node mint path (generate, template, assemble).
// The functions are pure given the ledger ABI and take the height as a parameter, so any epoch can be
// evaluated directly. They keep a built block connectable under the node's own gate:
//   coinbase value = emission(height) + SumSecFee(txs, height) + SumReleaseFees(releases, height)
//   change(tx) = sum(in) - realized_fee(baseFee, shape) - sec_fee(height, sum(in)) - fixed outputs
// The realized fee is burned; the security fee and the release fee are paid to the coinbase.
// The template tail filters and trims the tx set: floating-change recompute and includability filter,
// byte budget, load ceiling, bridge-op ceiling, then moving bridge txs last.

#ifndef SPECIE_NODE_FEE_ASSEMBLY_HPP
#define SPECIE_NODE_FEE_ASSEMBLY_HPP

#include <tx/transaction.hpp>
#include <consensus/block_shape.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/bridge_op_ceiling.hpp>
#include <ledger/ledger_abi.h>

#include <algorithm>
#include <cstdint>
#include <functional>
#include <vector>

namespace specie::node {

// Sum over txs of the security fee floor(r_bps * sum(in) / 1e4) at the given height.
inline uint64_t SumSecFee(const std::vector<specie::tx::SpecieTransaction>& txs, uint64_t height) {
  uint64_t sec = 0;
  for (const auto& t : txs) {
    uint64_t sin = 0;
    for (const auto& in : t.inputs)
      sin += in.amount;
    sec += specie_sec_fee(height, sin);
  }
  return sec;
}

// Sum of release_fee(height, gross) over the block's releases; 0 at or below AGG_LAG.
inline uint64_t SumReleaseFees(const std::vector<specie::tx::BlockRelease>& releases, uint64_t height) {
  if (height <= static_cast<uint64_t>(specie::consensus::AGG_LAG))
    return 0;
  uint64_t total = 0;
  for (const auto& r : releases)
    total += specie_release_fee(height, r.gross);
  return total;
}

// Coinbase value: emission plus security fees plus each release's protocol fee.
inline uint64_t CoinbaseReward(const std::vector<specie::tx::SpecieTransaction>& txs,
                               const std::vector<specie::tx::BlockRelease>& releases,
                               uint64_t height) {
  return specie::tx::Emission(height) + SumSecFee(txs, height) + SumReleaseFees(releases, height);
}

// Optional secondary coinbase recipient taking bps / 10000 of the block reward.
struct CoinbaseSplit {
  specie::tx::Word owner{};
  uint32_t bps{0};
};

// Returns true iff split can be emitted as two valid outputs within MAXCB and A_MAX.
inline bool CanApplyCoinbaseSplit(uint64_t value, const specie::tx::Word& primary_owner, const CoinbaseSplit& split) {
  if (split.bps == 0 || split.bps >= 10000 || split.owner == primary_owner)
    return false;
  const uint64_t A_MAX = static_cast<uint64_t>(specie::tx::A_MAX);
  const uint64_t secondary = static_cast<uint64_t>((static_cast<unsigned __int128>(value) * split.bps) / 10000u);
  if (secondary == 0 || secondary >= value)
    return false;
  const uint64_t primary = value - secondary;
  return primary <= A_MAX && secondary <= A_MAX;
}

// Number of coinbase outputs a payout needs, since each output is capped at A_MAX.
inline uint64_t CoinbaseOutputCount(uint64_t value) {
  const uint64_t A_MAX = static_cast<uint64_t>(specie::tx::A_MAX);
  return value <= A_MAX ? 1 : ((value + A_MAX - 1) / A_MAX);
}

// Appends the payout as outputs none above A_MAX, with parts summing to the whole.
inline void AppendCoinbaseOutputs(std::vector<specie::tx::CoinbaseOutput>& coinbase,
                                  uint64_t value,
                                  const specie::tx::Word& owner) {
  const uint64_t A_MAX = static_cast<uint64_t>(specie::tx::A_MAX);
  if (value <= A_MAX) {
    coinbase.push_back({value, owner});
    return;
  }
  while (value > 0) {
    const uint64_t part = value > A_MAX ? A_MAX : value;
    coinbase.push_back({part, owner});
    value -= part;
  }
}

// Appends the block reward, splitting into two outputs when split applies cleanly within A_MAX.
inline void AppendCoinbaseOutputs(std::vector<specie::tx::CoinbaseOutput>& coinbase,
                                  uint64_t value,
                                  const specie::tx::Word& owner,
                                  const CoinbaseSplit& split) {
  if (CanApplyCoinbaseSplit(value, owner, split)) {
    const uint64_t secondary = static_cast<uint64_t>((static_cast<unsigned __int128>(value) * split.bps) / 10000u);
    coinbase.push_back({value - secondary, owner});
    coinbase.push_back({secondary, split.owner});
    return;
  }
  AppendCoinbaseOutputs(coinbase, value, owner);
}

// spec: def:bridgelock

// Predicate: true if an input commitment is live in the confirmed coin state.
using LiveFn = std::function<bool(const specie::tx::Word& input_commitment)>;

// Sets each tx's floating change and drops txs that cannot validly connect at this height.
inline void RecomputeFloatingChange(std::vector<specie::tx::SpecieTransaction>& txs,
                                    uint64_t base_fee,
                                    uint64_t height,
                                    const LiveFn& is_live = nullptr) {
  const uint64_t FLOOR = static_cast<uint64_t>(specie::consensus::FLOOR_UNITS);
  const uint64_t A_MAX = static_cast<uint64_t>(specie::tx::A_MAX);

  std::vector<specie::tx::SpecieTransaction> kept;
  kept.reserve(txs.size());
  for (auto& t : txs) {
    if (t.outputs.empty())
      continue;
    // spec: def:txexpiry
    if (t.expiry_height == 0 || height > t.expiry_height)
      continue;
    if (is_live) {
      bool all_live = true;
      for (const auto& in : t.inputs) {
        specie::tx::Word c{};
        if (!specie::tx::Commitment(in.amount, in.owner, in.salt, c) || !is_live(c)) {
          all_live = false;
          break;
        }
      }
      if (!all_live)
        continue;
    }
    uint64_t sin = 0;
    for (const auto& in : t.inputs)
      sin += in.amount;
    const uint64_t realized = specie_realized_fee(base_fee,
                                                  t.version,
                                                  static_cast<uint32_t>(t.inputs.size()),
                                                  static_cast<uint32_t>(t.outputs.size()));
    const uint64_t sec = specie_sec_fee(height, sin);
    const uint64_t extra_out = (t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK) ? t.a_lock
                               : (t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER)
                                   ? static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS)
                                   : 0;

    if (!t.outputs.empty()) {
      uint64_t fixed = 0;
      for (size_t i = 0; i + 1 < t.outputs.size(); ++i)
        fixed += t.outputs[i].amount;
      const unsigned __int128 leaves = (unsigned __int128)realized + sec + extra_out + fixed;
      if ((unsigned __int128)sin >= leaves)
        t.outputs.back().amount = static_cast<uint64_t>((unsigned __int128)sin - leaves);
    }

    uint64_t sout = 0;
    for (const auto& o : t.outputs)
      sout += o.amount;
    const unsigned __int128 out_side = (unsigned __int128)sout + extra_out;
    const unsigned __int128 fee_side = (unsigned __int128)realized + sec;
    const bool conserves = ((unsigned __int128)sin >= out_side) && ((unsigned __int128)sin - out_side == fee_side);
    bool floor_ok = true;
    if (t.outputs.size() >= 2 || t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK)
      for (const auto& o : t.outputs)
        if (o.amount < FLOOR) {
          floor_ok = false;
          break;
        }
    const bool ceiling_ok = (realized + sec <= t.fee_max);
    const bool alock_ok = (t.version != specie::consensus::TX_VERSION_BRIDGE_LOCK) ||
                          (t.a_lock >= static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS));
    bool amount_ok = true;
    for (const auto& o : t.outputs)
      if (o.amount > A_MAX) {
        amount_ok = false;
        break;
      }
    if (conserves && floor_ok && ceiling_ok && alock_ok && amount_ok)
      kept.push_back(std::move(t));
  }
  txs = std::move(kept);
}

// Keeps ranked txs byte-greedily within the budget; run after the includability filter.
inline void TruncateToTemplateBytes(std::vector<specie::tx::SpecieTransaction>& txs, size_t max_bytes) {
  std::vector<specie::tx::SpecieTransaction> kept;
  kept.reserve(txs.size());
  size_t used = 0;
  for (auto& t : txs) {
    const size_t b = specie::tx::Serialize(t).size();
    if (used + b > max_bytes)
      continue;
    used += b;
    kept.push_back(std::move(t));
  }
  txs = std::move(kept);
}

// Truncates the ranked set so the block stays within the top capacity class.
inline void EnforceLoadCeiling(std::vector<specie::tx::SpecieTransaction>& txs,
                               uint64_t n_coinbase_outputs,
                               uint64_t n_matured,
                               uint64_t n_releases) {
  specie::consensus::TxShape shape;
  size_t keep = 0;
  for (; keep < txs.size(); ++keep) {
    specie::consensus::TxShape next = shape;
    specie::consensus::AddTxShape(next, txs[keep]);
    if (specie::consensus::BlockCapacityClass(next, n_coinbase_outputs, n_matured, n_releases) == 0)
      break;
    shape = next;
  }
  if (keep < txs.size())
    txs.resize(keep);
}

// Drops bridge txs beyond the per-block ceiling K, counting already committed bridge ops.
inline void EnforceBridgeOpCeiling(std::vector<specie::tx::SpecieTransaction>& txs,
                                   uint64_t ops_already_committed = 0) {
  const uint64_t K = specie::consensus::BridgeOpCeiling();
  uint64_t n = std::min(ops_already_committed, K);
  std::vector<specie::tx::SpecieTransaction> kept;
  kept.reserve(txs.size());
  for (auto& t : txs) {
    const uint64_t ops = specie::consensus::BridgeOpsInTx(t);
    if (ops != 0) {
      if (n + ops > K)
        continue;
      n += ops;
    }
    kept.push_back(std::move(t));
  }
  txs = std::move(kept);
}

// Stable-moves bridge txs to the tx suffix; must run last, after truncation.
inline void MoveBridgeTxLast(std::vector<specie::tx::SpecieTransaction>& txs) {
  auto bridge_begin = std::stable_partition(txs.begin(), txs.end(), [](const specie::tx::SpecieTransaction& t) {
    return specie::consensus::BridgeOpsInTx(t) == 0;
  });
  std::stable_partition(bridge_begin, txs.end(), [](const specie::tx::SpecieTransaction& t) {
    return t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER;
  });
}

}

#endif
