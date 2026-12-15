// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// stateless_fold: the stateless FOLD seam and its reply classifier
// (node/specs/FOLD-PRODUCER-STATE-MACHINE.md sections 3 and 4).
// The producer calls a pure function FOLD(prev_agg, block_wire, witness_bundle) -> (rc, agg) that
// holds no chain state. The producer driver (DriveToTarget) folds against it: NodeFoldClient over
// the daemon's OP_PROVE_BUNDLE under -prove, a mock fold under -provemock.
// This header holds only the seam, the rc codes and the disposition classifier.
#ifndef SPECIE_CONSENSUS_FOLD_STATELESS_FOLD_HPP
#define SPECIE_CONSENSUS_FOLD_STATELESS_FOLD_HPP

#include <chrono>
#include <cstdint>
#include <span>
#include <vector>

namespace specie::consensus::fold {

// The stateless fold call; rc follows the sign contract and out_agg holds the aggregate on success.
struct IStatelessFold {
  virtual ~IStatelessFold() = default;
  virtual int32_t Fold(std::span<const uint8_t> prev_agg,
                       std::span<const uint8_t> block_wire,
                       std::span<const uint8_t> witness_bundle,
                       std::vector<uint8_t>& out_agg) = 0;
  // Makes a blocked Fold return promptly at shutdown; callable from another thread; default no-op.
  virtual void InterruptForShutdown() {}

  // Bounds daemon-recovery waits by an absolute deadline; default no-op.
  virtual void SetRecoveryDeadline(std::chrono::steady_clock::time_point) {}
};

// Sign contract: 0 success, rc > 0 permanent (halt), rc < 0 retriable; frozen with the prover.
inline constexpr int32_t kFoldSuccess = 0;
inline constexpr int32_t kFoldTransient = -11;
// Bundle decode, version or size error: reconcile, never halt or re-send identical bytes.
inline constexpr int32_t kFoldBundleDecode = -10;
inline constexpr int32_t kFoldHaltSRootMismatch = 10;
inline constexpr int32_t kFoldHaltStaleRegNull = 11;
inline constexpr int32_t kFoldHaltReleasePiGate = 12;
inline constexpr int32_t kFoldHaltStateRootUnreachable = 13;
inline constexpr int32_t kFoldHaltBindingFailed = 14;
inline constexpr int32_t kFoldHaltProveFailedDeterministic = 15;

inline constexpr bool kFoldRcCodesFrozenWithProver = true;

// How the driver acts on a fold rc: commit, re-issue, reconcile, or halt.
enum class FoldDisposition { Success, Transient, BundleDecode, Permanent };

// Maps a fold rc to its disposition; rc > 0 is permanent, other negatives are transient.
inline FoldDisposition ClassifyFold(int32_t rc) {
  if (rc == kFoldSuccess)
    return FoldDisposition::Success;
  if (rc > 0)
    return FoldDisposition::Permanent;
  if (rc == kFoldBundleDecode)
    return FoldDisposition::BundleDecode;
  return FoldDisposition::Transient;
}

}

#endif
