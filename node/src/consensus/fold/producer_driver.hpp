// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The producer state machine as pure logic (node/specs/FOLD-PRODUCER-STATE-MACHINE.md section 5,
// invariants in section 6). It drives coverage forward against the stateless fold seam: each step
// derives H = cov(B)+1, assembles block H, folds it, and commits the aggregate, dispatching on the
// fold return code. It keeps no cursor and issues no reset; a reorg is a branch switch that
// re-derives cov(B).
//
// All chain, store and emitter access sits behind ProducerEnv, so the transitions are unit-testable
// with a mock env and mock fold. The live producer thread runs DriveToTarget over NodeProducerEnv.
#ifndef SPECIE_CONSENSUS_FOLD_PRODUCER_DRIVER_HPP
#define SPECIE_CONSENSUS_FOLD_PRODUCER_DRIVER_HPP

#include <consensus/fold/stateless_fold.hpp>

#include <chrono>
#include <cstdint>
#include <span>
#include <vector>

namespace specie::consensus::fold {

// Chain, store and emitter surface the driver needs; heights are those of the active branch.
struct ProducerEnv {
  virtual ~ProducerEnv() = default;

  // No held-height probe exists: Cov() is the contiguous covered prefix, so the driver only folds
  // cov+1 and never re-folds a held height.
  // Highest contiguously covered verified height on the active branch, re-derived on every call.
  virtual int64_t Cov() = 0;
  // Height to produce toward: the active tip.
  virtual int64_t Target() = 0;

  // Extracts block H, its witness bundle and its parent's aggregate; false if the bundle is stale.
  virtual bool Assemble(int64_t H,
                        std::vector<uint8_t>& block_wire,
                        std::vector<uint8_t>& witness_bundle,
                        std::vector<uint8_t>& prev_agg) = 0;

  // Durably stores agg keyed by the folded block's own hash; false on a write failure.
  virtual bool Commit(int64_t H, std::span<const uint8_t> block_wire, const std::vector<uint8_t>& agg) = 0;

  // Handles a bundle decode failure; true if a corrected encoding allows re-assembling.
  virtual bool Reconcile(int64_t H) = 0;

  // True once shutdown is requested; checked between proofs and between fold retries.
  virtual bool Cancelled() { return false; }

  // Reports one fold committed by this driver at height H and its wall time in milliseconds.
  virtual void NoteProveSample(int64_t, int64_t) {}
};

// Why DriveToTarget stopped.
enum class DriveResult {
  ReachedTarget,
  Halted,
  Stalled,
  SystemError,
  Yielded,
  Cancelled,
};

// Record of the folds, assembles and commits a drive performed, for test assertions.
struct DriveTrace {
  std::vector<int64_t> folded;
  std::vector<int64_t> assembled;
  std::vector<int64_t> committed;
  std::vector<int64_t> committed_ms;
};

// Drives coverage from Cov() to Target(), bounding every retry loop, and returns why it stopped.
DriveResult DriveToTarget(
    ProducerEnv& env,
    IStatelessFold& fold,
    DriveTrace& trace,
    int max_reissue = 1000,
    std::chrono::steady_clock::duration retry_budget = std::chrono::steady_clock::duration::zero());

}

#endif
