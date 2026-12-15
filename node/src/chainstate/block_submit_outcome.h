// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Classified outcome of feeding a peer or mined block through the connect path
// (NodeContext::SubmitBlock), and its net-facing punish/relay disposition.
// The net shim maps an outcome to a BlockValidationState and fires BlockChecked, so the vendored
// net_processing punishment path runs unchanged. rule:aggproof rule:futuretime
// This is a leaf header with no dependencies, so the node layer and the net shim can both include it.
#ifndef SPECIE_CHAINSTATE_BLOCK_SUBMIT_OUTCOME_H
#define SPECIE_CHAINSTATE_BLOCK_SUBMIT_OUTCOME_H

namespace specie::chainstate {

// Result of submitting one block; decides whether the sending peer is punished.
enum class BlockSubmitOutcome {
  // Accepted and connected to the active chain.
  CONNECTED,
  // Consensus-invalid block, the peer's fault; the peer is banned.
  INVALID,
  // Parent header is not yet known; reported as missing-previous.
  ORPHAN,
  // Local fault (coin-state or I/O); the peer is not punished and no verdict is fired.
  SYSTEM_ERROR,
  CACHED_INVALID,
  AGG_PENDING,  // spec: rule:aggproof
  TIME_FUTURE,  // spec: rule:futuretime
  // Body already held; treated as valid but not as new progress.
  ALREADY_HAVE,
  // Body stored but parked because the parent body is absent; not connected or validated.
  STORED,
  LOW_WORK,
};

// Net-facing punish and relay polarity of a BlockSubmitOutcome.
enum class SubmitDisposition {
  VALID,
  OUR_FAULT,
  CONSENSUS_INVALID,
  MISSING_PREV,
  TIME_FUTURE,
  COVERAGE_PENDING,
  DEFERRED,
  CACHED_INVALID,
  LOW_WORK,
};

// Never add a default case: a new outcome must be classified explicitly, or it could be
// mis-bucketed as punishable. The fallback return is the safe pole (no punish, no relay).
// Maps an outcome to its disposition; the switch is exhaustive with no default.
constexpr SubmitDisposition DispositionOf(BlockSubmitOutcome o) {
  switch (o) {
  case BlockSubmitOutcome::CONNECTED:
    return SubmitDisposition::VALID;
  case BlockSubmitOutcome::ALREADY_HAVE:
    return SubmitDisposition::VALID;
  case BlockSubmitOutcome::SYSTEM_ERROR:
    return SubmitDisposition::OUR_FAULT;
  case BlockSubmitOutcome::INVALID:
    return SubmitDisposition::CONSENSUS_INVALID;
  case BlockSubmitOutcome::ORPHAN:
    return SubmitDisposition::MISSING_PREV;
  case BlockSubmitOutcome::TIME_FUTURE:
    return SubmitDisposition::TIME_FUTURE;
  case BlockSubmitOutcome::AGG_PENDING:
    return SubmitDisposition::COVERAGE_PENDING;
  case BlockSubmitOutcome::STORED:
    return SubmitDisposition::DEFERRED;
  case BlockSubmitOutcome::CACHED_INVALID:
    return SubmitDisposition::CACHED_INVALID;
  case BlockSubmitOutcome::LOW_WORK:
    return SubmitDisposition::LOW_WORK;
  }
  return SubmitDisposition::OUR_FAULT;
}

}

#endif
