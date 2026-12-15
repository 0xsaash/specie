// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// PayloadOutcome: the typed result of trying to obtain a header-reproducing (body, effects)
// for a block.
//
// Each fault site already knows why obtaining the payload failed (a body read or decode fault, or a
// clean read whose roots do not reproduce the header). The outcome carries that reason with the
// block, so consumers choose park, halt or condemn from it rather than from a process-global fatal
// flag. The fatalError shutdown request is separate; this type only classifies whose fault it is.

#ifndef SPECIE_CHAINSTATE_PAYLOAD_OUTCOME_H
#define SPECIE_CHAINSTATE_PAYLOAD_OUTCOME_H

namespace specie::chainstate {

// Why obtaining a block's payload succeeded or failed, and whose fault a failure is.
enum class PayloadOutcome {
  // A header-reproducing body and effects were obtained; output buffers are valid only here.
  Ok,
  // Nothing to validate: no pending entry, no durable body, or no reconstructor.
  Unavailable,
  // A body was read but does not reproduce the header; blame is unattributed.
  Mismatch,
  // Reading or decoding a local body failed at the storage layer; the block is not at fault.
  LocalIoFault,
};

// Merges the pending-verify and reconstruction outcomes of one payload fetch.
constexpr PayloadOutcome CombinePayloadOutcome(PayloadOutcome pending, PayloadOutcome reconstruct) {
  // A local fault in either phase is sticky: a later successful fallback must not clear it.
  if (pending == PayloadOutcome::LocalIoFault || reconstruct == PayloadOutcome::LocalIoFault)
    return PayloadOutcome::LocalIoFault;
  if (reconstruct == PayloadOutcome::Ok)
    return PayloadOutcome::Ok;
  if (pending == PayloadOutcome::Mismatch || reconstruct == PayloadOutcome::Mismatch)
    return PayloadOutcome::Mismatch;
  return PayloadOutcome::Unavailable;
}

}

#endif
