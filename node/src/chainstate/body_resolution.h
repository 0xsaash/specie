// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// BodyResolution classifies a block index's body state: absent, counted but bodyless, pending
// (staged for connect) or durable (on disk). It is derived by IStateCommitSink::ClassifyBody,
// which owns the pending map and reads the index's status and chain-transaction count.
// IsConnectable says which states have a body in hand. See node/specs/CSM-STATE-MACHINE.md section 1c.

#ifndef SPECIE_CHAINSTATE_BODY_RESOLUTION_H
#define SPECIE_CHAINSTATE_BODY_RESOLUTION_H

namespace specie::chainstate {

// Where a block's body is: absent, counted but missing, pending, or durable.
enum class BodyResolution {
  Absent,
  // Counted but no body on disk and none pending: a local missing body. Defer, never condemn
  // or ban the peer.
  CountedBodyless,
  Pending,
  Durable,
};

// True for pending and durable bodies; the switch has no default.
constexpr bool IsConnectable(BodyResolution r) {
  switch (r) {
  case BodyResolution::Absent:
    return false;
  case BodyResolution::CountedBodyless:
    return false;
  case BodyResolution::Pending:
    return true;
  case BodyResolution::Durable:
    return true;
  }
  return false;
}

}

#endif
