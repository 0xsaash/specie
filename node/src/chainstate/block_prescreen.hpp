// Copyright (c) 2026 The Specie developers
// PrescreenBody: the structural checks BlockCommit::Connect applies to a parsed body before the ledger
// value gate, in the node's order; TotalReleaseFees: the release fees Connect passes to that gate.
// Kept in a light header so fuzzers and tests run the node's own code.

#ifndef SPECIE_CHAINSTATE_BLOCK_PRESCREEN_H
#define SPECIE_CHAINSTATE_BLOCK_PRESCREEN_H

#include <consensus/bridge_op_ceiling.hpp>     // spec: rule:bridgeposition
#include <consensus/bridge_register_gate.hpp>  // spec: rule:bridgeregister
#include <consensus/consensus_constants.h>
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>

#include <cstdint>

namespace specie::chainstate {

enum class Prescreen {
  Ok,
  BridgeOps,         // over the bridge-op ceiling, or an ordinary tx after a bridge tx
  Expired,           // a tx with no expiry or one already past it
  ReleaseHeight,     // releases at or below AGG_LAG
  RegisterEnvelope,  // a register tx whose envelope is refused
};

inline Prescreen PrescreenBody(const tx::BlockBody& bb, uint64_t height) {
  // spec: rule:bridgeposition
  if (!specie::consensus::BridgeOpsWithinCeiling(bb))
    return Prescreen::BridgeOps;
  if (!specie::consensus::NoTxAfterBridgeOp(bb))
    return Prescreen::BridgeOps;

  // spec: def:txexpiry
  for (const auto& t : bb.txs)
    if (t.expiry_height == 0 || height > t.expiry_height)
      return Prescreen::Expired;

  // spec: rule:releaseheight
  if (!bb.releases.empty() && height <= specie::consensus::AGG_LAG)
    return Prescreen::ReleaseHeight;

  // spec: rule:bridgeregister
  for (const auto& t : bb.txs)
    if (t.version == specie::consensus::TX_VERSION_BRIDGE_REGISTER &&
        specie::consensus::CheckRegistrationEnvelope(t.reg_params) != specie::consensus::RegistrationError::Ok)
      return Prescreen::RegisterEnvelope;

  return Prescreen::Ok;
}

// The release fees the coinbase must fund; releases are only admitted above AGG_LAG.
inline uint64_t TotalReleaseFees(const tx::BlockBody& bb, uint64_t height) {
  uint64_t total = 0;
  if (height > static_cast<uint64_t>(specie::consensus::AGG_LAG)) {
    for (const auto& r : bb.releases)
      total += specie_release_fee(height, r.gross);
  }
  return total;
}

}

#endif
