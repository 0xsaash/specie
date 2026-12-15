// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// recovery: startup repair of the coin state and the block body store after a crash.
// The durable coin-state root is in sync with the committed-tip pointer P, behind it by one block
// (crash during a disconnect), or ahead by one (crash during a connect). Recovery moves it the single
// step to P, or reports a last resort if it matches none of these. Re-running lands on the same root.
// RepairBodyStore handles the block-body files: it drops a torn uncommitted tail.

#ifndef SPECIE_CHAINSTATE_RECOVERY_HPP
#define SPECIE_CHAINSTATE_RECOVERY_HPP

#include <storage/block_db.hpp>
#include <chainstate/body_store.hpp>

namespace specie::chainstate {

// Outcome of reconciling the coin-state root with the committed tip.
enum class RecoveryResult {
  FRESH,
  IN_SYNC,
  REPAIRED_BEHIND,
  REPAIRED_AHEAD,
  LAST_RESORT,
};

// Drops a torn uncommitted body tail; false means refuse to continue (halt).
bool RepairBodyStore(specie::chainstate::BodyStore& bodies, const specie::storage::BlockDB& db);

}

#endif
