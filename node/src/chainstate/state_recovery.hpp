// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Crash recovery for the coin state against the block database's committed tip.
// The coin state is at one of three roots relative to the committed tip P: in sync, behind by one
// block (a disconnect crash), or ahead by one block (a connect crash). Recovery rolls it the single
// step to P, or reports a last-resort failure. Recovery is idempotent.
// It depends on both the coin state and the BlockDB; the pure ledger never knows about the chain.
#ifndef SPECIE_CHAINSTATE_STATE_RECOVERY_HPP
#define SPECIE_CHAINSTATE_STATE_RECOVERY_HPP

#include <chainstate/recovery.hpp>
#include <ledger/i_coin_state.hpp>
#include <storage/block_db.hpp>

namespace specie::chainstate {

// Rolls the coin state one step to the committed tip and checkpoints, or returns LAST_RESORT.
RecoveryResult RecoverCoinState(specie::ledger::ICoinState& eng, specie::storage::BlockDB& db);

}

#endif
