// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Restart-time block index rebuild: declarations.
// Rebuilds the in-memory block index from persisted entries, including off-main forks and failed
// marks, and sets the active tip to the committed tip pointer.
// Both functions require ::cs_main; this file is compiled with thread-safety checks enabled so the
// annotation is verified at compile time.

#ifndef SPECIE_CHAINSTATE_CHAIN_PERSISTENCE_GRAFT_HPP
#define SPECIE_CHAINSTATE_CHAIN_PERSISTENCE_GRAFT_HPP

#include <storage/block_db.hpp>
#include <kernel/cs_main.h>

class uint256;

namespace specie::chainstate {

class BlockManager;

// Rebuilds the whole index into an empty manager; false means startup must be refused.
bool RebuildBlockTreeFromSubstrate(specie::storage::BlockDB& db, BlockManager& bm, const uint256& expected_genesis_hash)
    EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

// Reloads failed-marked blocks missing after the rebuild; returns the count, normally 0.
int ReloadFailedBlocks(specie::storage::BlockDB& db, BlockManager& bm) EXCLUSIVE_LOCKS_REQUIRED(::cs_main);

}

#endif
