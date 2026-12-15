// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Implements coin-state recovery: reconciles the coin state with the committed tip after a crash.
// The coin state may be in sync, one block behind (disconnect crash, rolled forward by re-applying
// the tip block's journal) or one block ahead (connect crash, rolled back by reverting the block
// named by the pending-connect marker). Any other root is unrecoverable (LAST_RESORT).

#include <chainstate/state_recovery.hpp>

#include <storage/crash_inject.hpp>
#include <chainstate/disk_index_codec.hpp>
#include <consensus/genesis_roots.h>
#include <ledger/ledger_journal.hpp>
#include <uint256.h>

#include <array>
#include <cstring>
#include <span>
#include <vector>

namespace specie::chainstate {

namespace {
using specie::ledger::ICoinState;
using specie::ledger::CoinStateStatus;
using Word = specie::ledger::Word;

bool Eq48(const Word& a, const uint8_t* b) {
  return std::memcmp(a.data(), b, 48) == 0;
}

bool ReadHeader(specie::storage::BlockDB& db, const uint256& hash, CBlockHeader& out) {
  std::vector<uint8_t> e;
  if (!db.ReadIndex(std::span<const uint8_t>(hash.data(), 32), e))
    return false;
  ::CDiskBlockIndex d;
  if (!DecodeDiskIndex(e, d))
    return false;
  out = HeaderFromDisk(d);
  return true;
}

bool ApplyJournalIs(specie::storage::BlockDB& db,
                    ICoinState& eng,
                    uint64_t height,
                    const uint8_t* hash32,
                    const uint8_t* expect_root,
                    bool revert) {
  std::vector<uint8_t> record;
  if (!db.ReadJournal(height, std::span<const uint8_t>(hash32, 32), record))
    return false;
  // Roll-forward re-applies the recorded placement, not a re-derived one, so a peer's valid
  // non-policy placement reproduces the recorded root. A failure leaves the engine partial: discard it.
  Word out{};
  const auto st = revert ? eng.RevertPlaced(record, out) : eng.ApplyPlacedRecordForward(record, out);
  if (st != CoinStateStatus::OK)
    return false;
  if (std::memcmp(out.data(), expect_root, 48) != 0)
    return false;
  return eng.Checkpoint() == CoinStateStatus::OK;
}
}

// Reconciles the coin state to the committed tip, repairing a one-block crash gap if present.
RecoveryResult RecoverCoinState(specie::ledger::ICoinState& eng, specie::storage::BlockDB& db) {
  const Word Re = eng.Root();

  specie::storage::TipPointer P;
  if (!db.ReadTip(P)) {
    if (db.HasTipKey())
      return RecoveryResult::LAST_RESORT;

    const auto rgen = specie::consensus::RGenesisStateRootBytes();
    // A genesis state root alone does not prove a fresh store: a real chain before coinbase maturity
    // is also at genesis root. Require no block-index entries as well.
    if (db.AnyIndexEntry() || !Eq48(Re, rgen.data()))
      return RecoveryResult::LAST_RESORT;
    return RecoveryResult::FRESH;
  }

  if (Eq48(Re, P.root.data())) {
    db.ClearPendingConnect();
    return RecoveryResult::IN_SYNC;
  }

  bool parent_sound = false;
  // Deep-check the recovered state before any replay: replaying onto a desynced allocator aborts,
  // so a torn checkpoint must take the controlled LAST_RESORT path instead.
  try {
    parent_sound = (eng.CheckConsistency(true) == ICoinState::Consistency::Ok);
  } catch (...) {
    return RecoveryResult::LAST_RESORT;
  }
  if (!parent_sound)
    return RecoveryResult::LAST_RESORT;

  uint256 H;
  std::memcpy(H.data(), P.hash.data(), 32);
  CBlockHeader hH;
  const bool haveH = ReadHeader(db, H, hH);

  if (P.height > 0 && haveH && !hH.hashPrevBlock.IsNull()) {
    CBlockHeader hParent;
    if (ReadHeader(db, hH.hashPrevBlock, hParent) && Eq48(Re, hParent.stateRoot.data())) {
      if (ApplyJournalIs(db, eng, P.height, H.data(), P.root.data(), false)) {
        specie::storage::MaybeKill("recover_repaired");
        db.ClearPendingConnect();
        return RecoveryResult::REPAIRED_BEHIND;
      }
      return RecoveryResult::LAST_RESORT;
    }
  }

  uint64_t pc_height = 0;
  std::array<uint8_t, 32> pc_hash{};
  if (db.ReadPendingConnect(pc_height, pc_hash) && pc_height == P.height + 1) {
    if (ApplyJournalIs(db, eng, pc_height, pc_hash.data(), P.root.data(), true)) {
      specie::storage::MaybeKill("recover_repaired");
      db.ClearPendingConnect();
      return RecoveryResult::REPAIRED_AHEAD;
    }
    return RecoveryResult::LAST_RESORT;
  }

  db.ClearPendingConnect();
  return RecoveryResult::LAST_RESORT;
}

}
