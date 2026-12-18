// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// BlockCommit: the atomic connect and disconnect path for a block.
// It ties block-body storage and the block database to the coin-state ABI in a fixed order.
// Validation runs cheap checks before expensive ones: structure, signatures, expiry, the ledger
// value gate, then the bridge apply with its bridgeRoot check, then the coin-state apply.
// The value gate accepts a lock only to a chain registered by the previous block or earlier in this
// block; the bridge apply then runs registrations, locks and releases in block order.

#ifndef SPECIE_CHAINSTATE_BLOCK_COMMIT_H
#define SPECIE_CHAINSTATE_BLOCK_COMMIT_H

#include <chainstate/body_store.hpp>
#include <chainstate/ledger_block_view.hpp>
#include <storage/block_db.hpp>
#include <ledger/i_coin_state.hpp>
#include <chainstate/bridge_state.hpp>
#include <consensus/fold/release_verifier.hpp>
#include <tx/transaction.hpp>
#include <ledger/ledger_abi.h>

#include <cstdint>
#include <functional>
#include <optional>
#include <span>
#include <vector>

namespace specie::chainstate {

// Outcome of Connect or Disconnect, separating verdicts on the block from local engine faults.
enum class CommitResult {
  OK,
  STRUCTURE_FAIL,
  SIGNATURE_FAIL,
  VALUE_FAIL,
  EXPIRED_FAIL,  // spec: def:txexpiry
  STATE_MISMATCH,
  BRIDGE_MISMATCH,
  // Local engine fault, not a verdict on the block: callers must halt and never mark the block failed.
  STATE_MISMATCH_POISONED,
  COINSTATE_ERR,
  COINSTATE_REJECTED,
  // Local configuration fault: halt. A bad proof or unregistered release chain is VALUE_FAIL instead.
  RELEASE_VERIFY_UNAVAILABLE,
  JOURNAL_MISSING,
  BODY_WRITE_FAIL,
  DB_WRITE_FAIL,
  DB_READ_FAIL,
};

inline const char* CommitResultName(CommitResult r) {
  switch (r) {
  case CommitResult::OK:
    return "OK";
  case CommitResult::STRUCTURE_FAIL:
    return "STRUCTURE_FAIL";
  case CommitResult::SIGNATURE_FAIL:
    return "SIGNATURE_FAIL";
  case CommitResult::VALUE_FAIL:
    return "VALUE_FAIL";
  case CommitResult::EXPIRED_FAIL:
    return "EXPIRED_FAIL";
  case CommitResult::STATE_MISMATCH:
    return "STATE_MISMATCH";
  case CommitResult::BRIDGE_MISMATCH:
    return "BRIDGE_MISMATCH";
  case CommitResult::STATE_MISMATCH_POISONED:
    return "STATE_MISMATCH_POISONED";
  case CommitResult::COINSTATE_ERR:
    return "COINSTATE_ERR";
  case CommitResult::COINSTATE_REJECTED:
    return "COINSTATE_REJECTED";
  case CommitResult::RELEASE_VERIFY_UNAVAILABLE:
    return "RELEASE_VERIFY_UNAVAILABLE";
  case CommitResult::JOURNAL_MISSING:
    return "JOURNAL_MISSING";
  case CommitResult::BODY_WRITE_FAIL:
    return "BODY_WRITE_FAIL";
  case CommitResult::DB_WRITE_FAIL:
    return "DB_WRITE_FAIL";
  case CommitResult::DB_READ_FAIL:
    return "DB_READ_FAIL";
  }
  return "UNKNOWN";
}

// Maps the ledger gate return to nullopt (pass), VALUE_FAIL (positive) or COINSTATE_ERR (negative).
std::optional<CommitResult> ClassifyValueGateResult(int32_t ledger_rc);

// Commits and reverts blocks against the coin state, bridge state and durable block database.
class BlockCommit {
public:
  BlockCommit(chainstate::BodyStore& bodies, storage::BlockDB& db, specie::ledger::ICoinState& engine);

  // Callback that builds the block-index entry once the body's on-disk position is known.
  using MakeIndexEntry = std::function<std::vector<uint8_t>(const FlatFilePos&)>;

  // Validates and connects a block at height, durably committing the new tip on success.
  CommitResult Connect(uint64_t height,
                       uint64_t base_fee,
                       std::span<const uint8_t> block_hash32,
                       std::span<const uint8_t> expected_state_root32,
                       std::span<const uint8_t> expected_bridge_root48,
                       std::span<const uint8_t> bridge_op_digest48,
                       const MakeIndexEntry& make_index_entry,
                       std::span<const uint8_t> body,
                       std::span<const uint8_t> effects,
                       std::span<const uint8_t> sig_material,
                       const FlatFilePos* prewritten_body_pos = nullptr);

  // Sets the live bridge state; once set, Connect requires a 48-byte expected bridge root and
  // always applies and verifies bridge state.
  void SetBridge(BridgeState* bridge) { m_bridge = bridge; }
  // Installs the verifier used to check bridge releases at connect.
  void SetReleaseVerifier(specie::consensus::fold::ReleaseVerifier* v) { m_release_verifier = v; }
  // When true, a release above the aggregation lag fails closed if it cannot be verified.
  void SetRequireReleaseVerify(bool require) { m_require_release_verify = require; }

  // Sets the network id under which transaction signatures are verified.
  void SetSigningNetworkId(uint32_t network_id) { m_signing_network_id = network_id; }

  // Reverts the tip block using its stored journal and moves the tip to the parent.
  CommitResult Disconnect(uint64_t height,
                          std::span<const uint8_t> block_hash32,
                          std::span<const uint8_t> parent_hash32,
                          std::span<const uint8_t> parent_state_root32);

  // Durably records an invalid block's index entry without changing the tip.
  void MarkFailed(std::span<const uint8_t> block_hash32, std::span<const uint8_t> index_entry);
  // Writes the failed index entry and the failed mark in one synced batch.
  void MarkFailedAtomic(std::span<const uint8_t> block_hash32, std::span<const uint8_t> index_entry);
  // Adds a block to the durable failed-block set.
  void AddFailedMark(std::span<const uint8_t> block_hash32);
  // Removes a block from the durable failed-block set.
  void RemoveFailedMark(std::span<const uint8_t> block_hash32);

private:
  chainstate::BodyStore& m_bodies;
  storage::BlockDB& m_db;
  specie::ledger::ICoinState& m_state;
  BridgeState* m_bridge{nullptr};
  specie::consensus::fold::ReleaseVerifier* m_release_verifier{nullptr};
  bool m_require_release_verify{false};
  uint32_t m_signing_network_id{3u};
};

}

#endif
