// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// SpecieValidationInterface: the contract between the node shell (net, mempool, storage) and the
// Specie consensus engines. An implementation calls the engines; no consensus rule is evaluated in
// the node tree, so each method delegates to an engine or is a thin structural check on the header
// format. Currently no class implements it.

#ifndef SPECIE_CHAINSTATE_SPECIE_VALIDATION_INTERFACE_H
#define SPECIE_CHAINSTATE_SPECIE_VALIDATION_INTERFACE_H

#include <chainstate/block.hpp>
#include <array>

#include <cstdint>
#include <optional>
#include <vector>

namespace specie {

// Outcome of a validation step; NOT_IMPLEMENTED marks a stub, not a consensus rejection.
enum class ValidationResult : uint8_t {
  VALID = 0,
  VALIDATION_FAILED = 1,
  NOT_IMPLEMENTED = 2,
};

struct SpecieBlock;
struct SpecieTransaction;
struct Commitment;
// A live state root is 48 bytes; a 32-byte alias would silently truncate the root.
// A state root: 48 bytes (12 KoalaBear limbs), not 32.
using StateRoot = std::array<uint8_t, 48>;

// Abstract interface of header, block, mempool, state, signature and reorg operations.
class SpecieValidationInterface {
public:
  virtual ~SpecieValidationInterface() = default;

  // Validates a standalone header: PoW, ASERT target, MMR extension and timestamps.
  virtual ValidationResult AcceptBlockHeader(const CBlockHeader& header) = 0;

  // Full block intake (header and payload), the net-layer entry point.
  virtual ValidationResult ProcessNewBlock(const SpecieBlock& block) = 0;

  // Connects a block to the tip, requiring the result to equal the header-committed root exactly.
  virtual ValidationResult ConnectBlock(const SpecieBlock& block) = 0;

  // Disconnects the tip block, restoring the previous root from the journal.
  virtual ValidationResult DisconnectBlock(const SpecieBlock& block) = 0;

  // Accepts a transaction to the mempool, validating against the confirmed tip root.
  virtual ValidationResult AcceptToMemoryPool(const SpecieTransaction& tx) = 0;

  // Whether the confirmed state contains the commitment; never consults the mempool.
  virtual bool HaveCommitment(const Commitment& c) const = 0;

  // The confirmed tip state root.
  virtual std::optional<StateRoot> GetTipRoot() const = 0;

  // The confirmed tip header.
  virtual std::optional<CBlockHeader> GetTipHeader() const = 0;

  // Verifies the post-quantum signatures on a transaction's witnesses.
  virtual ValidationResult VerifySignatures(const SpecieTransaction& tx) const = 0;

  // Notification that the active best chain tip advanced.
  virtual void UpdatedBlockTip(const CBlockHeader& tip) = 0;
  // Notification that a block was connected to the active chain.
  virtual void BlockConnected(const SpecieBlock& block) = 0;
  // Notification that a block was disconnected by a reorg.
  virtual void BlockDisconnected(const SpecieBlock& block) = 0;
  // Notification that the chain switched from one tip to another.
  virtual void ChainReorg(const CBlockHeader& from, const CBlockHeader& to) = 0;
  // Notification that chainstate was flushed to durable storage.
  virtual void ChainStateFlushed() = 0;

  // Checks the PoW hash, as a 256-bit big-endian integer, is at most the target.
  virtual ValidationResult CheckProofOfWork(const CBlockHeader& header) const = 0;

  // Checks header.target equals the ASERT value for its height and parent timestamp.
  virtual ValidationResult CheckAsertTarget(const CBlockHeader& header, const CBlockHeader& parent) const = 0;

  // Checks the header's MMR root correctly extends the parent's MMR.
  virtual ValidationResult CheckMmrExtension(const CBlockHeader& header, const CBlockHeader& parent) const = 0;

  // Checks the timestamp exceeds the median of the last 11 and is within 2h of adjusted time.
  virtual ValidationResult CheckTimestamp(const CBlockHeader& header, const std::vector<int64_t>& last11) const = 0;
};

}

#endif
