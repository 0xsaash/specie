// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bitcoin SPV verification of Specie anchors, plus the node-side intake re-check.
//
// An anchor (an OP_RETURN payload tagged SPCA) counts only if the Bitcoin transaction carrying it is
// Merkle-included in a header this node PoW-validated, on the most-work chain, buried at least a
// minimum depth. Depth and inclusion come from the tracked header chain, never from a Bitcoin RPC's
// claims. VerifiedAnchor is the candidate the sidecar submits; the node then re-verifies the Bitcoin
// crypto itself and self-confirms that the anchor id equals its own block's hashPow at that height.

#ifndef SPECIE_ANCHOR_ANCHOR_VERIFY_H
#define SPECIE_ANCHOR_ANCHOR_VERIFY_H

#include "anchor/anchor.h"
#include "anchor/anchor_watcher.h"
#include "anchor/spv_chain.h"

#include <uint256.h>

#include <cstdint>
#include <optional>
#include <vector>

namespace specie::anchor {

// An anchor that passed SPV verification, with its Bitcoin txid, block and depth.
struct VerifiedAnchor {
  Anchor anchor;
  uint256 btc_txid{};
  uint256 btc_block_hash{};
  int64_t btc_depth{0};
};

// SPV-verifies an anchor: known header, Merkle inclusion, on the best chain, deep enough.
std::optional<VerifiedAnchor> VerifyAnchorAgainstChain(const spv::SpvHeaderChain& chain,
                                                       const Anchor& anchor,
                                                       const uint256& btc_txid,
                                                       const uint256& btc_block_hash,
                                                       const std::vector<uint256>& merkle_branch,
                                                       uint32_t merkle_position,
                                                       int64_t min_depth);

// Converts a verified anchor to the observation form, with depth as confirmations.
ObservedAnchor ToObserved(const VerifiedAnchor& v);

// Bitcoin txid: double-SHA256 of the non-witness serialization (witness is stripped first).
uint256 BtcTxid(const std::vector<uint8_t>& raw_tx);

// Returns the legacy (non-witness) serialization of a tx; non-segwit or malformed input is unchanged.
std::vector<uint8_t> StripWitness(const std::vector<uint8_t>& raw_tx);

// Parses outputs and decodes every matching vout scriptPubKey, not a raw byte scan, so magic bytes
// in a scriptSig or witness cannot shadow real OP_RETURN outputs.
// Returns all valid anchor outputs of a raw tx matching expected_magic in output order.
std::vector<Anchor> DecodeAnchorsFromBtcTx(const std::vector<uint8_t>& raw_tx,
                                           const AnchorMagic& expected_magic = ANCHOR_MAGIC_MAINNET);

// Decodes the first valid anchor output of a raw tx matching expected_magic; nullopt if none.
std::optional<Anchor> DecodeAnchorFromBtcTx(const std::vector<uint8_t>& raw_tx,
                                            const AnchorMagic& expected_magic = ANCHOR_MAGIC_MAINNET);

// Outcome of node-side anchor intake, including the crypto failures before state ingestion.
enum class IntakeStatus {
  BadPoW,
  NotIncluded,
  NoAnchor,
  Advanced,
  AlreadyFinal,
  NotDeepEnough,
  NotYetValidated,
  Conflict,
  AwaitingSpecieDepth,  // spec: rule:btcfinality
};
struct IntakeResult {
  IntakeStatus status{IntakeStatus::NoAnchor};
  Anchor anchor{};
};

// spec: rule:btcfinality
// Re-verifies every matching anchor output in a submitted Bitcoin transaction against the node's
// own chain; returns one IntakeResult per decoded anchor, or a single failure result (BadPoW,
// NotIncluded, NoAnchor) if the transaction fails crypto checks or carries no matching anchor.
std::vector<IntakeResult> NodeVerifyAnchors(const spv::BtcHeader& header,
                                            const std::vector<uint8_t>& btc_tx,
                                            const std::vector<uint256>& merkle_branch,
                                            uint32_t merkle_position,
                                            int64_t btc_depth,
                                            const uint256& btc_pow_limit,
                                            uint64_t current_floor,
                                            uint64_t active_tip_height,
                                            int min_confirmations,
                                            const AnchorState::IdAtFn& id_at,
                                            const AnchorMagic& expected_magic = ANCHOR_MAGIC_MAINNET);

// spec: rule:btcfinality
// Summarizes NodeVerifyAnchors into one outcome (Conflict takes precedence over all other results,
// followed by the highest-height Advanced anchor).
IntakeResult NodeVerifyAnchor(const spv::BtcHeader& header,
                              const std::vector<uint8_t>& btc_tx,
                              const std::vector<uint256>& merkle_branch,
                              uint32_t merkle_position,
                              int64_t btc_depth,
                              const uint256& btc_pow_limit,
                              uint64_t current_floor,
                              uint64_t active_tip_height,
                              int min_confirmations,
                              const AnchorState::IdAtFn& id_at,
                              const AnchorMagic& expected_magic = ANCHOR_MAGIC_MAINNET);

}

#endif
