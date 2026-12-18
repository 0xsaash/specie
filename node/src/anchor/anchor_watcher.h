// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Logic layer of Bitcoin anchoring: anchor extraction and the finality-floor state machine.
//
// ExtractAnchorsFromBlock parses a Bitcoin getblock (verbosity 2) JSON result into the anchors it
// carries. AnchorState ingests observed anchors and advances a Bitcoin-final height only when the
// anchor id matches this node's own validated block at that height, the anchor is buried deep enough
// on Bitcoin, and the active tip has reached H + k (rule:btcfinality). A wrong-id anchor is inert
// and a conflicting one is flagged, never followed. The floor is a hard fork-choice guard: no reorg
// goes below it.

#ifndef SPECIE_ANCHOR_ANCHOR_WATCHER_H
#define SPECIE_ANCHOR_ANCHOR_WATCHER_H

#include "anchor/anchor.h"

#include <uint256.h>
#include <univalue.h>

#include <cstdint>
#include <functional>
#include <optional>
#include <vector>

namespace specie::anchor {

// An anchor seen on Bitcoin: payload, carrying txid, block height and confirmations.
struct ObservedAnchor {
  Anchor anchor;
  uint256 btc_txid{};
  int64_t btc_height{0};
  int64_t confirmations{0};
};

// Returns every anchor in a getblock verbosity-2 result, skipping malformed or foreign outputs.
std::vector<ObservedAnchor> ExtractAnchorsFromBlock(const UniValue& block,
                                                    const AnchorMagic& expected_magic = ANCHOR_MAGIC_MAINNET);

// Result of ingesting one observed anchor into AnchorState.
enum class Ingest {
  Advanced,
  AlreadyFinal,
  NotDeepEnough,
  NotYetValidated,
  Conflict,
  AwaitingSpecieDepth,  // spec: rule:btcfinality
};

// Finality-floor state machine that self-confirms anchors against the node's own chain.
class AnchorState {
public:
  using IdAtFn = std::function<std::optional<AnchorId>(uint64_t height)>;

  // spec: rule:btcfinality
  explicit AnchorState(uint64_t initial_floor = 0,
                       int min_confirmations = 6,
                       int min_specie_depth = ANCHOR_SPECIE_FINALIZATION_DEPTH)
      : m_floor(initial_floor), m_min_confs(min_confirmations), m_min_specie_depth(min_specie_depth) {}

  // Advances the floor iff the anchor self-confirms, is deep on Bitcoin, and the tip is at H + k.
  Ingest Observe(const ObservedAnchor& o, const IdAtFn& id_at, uint64_t active_tip_height);

  uint64_t FinalityFloor() const { return m_floor; }

  // True iff a reorg keeping fork_height does not disconnect the floor block or anything below.
  bool ReorgAllowedTo(uint64_t fork_height) const { return fork_height >= m_floor; }

private:
  uint64_t m_floor;
  int m_min_confs;
  int m_min_specie_depth;
};

}

#endif
