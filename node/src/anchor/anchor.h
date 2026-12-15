// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Bitcoin-anchoring (delayed finality) wire format and codec.
// An anchor is an OP_RETURN output in a Bitcoin transaction publishing (Specie height H, id_H), where
// id_H is the 32-byte header identifier of the validated Specie block at H. A node that observes an
// anchor matching its own validated block at H treats H as final and will not reorg past it.
// Anchoring is permissionless: a wrong-id anchor matches no validated block and is inert.
// This file is the pure, deterministic codec only; the watcher and finality logic live elsewhere.

#ifndef SPECIE_ANCHOR_ANCHOR_H
#define SPECIE_ANCHOR_ANCHOR_H

#include <script/script.h>
#include <uint256.h>

#include <array>
#include <cstdint>
#include <optional>
#include <vector>

namespace specie::anchor {

// spec: def:btcanchor, def:hdrid
// The 32-byte header identifier of the Specie block that an anchor commits to.
using AnchorId = std::array<uint8_t, 32>;

// The 48-byte history-accumulator frontier root; distinct from the anchor payload id.
using AnchorRoot = std::array<uint8_t, 48>;

inline constexpr uint8_t ANCHOR_MAGIC[4] = {'S', 'P', 'C', 'A'};
inline constexpr uint8_t ANCHOR_VERSION = 1;
inline constexpr size_t ANCHOR_HEIGHT_OFF = 5;
inline constexpr size_t ANCHOR_ID_OFF = 13;
inline constexpr size_t ANCHOR_PAYLOAD_SIZE = 45;

// spec: def:btcanchor, rule:btcfinality
// Successor depth the active chain needs beyond H before an anchor may raise finality.
inline constexpr int ANCHOR_SPECIE_FINALIZATION_DEPTH = 6;

// A decoded anchor: the Specie height and the block id committed at that height.
struct Anchor {
  uint64_t height{0};
  AnchorId id{};
};

// Serializes the 45-byte OP_RETURN payload for (height, id).
std::vector<uint8_t> EncodeAnchorPayload(uint64_t height, const AnchorId& id);

// Builds the full OP_RETURN script an anchorer places in a Bitcoin transaction.
CScript EncodeAnchorScript(uint64_t height, const AnchorId& id);

// Parses an anchor from an exact OP_RETURN plus one canonical 45-byte push; else nullopt.
std::optional<Anchor> DecodeAnchorFromScript(const CScript& script);

// Parses an already-unwrapped 45-byte payload with the same strictness.
std::optional<Anchor> DecodeAnchorPayload(const std::vector<uint8_t>& payload);

// Status for a submit: reports advanced only if the floor rose, else already-final or reorg-raced.
const char* AnchorAdvancedStatus(bool advanced, uint64_t finality_floor, uint64_t height);

}

#endif
