// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Encoding and decoding of the Bitcoin anchor payload and its OP_RETURN script.
// An anchor publishes (Specie height H, block id) in a Bitcoin transaction; the 45-byte payload is
// magic, version, little-endian height and 32-byte id. Decoding is strict: anything that is not
// exactly the canonical script shape is rejected, so only one encoding of an anchor exists.

#include "anchor/anchor.h"

#include <cstring>

namespace specie::anchor {

std::optional<AnchorMagic> AnchorMagicForNetwork(std::string_view network_name) {
  if (network_name == "main" || network_name == "mainnet")
    return ANCHOR_MAGIC_MAINNET;
  if (network_name == "test" || network_name == "testnet" || network_name == "testnet4")
    return ANCHOR_MAGIC_TESTNET;
  if (network_name == "regtest")
    return ANCHOR_MAGIC_REGTEST;
  return std::nullopt;
}

// Serializes the 45-byte anchor payload for (height, id).
std::vector<uint8_t> EncodeAnchorPayload(uint64_t height, const AnchorId& id, const AnchorMagic& magic) {
  std::vector<uint8_t> p;
  p.reserve(ANCHOR_PAYLOAD_SIZE);
  p.insert(p.end(), magic.begin(), magic.end());
  p.push_back(ANCHOR_VERSION);
  for (int i = 0; i < 8; ++i)
    p.push_back(static_cast<uint8_t>((height >> (8 * i)) & 0xff));
  p.insert(p.end(), id.begin(), id.end());
  return p;
}

// Builds the OP_RETURN output script carrying the anchor payload.
CScript EncodeAnchorScript(uint64_t height, const AnchorId& id, const AnchorMagic& magic) {
  return CScript() << OP_RETURN << EncodeAnchorPayload(height, id, magic);
}

// Parses a 45-byte payload; nullopt on wrong size, magic or version.
std::optional<Anchor> DecodeAnchorPayload(const std::vector<uint8_t>& payload, const AnchorMagic& expected_magic) {
  if (payload.size() != ANCHOR_PAYLOAD_SIZE)
    return std::nullopt;
  if (std::memcmp(payload.data(), expected_magic.data(), 4) != 0)
    return std::nullopt;
  if (payload[4] != ANCHOR_VERSION)
    return std::nullopt;

  Anchor a;
  uint64_t h = 0;
  for (int i = 0; i < 8; ++i)
    h |= static_cast<uint64_t>(payload[ANCHOR_HEIGHT_OFF + i]) << (8 * i);
  a.height = h;
  std::memcpy(a.id.begin(), payload.data() + ANCHOR_ID_OFF, 32);
  return a;
}

// Parses an anchor from an exact OP_RETURN plus single canonical push; else nullopt.
std::optional<Anchor> DecodeAnchorFromScript(const CScript& script, const AnchorMagic& expected_magic) {
  CScript::const_iterator pc = script.begin();
  opcodetype op;
  if (!script.GetOp(pc, op) || op != OP_RETURN)
    return std::nullopt;

  std::vector<uint8_t> data;
  if (!script.GetOp(pc, op, data))
    return std::nullopt;
  // spec: def:btcanchor
  // Only the minimal direct push is canonical; OP_PUSHDATA1/2/4 wrappings of the same 45 bytes
  // are a different encoding and must be rejected.
  if (op != static_cast<opcodetype>(ANCHOR_PAYLOAD_SIZE))
    return std::nullopt;
  if (pc != script.end())
    return std::nullopt;

  return DecodeAnchorPayload(data, expected_magic);
}

// Maps a finality-floor raise attempt to its submit status string.
const char* AnchorAdvancedStatus(bool advanced, uint64_t finality_floor, uint64_t height) {
  if (advanced)
    return "advanced";
  return finality_floor >= height ? "already-final" : "reorg-raced";
}

}
