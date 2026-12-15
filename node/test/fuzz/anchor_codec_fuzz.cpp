// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Coverage-guided fuzzer for the Bitcoin-anchor OP_RETURN codec (src/anchor/anchor.cpp).
// The codec is the one place the anchoring subsystem parses untrusted bytes: the scriptPubKey of an
// OP_RETURN in a Bitcoin transaction scanned by specie-anchord. It must never fault and must accept
// only the one normative encoding.
// Oracles for DecodeAnchorFromScript and DecodeAnchorPayload, for every input:
// (1) arbitrary bytes are rejected cleanly (no crash, out-of-bounds read or UB);
// (2) any accepted input re-encodes byte-for-byte to the same bytes. def:btcanchor fixes the form as
// OP_RETURN followed by a minimal direct push of the 45-byte payload (prefix 6a2d), so an
// OP_PUSHDATA1/2/4 wrapping of the same payload must be rejected.
// Built and run by ci/anchor_codec_fuzz.sh with a libFuzzer-capable clang (nightly lane).

#include "anchor/anchor.h"

#include <script/script.h>

#include <cassert>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

using namespace specie::anchor;

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
  const CScript script(data, data + size);
  if (const std::optional<Anchor> a = DecodeAnchorFromScript(script)) {
    const CScript reencoded = EncodeAnchorScript(a->height, a->id);
    assert(reencoded == script &&
           "DecodeAnchorFromScript accepted a NON-CANONICAL script (does not round-trip to the input bytes)");
    (void)reencoded;
  }

  const std::vector<uint8_t> payload(data, data + size);
  if (const std::optional<Anchor> a = DecodeAnchorPayload(payload)) {
    const std::vector<uint8_t> reencoded = EncodeAnchorPayload(a->height, a->id);
    assert(reencoded == payload &&
           "DecodeAnchorPayload accepted a NON-CANONICAL payload (does not round-trip to the input bytes)");
    (void)reencoded;
  }

  return 0;
}
