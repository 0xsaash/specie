// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Coverage-guided fuzzer for the block-header parser CBlockHeader::Deserialize.
// A relayed header is the first attacker-controlled input on the chainstate accept path.
// Oracles, for every input: (1) Deserialize never crashes or hits UB on arbitrary bytes, and
// returning false is a normal outcome; (2) any accepted header round-trips canonically:
// re-serializing, re-parsing and re-serializing gives byte-identical output.
// Built and run by ci/chainindex_fuzz.sh with a libFuzzer-capable clang.

#include <chainstate/block.hpp>

#include <cassert>
#include <cstddef>
#include <cstdint>

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
  CBlockHeader h;

  if (!h.Deserialize(data, size))
    return 0;

  const CBlockHeader::HeaderBytes ser1 = h.Serialize();
  CBlockHeader h2;
  const bool reparsed = h2.Deserialize(ser1.data(), ser1.size());
  assert(reparsed && "a header the codec produced (exactly HEADER_SIZE bytes) must deserialize");
  const CBlockHeader::HeaderBytes ser2 = h2.Serialize();
  assert(ser1 == ser2 && "Serialize after Deserialize must be canonical/idempotent");
  (void)reparsed;
  return 0;
}
