// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Coverage-guided fuzzer for the block-body codec, the variable-length parser a peer's relayed
// block body passes through (DeserializeBlockBody) before any consensus check.
// Oracles, for every input: (1) the parser never crashes or hits UB on arbitrary bytes;
// (2) the codec is canonical: re-serializing an accepted body, re-parsing and re-serializing
// gives byte-identical output.
// Built and run by ci/tx_body_fuzz.sh with a libFuzzer-capable clang.

#include <tx/transaction.hpp>

#include <cassert>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
  specie::tx::BlockBody body;
  std::span<const uint8_t> in(data, size);

  if (!specie::tx::DeserializeBlockBody(in, body))
    return 0;

  const std::vector<uint8_t> ser1 = specie::tx::SerializeBlockBody(body);
  specie::tx::BlockBody body2;
  const bool reparsed = specie::tx::DeserializeBlockBody(ser1, body2);
  assert(reparsed && "a body the codec produced must itself deserialize");
  const std::vector<uint8_t> ser2 = specie::tx::SerializeBlockBody(body2);
  assert(ser1 == ser2 && "Serialize after Deserialize must be canonical/idempotent");
  (void)reparsed;
  return 0;
}
