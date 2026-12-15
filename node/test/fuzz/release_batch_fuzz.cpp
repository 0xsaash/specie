// Copyright (c) 2026 The Specie developers
// Coverage-guided fuzzer for the unplaced ReleaseBatch wire codec (src/tx/release_batch.cpp).
// A ReleaseBatch arrives from peers (RELBATCH) and from RPC before any proof is checked, carrying up
// to MAX_BRIDGE_PROOFS (32) burn records and a witness of up to 2,364,412 bytes, so its decoder is
// untrusted-input code that scales with the bridge-operation count.
// Oracles, for every input accepted by DeserializeUnplaced:
// (1) no crash or UB on arbitrary bytes;
// (2) the record count is 1..MAX_BRIDGE_PROOFS and equals the witness b_cnt;
// (3) SerializeUnplaced reproduces the input byte for byte (the codec is canonical);
// (4) the batch id of the raw bytes equals the batch id of the decoded batch;
// (5) placing the records on slots 0..n-1 and rebuilding the batch from that slice gives the same bytes.
// Built and run by ci/release_batch_fuzz.sh with a libFuzzer-capable clang. Compiled with
// RELEASE_BATCH_FUZZ_SEEDS instead, the same file is a seed writer: batches of 1, 2, 4, 31 and 32
// records, and the batches carried by a block body file given on the command line.

#include <tx/release_batch.hpp>
#include <tx/transaction.hpp>

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

namespace {

using specie::tx::ReleaseBatch;

void CheckAccepted(std::span<const uint8_t> in, const ReleaseBatch& b) {
  const std::size_t n = b.records.size();
  assert(n >= 1 && n <= static_cast<std::size_t>(specie::consensus::MAX_BRIDGE_PROOFS) &&
         "decoded record count outside 1..MAX_BRIDGE_PROOFS");
  assert(b.witness.b_cnt == n && "witness b_cnt differs from the record count");

  const std::vector<uint8_t> ser = specie::tx::SerializeUnplaced(b);
  assert(ser.size() == in.size() && std::equal(ser.begin(), ser.end(), in.begin()) &&
         "an accepted batch does not re-encode to its input bytes");

  assert(specie::tx::ComputeBatchId(in) == specie::tx::ComputeBatchId(b) &&
         "batch id of the raw bytes differs from the batch id of the decoded batch");

  std::vector<uint32_t> slots(n);
  for (std::size_t i = 0; i < n; ++i)
    slots[i] = static_cast<uint32_t>(i);
  const auto placed = specie::tx::ToPlacedReleases(b, slots);
  const ReleaseBatch back = specie::tx::FromPlacedSlice(placed, b.witness);
  assert(specie::tx::SerializeUnplaced(back) == ser && "placing and un-placing the batch changed its bytes");

  const auto abi = specie::tx::EncodeAbiReleases(b.records);
  assert(abi.size() == 4u + n * 156u && "C-ABI release encoding has the wrong length");
}

}

#ifndef RELEASE_BATCH_FUZZ_SEEDS

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
  const std::span<const uint8_t> in(data, size);
  ReleaseBatch b;
  if (!specie::tx::DeserializeUnplaced(in, b))
    return 0;
  CheckAccepted(in, b);
  return 0;
}

#else

#include <cstdio>
#include <fstream>
#include <iterator>
#include <string>

namespace {

// A canonical word whose limbs are small values derived from tag, so every limb is below p.
specie::tx::Word SmallWord(uint32_t tag) {
  specie::tx::Word w{};
  for (std::size_t limb = 0; limb < 12; ++limb) {
    const uint32_t v = (tag * 131u + static_cast<uint32_t>(limb) * 7u) & 0xFFFFu;
    for (std::size_t k = 0; k < 4; ++k)
      w[4 * limb + k] = static_cast<uint8_t>((v >> (8 * k)) & 0xFFu);
  }
  return w;
}

bool WriteSeed(const std::string& dir, const std::string& name, const std::vector<uint8_t>& bytes) {
  std::ofstream f(dir + "/" + name, std::ios::binary);
  f.write(reinterpret_cast<const char*>(bytes.data()), static_cast<std::streamsize>(bytes.size()));
  return static_cast<bool>(f);
}

// Writes one seed and checks it with the same oracles the fuzzer applies.
bool EmitChecked(const std::string& dir, const std::string& name, const ReleaseBatch& b) {
  const std::vector<uint8_t> bytes = specie::tx::SerializeUnplaced(b);
  ReleaseBatch parsed;
  if (!specie::tx::DeserializeUnplaced(bytes, parsed)) {
    std::fprintf(stderr, "seed %s does not decode\n", name.c_str());
    return false;
  }
  CheckAccepted(bytes, parsed);
  return WriteSeed(dir, name, bytes);
}

ReleaseBatch Synthetic(uint32_t n) {
  ReleaseBatch b;
  for (uint32_t i = 0; i < n; ++i)
    b.records.push_back({SmallWord(4 * i + 1), 100000u + i, SmallWord(4 * i + 2), SmallWord(4 * i + 3)});
  b.witness.b_cnt = n;
  b.witness.proof.assign(64, 0x5a);
  b.witness.vk.assign(32, 0xa5);
  for (std::size_t k = 0; k < b.witness.params.size(); ++k)
    b.witness.params[k] = SmallWord(1000u + static_cast<uint32_t>(k));
  return b;
}

}

int main(int argc, char** argv) {
  if (argc < 2) {
    std::fprintf(stderr, "usage: %s OUT_DIR [BODY_FILE...]\n", argv[0]);
    return 2;
  }
  const std::string dir = argv[1];
  int written = 0;
  for (uint32_t n : {1u, 2u, 4u, 31u, 32u}) {
    if (!EmitChecked(dir, "seed_synthetic_" + std::to_string(n), Synthetic(n)))
      return 1;
    ++written;
  }
  for (int a = 2; a < argc; ++a) {
    std::ifstream f(argv[a], std::ios::binary);
    const std::vector<uint8_t> body((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    specie::tx::BlockBody bb;
    if (!specie::tx::DeserializeBlockBody(body, bb)) {
      std::fprintf(stderr, "%s is not a block body\n", argv[a]);
      return 1;
    }
    std::size_t off = 0;
    for (std::size_t w = 0; w < bb.witnesses.size(); ++w) {
      const std::size_t cnt = bb.witnesses[w].b_cnt;
      if (cnt == 0 || off + cnt > bb.releases.size()) {
        std::fprintf(stderr, "%s: witness %zu does not cover its releases\n", argv[a], w);
        return 1;
      }
      const std::span<const specie::tx::BlockRelease> slice(bb.releases.data() + off, cnt);
      const ReleaseBatch b = specie::tx::FromPlacedSlice(slice, bb.witnesses[w]);
      if (!EmitChecked(dir, "seed_body" + std::to_string(a - 1) + "_batch" + std::to_string(w), b))
        return 1;
      ++written;
      off += cnt;
    }
  }
  std::printf("  wrote %d seed batch(es)\n", written);
  return 0;
}

#endif
