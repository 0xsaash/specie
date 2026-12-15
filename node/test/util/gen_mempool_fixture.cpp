// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// One-shot generator for the committed mempool test fixture; not a gate test.
// Keygens a single one-time WOTS+ key, builds the mechanics transaction set from
// mempool_fixture.hpp, signs each transaction over its txid, and writes the owner followed by the
// signatures to the output path. The transactions share one key, which is fine for a test fixture
// because each signature verifies under the owner; one-time-key discipline belongs to the wallet.
// Run it again only when the transaction openings change, then commit the result.
// Usage: gen_mempool_fixture <out_path>

#include "mempool_fixture.hpp"

#include <chainstate/wallet_abi.h>

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <thread>
#include <vector>

using namespace specie::tx;
using namespace specie::testfix;

static void PutU32LE(std::vector<uint8_t>& b, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    b.push_back((v >> (8 * i)) & 0xff);
}

int main(int argc, char** argv) {
  if (argc < 2) {
    std::fprintf(stderr, "usage: gen_mempool_fixture <out_path>\n");
    return 2;
  }

  // The seed must be 48 bytes: the signer ABI reads 48 bytes regardless of its declared type,
  // so a shorter array would make the key depend on adjacent stack memory.
  std::array<uint8_t, 48> seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = static_cast<uint8_t>(0x11 + i);
  Word owner{};
  if (specie_sig_keygen(seed.data(), owner.data()) != 1) {
    std::fprintf(stderr, "wots keygen failed\n");
    return 1;
  }

  const MechanicsTxs m = BuildMechanicsTxs(owner);
  const SpecieTransaction* txs[FIXTURE_NSIGS] = {&m.t1, &m.t1b, &m.t1c, &m.tA, &m.tHi, &m.tHi2};

  std::vector<uint8_t> out(owner.begin(), owner.end());
  for (uint32_t i = 0; i < FIXTURE_NSIGS; ++i) {
    Word id{};
    if (!Txid(*txs[i], 3u, 0, id)) {
      std::fprintf(stderr, "txid %u failed\n", i);
      return 1;
    }
    size_t len = 0;
    specie_sig_sign(seed.data(), id.data(), nullptr, &len);
    std::vector<uint8_t> sig(len);
    if (specie_sig_sign(seed.data(), id.data(), sig.data(), &len) != 1) {
      std::fprintf(stderr, "sign %u failed\n", i);
      return 1;
    }
    sig.resize(len);
    PutU32LE(out, (uint32_t)sig.size());
    out.insert(out.end(), sig.begin(), sig.end());
    std::fprintf(stderr, "signed tx %u (sig %zu B)\n", i, sig.size());
  }

  std::ofstream f(argv[1], std::ios::binary);
  f.write(reinterpret_cast<const char*>(out.data()), out.size());
  f.close();
  std::fprintf(stderr, "wrote %zu bytes to %s\n", out.size(), argv[1]);
  return 0;
}
