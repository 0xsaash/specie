// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Benchmark: the real cost of one proof-of-work attempt, and the block time a given powLimit buys.
// Per nonce the PoW is 8 Poseidon2 width-24 permutations over the 9 header Words, then one Blake3
// over the domain-tagged header prefix and digest. Poseidon2 is built for low constraint count in
// a circuit, not software speed, so it dominates; Blake3 throughput figures overstate the hashrate.
// The in-tree grinder is a reference implementation; production mining is done by external miners.
// Reports ns per attempt, attempts/sec, the Poseidon2/Blake3 split, and implied seconds per block
// at each powLimit (one thread). Standalone target, excluded from the per-commit suite.

#include "chainstate/blake3_pow.hpp"
#include "chainstate/block.hpp"

#include <arith_uint256.h>
#include <uint256.h>

#include <chrono>
#include <cstdint>
#include <cstdio>

namespace {

CBlockHeader CanonicalHeader() {
  CBlockHeader h;
  h.SetNull();
  h.nVersion = 1;
  h.nBits = 0x207fffff;
  h.nTime = 1893456000;
  h.rulesVersion = 1;
  auto fill = [](auto& blob, uint8_t b) {
    for (size_t i = 0; i < blob.size(); ++i)
      blob.begin()[i] = b;
  };
  fill(h.stateRoot, 0x11);
  fill(h.ringRoot, 0x22);
  fill(h.executionRoot, 0x33);
  fill(h.bridgeRoot, 0x44);
  return h;
}

double SecondsPerBlock(const char* label, const char* powlimit_hex, double attempts_per_sec) {
  const auto parsed = uint256::FromHex(powlimit_hex);
  if (!parsed) {
    std::printf("  %-28s BAD HEX\n", label);
    return 0.0;
  }
  const arith_uint256 target = UintToArith256(*parsed);
  const arith_uint256 one{1};
  arith_uint256 denom = target + one;
  arith_uint256 expected = (~denom / denom) + one;
  const double exp_d = expected.getdouble();
  const double secs = exp_d / attempts_per_sec;
  std::printf("  %-28s expected %.3e attempts -> %10.2f s/block\n", label, exp_d, secs);
  return secs;
}

}

int main() {
  CBlockHeader h = CanonicalHeader();

  for (uint32_t n = 0; n < 1000; ++n) {
    h.nNonce = n;
    (void)specie::crypto::PowHash(h);
  }

  constexpr int kIters = 20000;
  using clk = std::chrono::steady_clock;

  auto t0 = clk::now();
  uint32_t sink = 0;
  for (int i = 0; i < kIters; ++i) {
    h.nNonce = static_cast<uint32_t>(i);
    const auto id = specie::crypto::PowHash(h);
    if (id)
      sink ^= id->begin()[0];
  }
  auto t1 = clk::now();

  for (int i = 0; i < kIters; ++i) {
    h.nNonce = static_cast<uint32_t>(i);
    const auto d = specie::crypto::PowDigest(h);
    if (d)
      sink ^= (*d)[0];
  }
  auto t2 = clk::now();

  const double full_ns = std::chrono::duration<double, std::nano>(t1 - t0).count() / kIters;
  const double fold_ns = std::chrono::duration<double, std::nano>(t2 - t1).count() / kIters;
  const double blake_ns = full_ns - fold_ns;
  const double hps = 1e9 / full_ns;

  std::printf("pow_bench (single thread, %d iterations)   [sink %u]\n\n", kIters, sink);
  std::printf("  full attempt        %8.0f ns  = %10.0f attempts/sec\n", full_ns, hps);
  std::printf("    Poseidon2 fold    %8.0f ns  (%.1f%%)   8 x width-24 permutations\n",
              fold_ns,
              100.0 * fold_ns / full_ns);
  std::printf("    Blake3 + rest     %8.0f ns  (%.1f%%)   Blake3(dom‖len‖header[292]‖digest[48])\n\n",
              blake_ns,
              100.0 * blake_ns / full_ns);

  std::printf("implied block time at each powLimit (ONE grinding thread):\n");
  SecondsPerBlock("Specie mainnet/testnet", "0000010000000000000000000000000000000000000000000000000000000000", hps);
  SecondsPerBlock("Bitcoin mainnet/testnet3", "00000000ffff0000000000000000000000000000000000000000000000000000", hps);
  std::printf("\n");

  std::printf("powLimit needed for a target block time (one thread):\n");
  for (const double want : {10.0, 30.0, 120.0, 600.0}) {
    const double attempts = want * hps;
    if (attempts < 1.0)
      continue;
    const arith_uint256 att{static_cast<uint64_t>(attempts)};
    const arith_uint256 target = (~arith_uint256{0}) / att;
    std::printf("  %6.0f s/block -> target %s  (compact nBits 0x%08x)\n",
                want,
                ArithToUint256(target).GetHex().c_str(),
                target.GetCompact());
  }
  return 0;
}
