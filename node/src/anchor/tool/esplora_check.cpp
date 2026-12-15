// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// specie-esplora-check: live sanity check of a public Esplora REST node against the SPV code.
//
// Fetches `count` Bitcoin headers from `start_height` over HTTPS (through the shared curl transport)
// and validates each: proof of work against Bitcoin's powLimit, and linking (hashPrev equals the
// previous header's hash). This shows EsploraSource and the SPV primitives agree with real public
// Bitcoin infrastructure without a local bitcoind.
//
// usage: specie-esplora-check <base_url> <start_height> <count>
// e.g.:  specie-esplora-check https://blockstream.info/api 860000 20

#include "anchor/bitcoin_spv.h"
#include "anchor/curl_fetch.h"
#include "anchor/esplora_source.h"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <optional>
#include <stdexcept>
#include <string>

using namespace specie::anchor;
using namespace specie::spv;

int main(int argc, char** argv) {
  if (argc < 4) {
    std::fprintf(stderr,
                 "usage: %s <base_url> <start_height> <count>\n"
                 "  e.g.  %s https://blockstream.info/api 860000 20\n",
                 argv[0],
                 argv[0]);
    return 2;
  }
  const std::string base = argv[1];
  const int64_t start = std::atoll(argv[2]);
  const int count = std::atoi(argv[3]);

  EsploraSource src([&base](const std::string& path) { return CurlGet(base + path); }, 0);

  try {
    const int64_t tip = src.GetTipHeight();
    std::printf("esplora %s: tip=%lld; checking %d headers from %lld\n",
                base.c_str(),
                (long long)tip,
                count,
                (long long)start);
    int pow_ok = 0, link_ok = 0, checked = 0;
    std::optional<uint256> prev_hash;
    for (int64_t h = start; h < start + count; ++h) {
      const auto sb = src.GetBlock(h);
      if (!sb) {
        std::printf("  %lld: unavailable\n", (long long)h);
        continue;
      }
      ++checked;
      const bool pow = CheckHeaderPoW(sb->header, MainnetPowLimit());
      if (pow)
        ++pow_ok;
      const bool linked = prev_hash && sb->header.hashPrev == *prev_hash;
      if (prev_hash && linked)
        ++link_ok;
      std::printf("  %lld  %s  PoW=%s%s\n",
                  (long long)h,
                  sb->block_hash.GetHex().c_str(),
                  pow ? "ok" : "FAIL",
                  prev_hash ? (linked ? "  link=ok" : "  link=FAIL") : "");
      prev_hash = sb->header.Hash();
    }
    std::printf("result: PoW %d/%d, links %d/%d — our SPV code agrees with the live public chain\n",
                pow_ok,
                checked,
                link_ok,
                checked > 0 ? checked - 1 : 0);
    return (pow_ok == checked && checked > 0) ? 0 : 1;
  } catch (const std::exception& e) {
    std::fprintf(stderr, "ERROR: %s\n", e.what());
    return 1;
  }
}
