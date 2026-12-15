// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Benchmark: aggregate proof verify latency at production parameters, via specie_verify_aggregate.
// Uses the production-FRI fixture in conformance/mainnet/aggregate_kats/ (run from the repo root).
// Verification runs on the connect path under cs_main, so this is time the node does nothing else.
// One verify covers a whole branch, so a deep reorg or an initial sync that checks only the tip
// costs a single verify. Prints the p50/p90/p99 latency; see node/specs/PROOF-HANDLING-SPEC.md.
// The fixture is verified before timing. Standalone target, excluded from the per-commit suite.

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <chrono>
#include <fstream>
#include <string>
#include <vector>

extern "C" int32_t specie_verify_aggregate(const uint8_t* vk,
                                           size_t vk_len,
                                           const uint8_t* header,
                                           uint64_t height,
                                           const uint8_t* cum_work_be,
                                           const uint8_t* genesis_root,
                                           const uint8_t* genesis_id,
                                           const uint8_t* agg,
                                           size_t agg_len);

namespace {
std::string Slurp(const char* p) {
  std::ifstream f(p, std::ios::binary);
  if (!f) {
    std::fprintf(stderr, "FAIL: cannot read %s (run from the repo root)\n", p);
    std::exit(2);
  }
  return std::string((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}
std::vector<uint8_t> ReadFile(const char* p) {
  const std::string s = Slurp(p);
  return std::vector<uint8_t>(s.begin(), s.end());
}
std::string StrField(const std::string& js, const std::string& key) {
  const size_t pos = js.find("\"" + key + "\"");
  if (pos == std::string::npos) {
    std::fprintf(stderr, "FAIL: %s missing\n", key.c_str());
    std::exit(2);
  }
  const size_t q1 = js.find('"', js.find(':', pos) + 1);
  const size_t q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
long IntField(const std::string& js, const std::string& key) {
  const size_t pos = js.find("\"" + key + "\"");
  if (pos == std::string::npos) {
    std::fprintf(stderr, "FAIL: %s missing\n", key.c_str());
    std::exit(2);
  }
  return std::strtol(js.c_str() + js.find(':', pos) + 1, nullptr, 10);
}
std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> b(h.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = (uint8_t)std::stoi(h.substr(2 * i, 2), nullptr, 16);
  return b;
}
}

int main(int argc, char** argv) {
  const int iters = (argc > 1) ? std::atoi(argv[1]) : 200;

  const std::string js = Slurp("conformance/mainnet/aggregate_kats/vectors.json");
  const std::vector<uint8_t> vk = ReadFile("conformance/mainnet/aggregate_kats/vk.bin");
  const std::vector<uint8_t> agg = ReadFile("conformance/mainnet/aggregate_kats/aggregate.bin");
  const std::vector<uint8_t> hdr = FromHex(StrField(js, "header_hex"));
  const uint64_t height = (uint64_t)IntField(js, "height");
  const std::vector<uint8_t> cw = FromHex(StrField(js, "cum_work_be_hex"));
  const std::vector<uint8_t> groot = FromHex(StrField(js, "genesis_root_hex"));
  const std::vector<uint8_t> gid = FromHex(StrField(js, "genesis_id_hex"));

  const int32_t rc0 = specie_verify_aggregate(vk.data(),
                                              vk.size(),
                                              hdr.data(),
                                              height,
                                              cw.data(),
                                              groot.data(),
                                              gid.data(),
                                              agg.data(),
                                              agg.size());
  if (rc0 != 0) {
    std::fprintf(stderr, "FAIL: fixture does not verify (rc=%d) — refusing to benchmark\n", rc0);
    return 2;
  }

  for (int i = 0; i < 5; ++i) {
    (void)specie_verify_aggregate(vk.data(),
                                  vk.size(),
                                  hdr.data(),
                                  height,
                                  cw.data(),
                                  groot.data(),
                                  gid.data(),
                                  agg.data(),
                                  agg.size());
  }

  std::vector<double> ms;
  ms.reserve(iters);
  for (int i = 0; i < iters; ++i) {
    const auto t0 = std::chrono::steady_clock::now();
    const int32_t rc = specie_verify_aggregate(vk.data(),
                                               vk.size(),
                                               hdr.data(),
                                               height,
                                               cw.data(),
                                               groot.data(),
                                               gid.data(),
                                               agg.data(),
                                               agg.size());
    const auto t1 = std::chrono::steady_clock::now();
    if (rc != 0) {
      std::fprintf(stderr, "FAIL: verify returned rc=%d mid-run\n", rc);
      return 2;
    }
    ms.push_back(std::chrono::duration<double, std::milli>(t1 - t0).count());
  }
  std::sort(ms.begin(), ms.end());
  const auto pct = [&](double p) { return ms[std::min(ms.size() - 1, (size_t)(p * ms.size()))]; };

  std::printf("verify_bench — production FRI (108q/pow16), aggregate %zu B, VK %zu B, n=%d\n\n",
              agg.size(),
              vk.size(),
              iters);
  std::printf("  p50   %8.3f ms\n", pct(0.50));
  std::printf("  p90   %8.3f ms\n", pct(0.90));
  std::printf("  p99   %8.3f ms\n", pct(0.99));
  std::printf("  min   %8.3f ms\n  max   %8.3f ms\n", ms.front(), ms.back());
  return 0;
}
