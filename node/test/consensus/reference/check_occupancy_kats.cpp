// Cross-language KAT for block occupancy, reproducing conformance/occupancy_kats.json.
// The base-fee rule takes two inputs derived from a block's shape: payload vbytes and block load.
// This program recomputes both for every vector with ledger.hpp's payload_vbytes, vsize and
// block_load and requires equality with the file. It also checks that the vectors cover v2 and v3
// transactions, releases, matured outputs and two-output coinbases.
#include "ledger.hpp"

#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using namespace specie_core;

static std::string slurp(const char* path) {
  std::ifstream f(path);
  if (!f) {
    std::fprintf(stderr, "FAIL: cannot open %s\n", path);
    std::exit(1);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}
static std::string nth(const std::string& js, const std::string& key, int n) {
  size_t pos = 0;
  for (int i = 0; i <= n; i++) {
    pos = js.find("\"" + key + "\"", i == 0 ? 0 : pos + 1);
    if (pos == std::string::npos) {
      std::fprintf(stderr, "FAIL: %s #%d missing\n", key.c_str(), n);
      std::exit(1);
    }
  }
  size_t q1 = js.find('"', js.find(':', pos) + 1);
  size_t q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint64_t u64(const std::string& s) {
  return std::strtoull(s.c_str(), nullptr, 10);
}
static int count(const std::string& js, const std::string& key) {
  int n = 0;
  size_t pos = 0;
  while ((pos = js.find("\"" + key + "\"", pos)) != std::string::npos) {
    n++;
    pos++;
  }
  return n;
}
static std::vector<std::array<uint64_t, 3>> shapes(const std::string& s) {
  std::vector<std::array<uint64_t, 3>> out;
  size_t p = 0;
  while (p < s.size()) {
    size_t c = s.find(',', p);
    if (c == std::string::npos)
      c = s.size();
    std::string t = s.substr(p, c - p);
    size_t a = t.find(':'), b = t.find(':', a + 1);
    out.push_back({u64(t.substr(0, a)), u64(t.substr(a + 1, b - a - 1)), u64(t.substr(b + 1))});
    p = c + 1;
  }
  return out;
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/occupancy_kats.json";
  std::string js = slurp(path);
  int pass = 0, fail = 0;
  auto chk = [&](const std::string& n, bool ok) {
    if (ok) {
      pass++;
      std::printf("  OK   %s\n", n.c_str());
    } else {
      fail++;
      std::printf("  FAIL %s\n", n.c_str());
    }
  };
  int n = count(js, "payload_vbytes") - 0;
  bool saw_v2 = false, saw_v3 = false, saw_rel = false, saw_mat = false, saw_cb2 = false;
  for (int i = 0; i < n; i++) {
    std::string name = nth(js, "name", i);
    uint64_t cb = u64(nth(js, "coinbase_outputs", i)), rel = u64(nth(js, "releases", i)),
             mat = u64(nth(js, "matured", i));
    auto txs = shapes(nth(js, "txs", i));
    uint64_t sum_vs = 0, tin = 0, tout = 0, v2 = 0, v3 = 0;
    for (auto& t : txs) {
      sum_vs += vsize((uint8_t)t[0], (size_t)t[1], (size_t)t[2]);
      tin += t[1];
      tout += t[2];
      v2 += (t[0] == 2);
      v3 += (t[0] == 3);
    }
    saw_v2 |= v2 > 0;
    saw_v3 |= v3 > 0;
    saw_rel |= rel > 0;
    saw_mat |= mat > 0;
    saw_cb2 |= cb == 2;
    (void)mat;
    uint64_t want_pl = u64(nth(js, "payload_vbytes", i)), want_ld = u64(nth(js, "load", i));
    chk("payload_vbytes " + name, payload_vbytes(cb, sum_vs, rel) == want_pl);
    chk("block_load " + name, block_load(cb, tin, tout, v2, v3, rel) == want_ld);
  }
  chk("shape coverage v2/v3/release/matured/2-coinbase", saw_v2 && saw_v3 && saw_rel && saw_mat && saw_cb2);
  chk("block_load(1,0,0,0,0,32) == 5", block_load(1, 0, 0, 0, 0, 32) == 5);
  chk("block_load(1,0,0,0,0,33) == 5", block_load(1, 0, 0, 0, 0, 33) == 5);
  chk("block_load(1,0,0,0,0,39) == 5", block_load(1, 0, 0, 0, 0, 39) == 5);
  chk("block_load(1,0,0,0,0,40) == 6", block_load(1, 0, 0, 0, 0, 40) == 6);
  chk("block_load(1,1,1,0,0,32) == 5", block_load(1, 1, 1, 0, 0, 32) == 5);
  chk("block_capacity_load(1,0,0,0,0,0,32) == 5", block_capacity_load(1, 0, 0, 0, 0, 0, 32) == 5);
  chk("payload_vbytes(1,0,32) == 69 + 32*152", payload_vbytes(1, 0, 32) == 69 + 32 * 152);
  std::printf("==== C++ occupancy KATs (payload_vbytes + block_load): %d passed, %d failed ====\n", pass, fail);
  return fail ? 1 : 0;
}
