// Known-answer test for the derived coinbase salt, h2([height,0^11],[index,0^11]), at the
// width-24 digest.
// Recomputes each salt with coinbase_salt_12 from poseidon2_w24.hpp and compares it byte for byte
// with the hex pinned in conformance/coinbase_kats.json. The salt binds coinbase canonicity, so a
// drift between the Rust and C++ derivations would be a consensus divergence.
// Usage: check_coinbase_kats [path/to/coinbase_kats.json]
#include "poseidon2_w24.hpp"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>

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
static uint64_t nnum(const std::string& js, const std::string& key, int n) {
  size_t pos = 0;
  for (int i = 0; i <= n; i++) {
    pos = js.find("\"" + key + "\"", i == 0 ? 0 : pos + 1);
    if (pos == std::string::npos) {
      std::fprintf(stderr, "FAIL: %s #%d missing\n", key.c_str(), n);
      std::exit(1);
    }
  }
  size_t c = js.find(':', pos) + 1;
  while (c < js.size() && (js[c] == ' ' || js[c] == '\t'))
    c++;
  return std::strtoull(js.c_str() + c, nullptr, 10);
}
static std::string hexw(const uint32_t* w) {
  char buf[16];
  std::string s;
  for (int i = 0; i < 12; i++) {
    std::snprintf(buf, sizeof buf, "%08x", w[i]);
    s += buf;
  }
  return s;
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/coinbase_kats.json";
  std::string js = slurp(path);
  int pass = 0, fail = 0;

  int nvec = 0;
  {
    size_t p = 0;
    while ((p = js.find("\"salt\"", p)) != std::string::npos) {
      nvec++;
      p += 6;
    }
  }
  if (nvec < 5) {
    std::fprintf(stderr, "FAIL: need >= 5 coinbase-salt vectors, got %d\n", nvec);
    std::exit(1);
  }

  for (int i = 0; i < nvec; i++) {
    uint64_t height = nnum(js, "height", i);
    uint64_t index = nnum(js, "index", i);
    std::string want = nth(js, "salt", i);
    uint32_t s[12];
    coinbase_salt_12(height, index, s);
    std::string got = hexw(s);
    if (got == want) {
      pass++;
    } else {
      fail++;
      std::printf("  FAIL h=%llu idx=%llu\n    want %s\n    got  %s\n",
                  (unsigned long long)height,
                  (unsigned long long)index,
                  want.c_str(),
                  got.c_str());
    }
  }

  std::printf("==== check_coinbase_kats: %d passed, %d failed (%d vectors) ====\n", pass, fail, nvec);
  return fail == 0 ? 0 : 1;
}
