// Cross-language known-answer test for the WOTS message-digit and checksum encoding
// (def:digest, def:wots).
// The boundary cases (all digits 0, all digits 3) cannot be reached from a real hash, so the encoding
// is pinned on synthetic messages: maximal checksum, minimal checksum, and lane-major digit order
// across a lane boundary. The Rust implementation pins the same expected values, so a wrong lane or
// bit endianness, or a wrong checksum digit count, fails in both.
//
//   c++ -std=c++17 -O2 check_wots_digits.cpp -o /tmp/check_v3_wots_digits && /tmp/check_v3_wots_digits
#include <cstdio>
#include <cstdlib>
#include <array>
#include "wots.hpp"
using namespace specie_wots;

static void req(bool ok, const char* what) {
  if (!ok) {
    std::fprintf(stderr, "FAIL: %s\n", what);
    std::exit(1);
  }
}

int main() {
  {
    std::array<uint32_t, 16> m{};
    auto d = digits_from_message(m);
    for (int i = 0; i < 128; i++)
      req(d[i] == 0, "cs-max message digit != 0");
    req(d[128] == 0 && d[129] == 0 && d[130] == 0 && d[131] == 2 && d[132] == 1, "cs-max checksum != [0,0,0,2,1]");
  }
  {
    std::array<uint32_t, 16> m;
    m.fill(0xFFFF);
    auto d = digits_from_message(m);
    for (int i = 0; i < 128; i++)
      req(d[i] == 3, "cs-min message digit != 3");
    for (int j = 128; j < 133; j++)
      req(d[j] == 0, "cs-min checksum != 0");
  }
  {
    std::array<uint32_t, 16> m;
    for (int w = 0; w < 16; w++)
      m[w] = (uint32_t)(w + 1);
    auto d = digits_from_message(m);
    for (int w = 0; w < 16; w++)
      for (int k = 0; k < 8; k++)
        req(d[8 * w + k] == (((uint32_t)(w + 1) >> (2 * k)) & 3u), "lane-major digit mismatch");
    req(d[0] == 1 && d[8] == 2, "lane boundary b_0/b_8 wrong");
  }
  std::printf("check_wots_digits: OK (checksum max/min + lane-major ordering)\n");
  return 0;
}
