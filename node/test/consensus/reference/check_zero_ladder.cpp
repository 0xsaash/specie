// Known-answer test for the empty-subtree (zero) hash ladder of the state tree.
// z_0 is the empty word and z_{k+1} = h2(z_k, z_k). The test pins z_1, z_5, z_15 and z_30
// (the genesis root), so a divergence at an intermediate depth, which would only show on
// non-empty trees, is caught. The values match the prover's KAT dump, so both implementations agree.
//
// Build: c++ -std=c++17 -O2 check_zero_ladder.cpp -o /tmp/check_v3_zero_ladder
#include <cstdio>
#include <cstdlib>
#include <string>
#include "state_tree.hpp"
using specie_core::W12;
using specie_core::W12ZERO;
using specie_core::h2;

static std::string hexw(const W12& w) {
  char buf[9];
  std::string s;
  for (uint32_t limb : w) {
    std::snprintf(buf, sizeof buf, "%08x", limb);
    s += buf;
  }
  return s;
}
static void req(bool ok, int k) {
  if (!ok) {
    std::fprintf(stderr, "FAIL: zero-ladder anchor z_%d mismatch\n", k);
    std::exit(1);
  }
}

int main() {
  W12 z = W12ZERO;
  for (int k = 1; k <= 30; k++) {
    z = h2(z, z);
    std::string h = hexw(z);
    if (k == 1)
      req(h == "7e0a11c67e77534f1b899de45a4b1e9a2dd6de4f1d0c957e01a366ed1dc623b2499f177f313f4e4e576f0d174d861b49", k);
    if (k == 5)
      req(h == "55647c00428450e970a266350f6801ac519768bd3691bd315eff815667af81c408e50bb127cc1bc73d723476502a0ae8", k);
    if (k == 15)
      req(h == "1ed8c0bd007a169672e537962fbd004f1e6232b147da248d2cc1e812471fc8a62b5aa0481050551b0a30c0ec2491623d", k);
    if (k == 30)
      req(h == "0b0d385d50091c12003c74d130a81da81614843263228c4e42d42ae64908ac2f5fc32e7b371ab14f0c2abd9e34b2270d", k);
  }
  std::printf("check_zero_ladder: OK (z_1, z_5, z_15, z_30 anchor the empty-subtree ladder)\n");
  return 0;
}
