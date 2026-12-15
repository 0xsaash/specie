// Direct checks of the signing-domain schedule and limbs in the C++ consensus code.
// Verifies the network ids (mainnet 1, testnet 2, regtest 3) and that every launch height maps to
// fork id 0
// with the expected domain limbs, and that the test activation schedule resolves heights correctly.
#include "signing_domain.hpp"

#include <cstdint>
#include <initializer_list>
#include <cstdio>

using namespace specie_core;

int main() {
  int bad = 0;
  const struct {
    uint32_t id;
    const char* name;
  } networks[] = {{NET_MAINNET, "mainnet"}, {NET_TESTNET, "testnet"}, {NET_REGTEST, "regtest"}};
  const uint32_t designated[] = {1, 2, 3};
  for (unsigned i = 0; i < 3; ++i) {
    if (networks[i].id != designated[i]) {
      std::fprintf(stderr, "%s network id changed\n", networks[i].name);
      ++bad;
    }
    for (uint64_t h : {0ULL, 1ULL, 999ULL, 1000ULL, 1000000ULL}) {
      uint32_t limbs[4]{};
      domain_limbs(networks[i].id, h, limbs);
      if (fork_id_at(networks[i].id, h) != 0 || limbs[0] != designated[i] || limbs[1] != 0 || limbs[2] != 0 ||
          limbs[3] != 0) {
        std::fprintf(stderr, "%s height %llu: wrong launch domain\n", networks[i].name, (unsigned long long)h);
        ++bad;
      }
    }
  }
  const size_t n = sizeof(FORK_SCHEDULE_TEST_ACTIVATION) / sizeof(ForkEntry);
  if (n != 2 || FORK_SCHEDULE_TEST_ACTIVATION[0].height != 0 || FORK_SCHEDULE_TEST_ACTIVATION[0].fork_id != 0 ||
      FORK_SCHEDULE_TEST_ACTIVATION[1].height != 1000 || FORK_SCHEDULE_TEST_ACTIVATION[1].fork_id != 7) {
    std::fprintf(stderr, "test activation schedule changed\n");
    ++bad;
  }
  for (const auto& probe : {ForkEntry{0, 0}, {999, 0}, {1000, 7}, {1001, 7}}) {
    if (fork_id_at_in(FORK_SCHEDULE_TEST_ACTIVATION, n, probe.height) != probe.fork_id) {
      std::fprintf(stderr, "activation lookup at %llu failed\n", (unsigned long long)probe.height);
      ++bad;
    }
  }
  if (bad)
    return 1;
  std::puts("==== signing-domain direct checks: PASS ====");
  return 0;
}
