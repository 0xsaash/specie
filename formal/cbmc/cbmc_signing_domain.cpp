// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// CBMC bounded model-checking proofs directly `#include`-ing unmodified
// `node/consensus/signing_domain.hpp`.
//
// Proves zero UB/pointer/bounds errors and exact domain-separation injectivity across all
// heights and networks, matching Verus `formal/verus/domain_and_order/`.

#include "node/consensus/signing_domain.hpp"

#include <cassert>
#include <cstdint>

extern "C" {
uint64_t nondet_u64();
uint32_t nondet_u32();
}

void proof_signing_domain() {
  uint64_t h1 = nondet_u64();
  uint64_t h2 = nondet_u64();
  uint32_t n1 = nondet_u32();
  uint32_t n2 = nondet_u32();
  __CPROVER_assume(n1 == specie_core::NET_MAINNET || n1 == specie_core::NET_TESTNET || n1 == specie_core::NET_REGTEST);
  __CPROVER_assume(n2 == specie_core::NET_MAINNET || n2 == specie_core::NET_TESTNET || n2 == specie_core::NET_REGTEST);

  uint32_t d1[4], d2[4];
  specie_core::domain_limbs(n1, h1, d1);
  specie_core::domain_limbs(n2, h2, d2);

  // Every limb is strictly 16-bit (< 65536 < KoalaBear prime).
  for (int i = 0; i < 4; ++i) {
    assert(d1[i] <= 0xFFFFu);
    assert(d2[i] <= 0xFFFFu);
  }
  // Exact 16-bit split reconstruction.
  uint32_t f1 = specie_core::fork_id_at(n1, h1);
  uint32_t f2 = specie_core::fork_id_at(n2, h2);
  assert((d1[0] | (d1[1] << 16)) == n1);
  assert((d1[2] | (d1[3] << 16)) == f1);

  // Anti-replay injectivity: distinct (network, fork) never collide on domain_limbs.
  if (n1 != n2 || f1 != f2) {
    assert(d1[0] != d2[0] || d1[1] != d2[1] || d1[2] != d2[2] || d1[3] != d2[3]);
  }

  // Test fork-activation schedule boundary semantics.
  uint32_t act = specie_core::fork_id_at_in(specie_core::FORK_SCHEDULE_TEST_ACTIVATION, 2, h1);
  if (h1 < 1000)
    assert(act == 0);
  else
    assert(act == 7);
}
