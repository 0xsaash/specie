#pragma once
// Signing domain: the (network_id, fork_id) pair a transaction signature is bound to.
// This header is consensus authority and must agree with the Rust validity crate's signing domain;
// boundary tests on both sides pin the designated ids, launch schedules, signing limbs and activation.
// The pair is designated, never derived from a genesis hash, and an identifier is never reused.
// The fork schedule is compile-time because changing fork_id changes the signing preimage. The
// fork is read at the authenticated inclusion height, never the tip, so a reorg cannot change the
// verdict on a signed transaction.
#include <cstdint>
#include <cstddef>

namespace specie_core {

// Designated network identifiers.
enum NetworkId : uint32_t { NET_MAINNET = 1, NET_TESTNET = 2, NET_REGTEST = 3 };

// A fork activation: fork_id takes effect from height.
struct ForkEntry {
  uint64_t height;
  uint32_t fork_id;
};

static const ForkEntry FORK_SCHEDULE_MAINNET[] = {{0, 0}};
static const ForkEntry FORK_SCHEDULE_TESTNET[] = {{0, 0}};
static const ForkEntry FORK_SCHEDULE_REGTEST[] = {{0, 0}};

static const ForkEntry FORK_SCHEDULE_TEST_ACTIVATION[] = {{0, 0}, {1000, 7}};

// Returns the fork schedule of a network and its length.
static inline const ForkEntry* fork_schedule_of(uint32_t network_id, size_t* n) {
  switch (network_id) {
  case NET_MAINNET:
    *n = sizeof(FORK_SCHEDULE_MAINNET) / sizeof(ForkEntry);
    return FORK_SCHEDULE_MAINNET;
  case NET_TESTNET:
    *n = sizeof(FORK_SCHEDULE_TESTNET) / sizeof(ForkEntry);
    return FORK_SCHEDULE_TESTNET;
  default:
    *n = sizeof(FORK_SCHEDULE_REGTEST) / sizeof(ForkEntry);
    return FORK_SCHEDULE_REGTEST;
  }
}

// The fork_id in force at height: the last entry activated at or below it.
static inline uint32_t fork_id_at_in(const ForkEntry* s, size_t n, uint64_t height) {
  uint32_t id = s[0].fork_id;
  for (size_t i = 0; i < n; i++) {
    if (s[i].height <= height)
      id = s[i].fork_id;
    else
      break;
  }
  return id;
}

// The fork_id of a network in force at height.
static inline uint32_t fork_id_at(uint32_t network_id, uint64_t height) {
  size_t n = 0;
  const ForkEntry* s = fork_schedule_of(network_id, &n);
  return fork_id_at_in(s, n, height);
}

// Signing-domain limbs [N0, N1, D0, D1], 16 bits each, low limb first.
static inline void domain_limbs(uint32_t network_id, uint64_t height, uint32_t out[4]) {
  const uint32_t d = fork_id_at(network_id, height);
  out[0] = network_id & 0xFFFFu;
  out[1] = network_id >> 16;
  out[2] = d & 0xFFFFu;
  out[3] = d >> 16;
}

}
