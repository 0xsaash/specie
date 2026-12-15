// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The transaction set the mempool mechanics test exercises, built deterministically from one
// owner key, plus the on-disk fixture format.
// Both the generator (gen_mempool_fixture) and the test build the identical unsigned transactions.
// The generator signs each once; the fixture stores the owner root followed by length-prefixed
// signatures (u32 LE length, then bytes) in the order t1, t1b, t1c, tA, tHi, tHi2.
// The test loads the fixture and assigns signatures by index, so it never signs at runtime.
// Changing any opening changes a txid and invalidates the committed signatures; regenerate them.

#ifndef SPECIE_TEST_MEMPOOL_FIXTURE_HPP
#define SPECIE_TEST_MEMPOOL_FIXTURE_HPP

#include <tx/transaction.hpp>
#include <consensus/consensus_constants.h>

#include <array>
#include <cstdint>
#include <vector>

namespace specie::testfix {

using specie::tx::Word;
using specie::tx::SpecieTransaction;

// Signed fee ceiling, above realized plus security fee for every mechanics transaction.
inline constexpr uint64_t FEE = 100000;

inline Word Wd(uint8_t b) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = b + i;
  return w;
}

inline constexpr uint64_t COIN1_AMOUNT = 50000000;
inline constexpr uint64_t COIN2_AMOUNT = 50000000;
inline Word Coin1Salt() {
  return specie::tx::CoinbaseSalt(1, 0);
}
inline Word Coin2Salt() {
  return specie::tx::CoinbaseSalt(2, 0);
}
inline constexpr uint64_t COIN3_AMOUNT = 90000000;
inline Word Coin3Salt() {
  return specie::tx::CoinbaseSalt(3, 0);
}
inline constexpr uint64_t COIN4_AMOUNT = 90000000;
inline Word Coin4Salt() {
  return specie::tx::CoinbaseSalt(4, 0);
}

struct MechanicsTxs {
  SpecieTransaction t1, t1b, t1c, tA, tHi, tHi2;
};

// Builds the unsigned mechanics transactions (RBF, capacity and rank cases) spending owner coins.
inline MechanicsTxs BuildMechanicsTxs(const Word& owner) {
  MechanicsTxs m;
  constexpr uint64_t REALIZED = 1;
  // spec: def:txexpiry
  constexpr uint64_t EXPIRY = 1'000'000;
  m.t1.fee_max = FEE;
  m.t1.expiry_height = EXPIRY;
  m.t1.inputs.push_back({COIN1_AMOUNT, owner, Coin1Salt(), {}});
  m.t1.outputs.push_back({COIN1_AMOUNT - REALIZED, Wd(0xD0), Wd(0xD1)});
  m.t1b.fee_max = FEE + 10;
  m.t1b.expiry_height = EXPIRY;
  m.t1b.inputs.push_back({COIN1_AMOUNT, owner, Coin1Salt(), {}});
  m.t1b.outputs.push_back({COIN1_AMOUNT - REALIZED, Wd(0xD2), Wd(0xD3)});
  m.t1c.fee_max = FEE;
  m.t1c.expiry_height = EXPIRY;
  m.t1c.inputs.push_back({COIN1_AMOUNT, owner, Coin1Salt(), {}});
  m.t1c.outputs.push_back({COIN1_AMOUNT - REALIZED, Wd(0xD4), Wd(0xD5)});
  m.tA.fee_max = FEE;
  m.tA.expiry_height = EXPIRY;
  m.tA.inputs.push_back({COIN2_AMOUNT, owner, Coin2Salt(), {}});
  m.tA.outputs.push_back({COIN2_AMOUNT - REALIZED, Wd(0xD0), Wd(0xD1)});
  m.tHi.fee_max = FEE;
  m.tHi.expiry_height = EXPIRY;
  m.tHi.inputs.push_back({COIN3_AMOUNT, owner, Coin3Salt(), {}});
  m.tHi.outputs.push_back({COIN3_AMOUNT - REALIZED, Wd(0xD6), Wd(0xD7)});
  // This two-input transaction has a larger security fee; FEE must stay above it or the
  // mempool rejects it as never includable.
  m.tHi2.fee_max = FEE;
  m.tHi2.expiry_height = EXPIRY;
  m.tHi2.inputs.push_back({COIN3_AMOUNT, owner, Coin3Salt(), {}});
  m.tHi2.inputs.push_back({COIN4_AMOUNT, owner, Coin4Salt(), {}});
  m.tHi2.outputs.push_back({COIN3_AMOUNT + COIN4_AMOUNT - REALIZED, Wd(0xD8), Wd(0xD9)});
  return m;
}

inline constexpr int FIXTURE_NSIGS = 6;

}

#endif
