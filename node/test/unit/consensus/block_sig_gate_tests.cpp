// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the block signature gate, tx::VerifyBlockBodySignatures.
// At block connect, every regular transaction's one-time WOTS+ signature over dig(tx) must verify
// under the owner Word of its input, before any state transition. The gate does not depend on coin
// state and runs for every connected block.
// The tests do not sign: they reuse the committed fixture mempool_keys.bin (a key plus signatures
// for the canonical mechanics transactions), so no prover is needed. Valid signatures verifying
// with no coin state set up shows the gate is independent of it.
#include "util/mempool_fixture.hpp"

#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <fstream>
#include <vector>

using specie::tx::BlockBody;
using specie::tx::SpecieTransaction;
using specie::tx::Word;

namespace {
constexpr const char* FIXTURE = "node/test/fixtures/mempool_keys.bin";

bool LoadFixture(Word& owner, std::vector<std::vector<uint8_t>>& sigs) {
  std::ifstream f(FIXTURE, std::ios::binary);
  if (!f)
    return false;
  f.read(reinterpret_cast<char*>(owner.data()), 48);
  if (f.gcount() != 48)
    return false;
  for (int i = 0; i < specie::testfix::FIXTURE_NSIGS; ++i) {
    uint8_t lb[4];
    f.read(reinterpret_cast<char*>(lb), 4);
    if (f.gcount() != 4)
      return false;
    const uint32_t len = lb[0] | (lb[1] << 8) | (lb[2] << 16) | (uint32_t(lb[3]) << 24);
    std::vector<uint8_t> s(len);
    f.read(reinterpret_cast<char*>(s.data()), len);
    if ((uint32_t)f.gcount() != len)
      return false;
    sigs.push_back(std::move(s));
  }
  return true;
}

std::vector<uint8_t> SignedBody(const Word& owner,
                                const std::vector<std::vector<uint8_t>>& sigs,
                                int tx_i,
                                const std::vector<uint8_t>& sig) {
  auto m = specie::testfix::BuildMechanicsTxs(owner);
  SpecieTransaction* txs[] = {&m.t1, &m.t1b, &m.t1c, &m.tA};
  SpecieTransaction tx = *txs[tx_i];
  tx.inputs[0].sig = sig;
  BlockBody bb;
  bb.coinbase.push_back({5000, Word{}});
  bb.txs.push_back(tx);
  return specie::tx::SerializeBlockBody(bb);
}
}

BOOST_AUTO_TEST_SUITE(block_sig_gate)

BOOST_AUTO_TEST_CASE(valid_signature_accepted) {
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadFixture(owner, sigs), "load " << FIXTURE);
  BOOST_REQUIRE_EQUAL((int)sigs.size(), specie::testfix::FIXTURE_NSIGS);

  const auto body = SignedBody(owner, sigs, 0, sigs[0]);
  BOOST_CHECK(specie::tx::VerifyBlockBodySignatures(body, 3u, 0));
}

BOOST_AUTO_TEST_CASE(corrupted_signature_rejected) {
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadFixture(owner, sigs));

  auto bad = sigs[0];
  bad[bad.size() / 2] ^= 0xff;
  const auto body = SignedBody(owner, sigs, 0, bad);
  BOOST_CHECK(!specie::tx::VerifyBlockBodySignatures(body, 3u, 0));
}

BOOST_AUTO_TEST_CASE(mismatched_signature_rejected) {
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadFixture(owner, sigs));

  const auto body = SignedBody(owner, sigs, 0, sigs[1]);
  BOOST_CHECK(!specie::tx::VerifyBlockBodySignatures(body, 3u, 0));
}

BOOST_AUTO_TEST_CASE(coinbase_only_vacuous) {
  BlockBody bb;
  bb.coinbase.push_back({5000, Word{}});
  const auto body = specie::tx::SerializeBlockBody(bb);
  BOOST_CHECK(specie::tx::VerifyBlockBodySignatures(body, 3u, 0));
}

BOOST_AUTO_TEST_CASE(second_input_bad_signature_rejected) {
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadFixture(owner, sigs));

  // tHi2 spends two coins of the same owner, so both inputs carry the same signature over one digest.
  auto m = specie::testfix::BuildMechanicsTxs(owner);
  SpecieTransaction tx = m.tHi2;
  BOOST_REQUIRE_EQUAL(tx.inputs.size(), 2u);
  tx.inputs[0].sig = sigs[5];
  tx.inputs[1].sig = sigs[5];
  BlockBody good;
  good.coinbase.push_back({5000, Word{}});
  good.txs.push_back(tx);
  BOOST_REQUIRE(specie::tx::VerifyBlockBodySignatures(specie::tx::SerializeBlockBody(good), 3u, 0));

  auto bad = sigs[5];
  bad[bad.size() / 2] ^= 0xff;
  tx.inputs[1].sig = bad;
  BlockBody bb;
  bb.coinbase.push_back({5000, Word{}});
  bb.txs.push_back(tx);
  BOOST_CHECK(!specie::tx::VerifyBlockBodySignatures(specie::tx::SerializeBlockBody(bb), 3u, 0));
}

BOOST_AUTO_TEST_CASE(second_tx_bad_signature_rejected) {
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadFixture(owner, sigs));

  auto m = specie::testfix::BuildMechanicsTxs(owner);
  SpecieTransaction a = m.t1;
  a.inputs[0].sig = sigs[0];
  SpecieTransaction b = m.tA;
  b.inputs[0].sig = sigs[3];

  BlockBody good;
  good.coinbase.push_back({5000, Word{}});
  good.txs.push_back(a);
  good.txs.push_back(b);
  BOOST_REQUIRE(specie::tx::VerifyBlockBodySignatures(specie::tx::SerializeBlockBody(good), 3u, 0));

  auto bad = sigs[3];
  bad[bad.size() / 2] ^= 0xff;
  b.inputs[0].sig = bad;
  BlockBody bb;
  bb.coinbase.push_back({5000, Word{}});
  bb.txs.push_back(a);
  bb.txs.push_back(b);
  BOOST_CHECK(!specie::tx::VerifyBlockBodySignatures(specie::tx::SerializeBlockBody(bb), 3u, 0));
}

BOOST_AUTO_TEST_CASE(other_network_rejected) {
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadFixture(owner, sigs));

  // The fixture signatures are over regtest (3) digests; mainnet (1) binds a different digest.
  const auto body = SignedBody(owner, sigs, 0, sigs[0]);
  BOOST_REQUIRE(specie::tx::VerifyBlockBodySignatures(body, 3u, 0));
  BOOST_CHECK(!specie::tx::VerifyBlockBodySignatures(body, 1u, 0));
}

BOOST_AUTO_TEST_CASE(truncated_body_rejected) {
  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE(LoadFixture(owner, sigs));

  auto body = SignedBody(owner, sigs, 0, sigs[0]);
  BOOST_REQUIRE(specie::tx::VerifyBlockBodySignatures(body, 3u, 0));
  body.pop_back();
  BOOST_CHECK(!specie::tx::VerifyBlockBodySignatures(body, 3u, 0));
  body.resize(body.size() / 2);
  BOOST_CHECK(!specie::tx::VerifyBlockBodySignatures(body, 3u, 0));
}

BOOST_AUTO_TEST_SUITE_END()
