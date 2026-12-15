// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the producer body wire format (node/producer_body.hpp) used by the -prove driver.
// The producer body is what the node hands to the fold prover: emission (u64 LE), coinbase leaf,
// the mandatory matured-slot section, then n_tx and the transactions in wire form.
// The tests rebuild the expected bytes from the pinned sub-encodings so a framing change is caught.
// They also check that DeserializeProducerBody enforces its own emission and matured-slot bounds,
// and that a release witness carries exactly five parameter Words (a seven-Word body is rejected).

#include <node/producer_body.hpp>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <vector>

using specie::tx::SpecieTransaction;
using specie::tx::TxInput;
using specie::tx::TxOutput;
using specie::tx::Word;
using specie::tx::BlockBody;
using specie::tx::CoinbaseOutput;
using specie::node::SerializeProducerBody;
using specie::node::DeserializeProducerBody;

namespace {
Word Wd(uint8_t base) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(base + i);
  return w;
}
void put_u32(std::vector<uint8_t>& b, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    b.push_back((v >> (8 * i)) & 0xff);
}
void put_u64(std::vector<uint8_t>& b, uint64_t v) {
  for (int i = 0; i < 8; ++i)
    b.push_back((v >> (8 * i)) & 0xff);
}
}

BOOST_AUTO_TEST_SUITE(producer_body)

BOOST_AUTO_TEST_CASE(frames_emission_coinbase_and_wiretxs) {
  BlockBody bb;
  bb.coinbase.push_back(CoinbaseOutput{5000, Wd(0x10)});
  SpecieTransaction tx;
  tx.fee_max = 7;
  tx.inputs.push_back({1000, Wd(0x20), Wd(0x21), std::vector<uint8_t>(6404, 0xAB)});
  tx.outputs.push_back({993, Wd(0x30), Wd(0x31)});
  bb.txs.push_back(tx);

  const std::vector<uint8_t> got = SerializeProducerBody(bb);

  std::vector<uint8_t> want;
  put_u64(want, 5000);
  want.push_back(1);
  put_u64(want, 5000);
  {
    const Word o = Wd(0x10);
    want.insert(want.end(), o.begin(), o.end());
  }
  put_u32(want, 0);
  put_u32(want, 1);
  {
    const auto s = specie::tx::Serialize(tx);
    want.insert(want.end(), s.begin(), s.end());
  }

  BOOST_CHECK_MESSAGE(got == want, "producer body == emission ‖ coinbase_leaf ‖ n_tx ‖ [WireTx]");
  const auto tx_wire = specie::tx::Serialize(tx);
  BOOST_REQUIRE_GE(got.size(), tx_wire.size());
  BOOST_CHECK(std::equal(tx_wire.rbegin(), tx_wire.rend(), got.rbegin()));
}

BOOST_AUTO_TEST_CASE(empty_block_is_emission_zerocb_zerotx) {
  BlockBody bb;
  bb.coinbase.push_back(CoinbaseOutput{50000000, Wd(0x01)});
  const std::vector<uint8_t> got = SerializeProducerBody(bb);

  std::vector<uint8_t> want;
  put_u64(want, 50000000);
  want.push_back(1);
  put_u64(want, 50000000);
  {
    const Word o = Wd(0x01);
    want.insert(want.end(), o.begin(), o.end());
  }
  put_u32(want, 0);
  put_u32(want, 0);
  BOOST_CHECK(got == want);
}

BOOST_AUTO_TEST_CASE(producer_body_parser_enforces_emission_and_matured_bounds) {
  constexpr uint32_t CAP = uint32_t{1} << 30;
  const uint64_t A_MAX = specie::tx::A_MAX;
  BlockBody rt;
  auto with_cb = [](BlockBody& bb) { bb.coinbase.push_back(CoinbaseOutput{5000, Wd(0x10)}); };

  {
    BlockBody bb;
    bb.coinbase.push_back(CoinbaseOutput{A_MAX, Wd(0x10)});
    bb.coinbase.push_back(CoinbaseOutput{1, Wd(0x11)});
    BOOST_CHECK_MESSAGE(DeserializeProducerBody(SerializeProducerBody(bb), rt),
                        "producer body: emission == A_MAX+1 split across 2 outputs (<= MAXCB*A_MAX) parses");
  }
  {
    BlockBody bb;
    bb.coinbase.push_back(CoinbaseOutput{A_MAX, Wd(0x10)});
    bb.coinbase.push_back(CoinbaseOutput{A_MAX, Wd(0x11)});
    auto wire = SerializeProducerBody(bb);
    const uint64_t over = static_cast<uint64_t>(specie_core::MAXCB) * A_MAX + 1;
    for (int i = 0; i < 8; ++i)
      wire[i] = static_cast<uint8_t>((over >> (8 * i)) & 0xFF);
    BOOST_CHECK_MESSAGE(!DeserializeProducerBody(wire, rt),
                        "producer body: emission > MAXCB * A_MAX rejected at parse");
  }
  {
    BlockBody bb;
    with_cb(bb);
    bb.matured_slots = {0u, 0u, 0u};
    BOOST_CHECK_MESSAGE(!DeserializeProducerBody(SerializeProducerBody(bb), rt),
                        "producer body: n_matured > MAXCB rejected");
  }
  {
    BlockBody bb;
    with_cb(bb);
    bb.matured_slots = {CAP};
    BOOST_CHECK_MESSAGE(!DeserializeProducerBody(SerializeProducerBody(bb), rt),
                        "producer body: matured idx == CAPACITY rejected");
  }
  {
    BlockBody bb;
    bb.coinbase.push_back(CoinbaseOutput{A_MAX, Wd(0x10)});
    bb.matured_slots = {CAP - 1, CAP - 1};
    BOOST_CHECK_MESSAGE(DeserializeProducerBody(SerializeProducerBody(bb), rt),
                        "producer body: emission==A_MAX + MAXCB matured slots + idx==CAPACITY-1 all valid");
  }
}

// Emission is capped at MAXCB * A_MAX. With at most MAXCB outputs of at most A_MAX each, a body whose
// emission equals its coinbase sum cannot exceed the cap, so the count and amount caps shadow it.
BOOST_AUTO_TEST_CASE(producer_body_emission_cap_is_exact) {
  const uint64_t A_MAX = specie::tx::A_MAX;
  BOOST_REQUIRE_EQUAL(specie_core::MAXCB, 2u);
  BlockBody rt;
  {
    BlockBody bb;
    bb.coinbase = {CoinbaseOutput{A_MAX, Wd(0x10)}, CoinbaseOutput{A_MAX, Wd(0x11)}};
    BOOST_CHECK_MESSAGE(DeserializeProducerBody(SerializeProducerBody(bb), rt), "emission == MAXCB * A_MAX parses");
  }
  {
    BlockBody bb;
    bb.coinbase = {CoinbaseOutput{A_MAX, Wd(0x10)}, CoinbaseOutput{A_MAX - 1, Wd(0x11)}, CoinbaseOutput{1, Wd(0x12)}};
    BOOST_CHECK_MESSAGE(!DeserializeProducerBody(SerializeProducerBody(bb), rt),
                        "three outputs summing to MAXCB * A_MAX are rejected by the MAXCB count cap");
  }
}

// A coinbase output may carry A_MAX but not A_MAX + 1, and the output count is 1..MAXCB.
BOOST_AUTO_TEST_CASE(producer_body_coinbase_amount_and_count_caps_are_exact) {
  const uint64_t A_MAX = specie::tx::A_MAX;
  BlockBody rt;
  {
    BlockBody bb;
    bb.coinbase.push_back(CoinbaseOutput{A_MAX + 1, Wd(0x10)});
    BOOST_CHECK_MESSAGE(!DeserializeProducerBody(SerializeProducerBody(bb), rt),
                        "a single A_MAX + 1 output (emission still under the cap) is rejected");
  }
  const size_t max_out = static_cast<size_t>(specie_core::MAXCB);
  BOOST_REQUIRE_EQUAL(max_out, 2u);
  {
    BlockBody bb;
    for (size_t i = 0; i < max_out; ++i)
      bb.coinbase.push_back(CoinbaseOutput{1000, Wd(static_cast<uint8_t>(0x10 + i))});
    BOOST_CHECK_MESSAGE(DeserializeProducerBody(SerializeProducerBody(bb), rt), "MAXCB coinbase outputs parse");
    BOOST_CHECK_EQUAL(rt.coinbase.size(), max_out);
    bb.coinbase.push_back(CoinbaseOutput{1000, Wd(0x70)});
    BOOST_CHECK_MESSAGE(!DeserializeProducerBody(SerializeProducerBody(bb), rt),
                        "MAXCB + 1 coinbase outputs are rejected");
  }
  {
    BlockBody bb;
    BOOST_CHECK_MESSAGE(!DeserializeProducerBody(SerializeProducerBody(bb), rt), "zero coinbase outputs are rejected");
  }
}

// n_tx is capped at 0xFFFF. A 19-byte tx with no inputs or outputs parses, so a body of 0xFFFF such txs
// is accepted and one of 0x10000 is refused by the count cap alone (about 1.2 MiB of input).
BOOST_AUTO_TEST_CASE(producer_body_tx_count_cap_is_exact) {
  SpecieTransaction empty_tx;
  empty_tx.version = 1;
  const auto tx_bytes = specie::tx::Serialize(empty_tx);
  BOOST_REQUIRE_EQUAL(tx_bytes.size(), 19u);

  BlockBody bb;
  bb.coinbase.push_back(CoinbaseOutput{5000, Wd(0x10)});
  const auto head = SerializeProducerBody(bb);
  auto body_with = [&](uint32_t n) {
    std::vector<uint8_t> b(head.begin(), head.end() - 4);
    put_u32(b, n);
    b.reserve(b.size() + size_t{n} * tx_bytes.size());
    for (uint32_t i = 0; i < n; ++i)
      b.insert(b.end(), tx_bytes.begin(), tx_bytes.end());
    return b;
  };
  BlockBody rt;
  BOOST_REQUIRE_MESSAGE(DeserializeProducerBody(body_with(1), rt), "control: one empty tx parses");
  BOOST_REQUIRE_EQUAL(rt.txs.size(), 1u);
  BOOST_CHECK_MESSAGE(DeserializeProducerBody(body_with(0xFFFF), rt), "n_tx == 0xFFFF parses");
  BOOST_CHECK_EQUAL(rt.txs.size(), 0xFFFFu);
  BOOST_CHECK_MESSAGE(!DeserializeProducerBody(body_with(0x10000), rt), "n_tx == 0x10000 is rejected");
}

BOOST_AUTO_TEST_CASE(release_witness_is_five_param_words) {
  static_assert(specie::tx::pw::COUNT == 5, "a release witness carries five param Words (240 B)");

  BlockBody bb;
  bb.coinbase.push_back(CoinbaseOutput{5000, Wd(0x10)});
  specie::tx::BlockRelease r{};
  r.chain_id = Wd(0x70);
  r.gross = 40000;
  r.dest = Wd(0x30);
  r.nf = Wd(0x40);
  bb.releases.push_back(r);
  specie::tx::ReleaseWitness w;
  w.proof = std::vector<uint8_t>(128, 0xAB);
  w.vk = std::vector<uint8_t>(64, 0xCD);
  for (size_t i = 0; i < specie::tx::pw::COUNT; ++i)
    w.params[i] = Wd(static_cast<uint8_t>(0x51 + i));
  bb.witnesses.push_back(w);

  const std::vector<uint8_t> body5 = SerializeProducerBody(bb);
  BlockBody rt;
  BOOST_REQUIRE_MESSAGE(DeserializeProducerBody(body5, rt), "the 240-byte (5-Word) release body parses");
  BOOST_REQUIRE_EQUAL(rt.witnesses.size(), 1u);
  BOOST_CHECK_MESSAGE(rt.witnesses[0].params.size() == specie::tx::pw::COUNT,
                      "the parsed witness carries exactly five param Words");

  std::vector<uint8_t> body7 = body5;
  for (int k = 0; k < 2; ++k) {
    const Word extra = Wd(static_cast<uint8_t>(0x60 + k));
    body7.insert(body7.end(), extra.begin(), extra.end());
  }
  BOOST_CHECK_EQUAL(body7.size(), body5.size() + 2u * 48u);
  BlockBody rej;
  BOOST_CHECK_MESSAGE(!DeserializeProducerBody(body7, rej),
                      "the retired 336-byte (7-Word) param section is rejected (two extra Words = 96 trailing bytes)");
}

BOOST_AUTO_TEST_SUITE_END()
