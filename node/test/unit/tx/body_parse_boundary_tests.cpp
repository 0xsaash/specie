// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the relayed block-body parser (DeserializeBlockBody) and the in-memory Txid guards,
// at structural boundaries. Each malformed input reaches exactly its intended check, and each
// negative is paired with a boundary-positive control so a rejection cannot come from an
// unrelated cause.
// Covered: a mandatory coinbase, coinbase output count limits, coinbase amount above A_MAX,
// a non-canonical coinbase owner, and the Txid guards on input/output counts, fee_max,
// expiry_height, a_lock and the network id, a fully backed coinbase over MAX_OUTPUTS, and the
// transaction count cap with every record present.

#include <tx/transaction.hpp>
#include <consensus/consensus_constants.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <vector>

using namespace specie::tx;

namespace {

Word Wc(uint8_t seed) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

Word Wnoncanonical() {
  Word w = Wc(0x11);
  w[0] = w[1] = w[2] = w[3] = 0xFF;
  return w;
}

BlockBody OneCoinbase(uint64_t amount, const Word& owner) {
  BlockBody bb;
  bb.coinbase.push_back({amount, owner});
  return bb;
}

SpecieTransaction MakeValidTx() {
  SpecieTransaction tx;
  tx.version = TX_VERSION;
  tx.fee_max = 10;
  tx.expiry_height = 100;
  tx.inputs.push_back({1000, Wc(0x11), Wc(0x21), {}, 0});
  tx.outputs.push_back({990, Wc(0x31), Wc(0x41), 0});
  return tx;
}

}

BOOST_AUTO_TEST_SUITE(body_parse_boundary)

BOOST_AUTO_TEST_CASE(coinbase_is_mandatory_and_leads_the_body) {
  auto bytes = SerializeBlockBody(OneCoinbase(5000, Wc(0x11)));
  {
    BlockBody ok;
    BOOST_REQUIRE_MESSAGE(DeserializeBlockBody(bytes, ok) && ok.coinbase.size() == 1,
                          "control: a body with a coinbase parses");
  }
  BOOST_CHECK_EQUAL(bytes[0], 1u);

  bytes[0] = 0x00;
  BlockBody rt;
  BOOST_CHECK_MESSAGE(!DeserializeBlockBody(bytes, rt),
                      "n_cb == 0 (coinbase-less / bodyless) must be refused — there is no bodyless encoding");
}

BOOST_AUTO_TEST_CASE(coinbase_output_count_bounds) {
  {
    BlockBody bb;
    for (int i = 0; i < specie::consensus::MAX_OUTPUTS; ++i)
      bb.coinbase.push_back({1000, Wc(static_cast<uint8_t>(0x11 + i))});
    BlockBody rt;
    BOOST_CHECK_MESSAGE(DeserializeBlockBody(SerializeBlockBody(bb), rt), "cbn == MAX_OUTPUTS parses");
    BOOST_CHECK_EQUAL(rt.coinbase.size(), static_cast<size_t>(specie::consensus::MAX_OUTPUTS));
  }
  {
    auto bytes = SerializeBlockBody(OneCoinbase(5000, Wc(0x11)));
    bytes[0] = 0x00;
    BlockBody rt;
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(bytes, rt), "a coinbase with 0 outputs (cbn<1) is refused");
  }
  {
    auto bytes = SerializeBlockBody(OneCoinbase(5000, Wc(0x11)));
    bytes[0] = static_cast<uint8_t>(specie::consensus::MAX_OUTPUTS + 1);
    BlockBody rt;
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(bytes, rt), "cbn > MAX_OUTPUTS is refused at the count check");
  }
  {
    // The patched count above also runs out of bytes. A fully backed MAX_OUTPUTS+1 coinbase is
    // otherwise well formed, so only the count cap can reject it.
    BlockBody bb;
    for (int i = 0; i <= specie::consensus::MAX_OUTPUTS; ++i)
      bb.coinbase.push_back({1000, Wc(static_cast<uint8_t>(0x11 + i))});
    const auto bytes = SerializeBlockBody(bb);
    BOOST_REQUIRE_EQUAL(bytes[0], static_cast<uint8_t>(specie::consensus::MAX_OUTPUTS + 1));
    BlockBody rt;
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(bytes, rt), "a fully backed coinbase of MAX_OUTPUTS+1 is refused");
  }
}

BOOST_AUTO_TEST_CASE(tx_count_cap_with_fully_backed_records) {
  // 0xFFFF minimal transactions (version 1, no inputs or outputs, 19 bytes each) parse; one more
  // is refused by the count cap alone, since every record is present and well formed.
  SpecieTransaction tiny;
  tiny.version = TX_VERSION;
  const auto txb = Serialize(tiny);
  BOOST_REQUIRE_EQUAL(txb.size(), 19u);
  auto build = [&](uint32_t n) {
    auto bytes = SerializeBlockBody(OneCoinbase(5000, Wc(0x11)));
    const size_t cnt_off = bytes.size() - 4;
    for (int i = 0; i < 4; ++i)
      bytes[cnt_off + i] = static_cast<uint8_t>(n >> (8 * i));
    bytes.reserve(bytes.size() + static_cast<size_t>(n) * (4 + txb.size()));
    for (uint32_t i = 0; i < n; ++i) {
      for (int k = 0; k < 4; ++k)
        bytes.push_back(static_cast<uint8_t>(txb.size() >> (8 * k)));
      bytes.insert(bytes.end(), txb.begin(), txb.end());
    }
    return bytes;
  };
  BlockBody rt;
  BOOST_CHECK_MESSAGE(DeserializeBlockBody(build(0xFFFF), rt), "0xFFFF transactions parse");
  BOOST_CHECK_EQUAL(rt.txs.size(), 0xFFFFu);
  BOOST_CHECK_MESSAGE(!DeserializeBlockBody(build(0x10000), rt), "0x10000 fully backed transactions are refused");
}

BOOST_AUTO_TEST_CASE(coinbase_output_amount_and_owner_are_validated) {
  BlockBody rt;
  BOOST_CHECK_MESSAGE(DeserializeBlockBody(SerializeBlockBody(OneCoinbase(specie::consensus::A_MAX, Wc(0x11))), rt),
                      "coinbase amount == A_MAX parses");
  BOOST_CHECK_MESSAGE(
      !DeserializeBlockBody(SerializeBlockBody(OneCoinbase(specie::consensus::A_MAX + 1, Wc(0x11))), rt),
      "coinbase amount > A_MAX is refused");
  BOOST_CHECK_MESSAGE(DeserializeBlockBody(SerializeBlockBody(OneCoinbase(5000, Wc(0x11))), rt),
                      "canonical coinbase owner parses");
  BOOST_CHECK_MESSAGE(!DeserializeBlockBody(SerializeBlockBody(OneCoinbase(5000, Wnoncanonical())), rt),
                      "a non-canonical coinbase owner (limb >= FIELD_MODULUS) is refused");
}

BOOST_AUTO_TEST_CASE(txid_rejects_out_of_range_counts_and_amounts) {
  Word out{};
  BOOST_REQUIRE_MESSAGE(Txid(MakeValidTx(), 1u, 0, out), "control: a well-formed v1 tx has a Txid");

  {
    auto tx = MakeValidTx();
    tx.inputs.clear();
    for (int i = 0; i < specie::consensus::MAX_INPUTS; ++i)
      tx.inputs.push_back({1000, Wc(0x11), Wc(0x21), {}, 0});
    BOOST_CHECK_MESSAGE(Txid(tx, 1u, 0, out), "MAX_INPUTS inputs: Txid computes");
    tx.inputs.push_back({1000, Wc(0x11), Wc(0x21), {}, 0});
    BOOST_CHECK_MESSAGE(!Txid(tx, 1u, 0, out), "more than MAX_INPUTS inputs: Txid refuses");
  }
  {
    auto tx = MakeValidTx();
    tx.outputs.clear();
    for (int i = 0; i < specie::consensus::MAX_OUTPUTS; ++i)
      tx.outputs.push_back({990, Wc(0x31), Wc(0x41), 0});
    BOOST_CHECK_MESSAGE(Txid(tx, 1u, 0, out), "MAX_OUTPUTS outputs: Txid computes");
    tx.outputs.push_back({990, Wc(0x31), Wc(0x41), 0});
    BOOST_CHECK_MESSAGE(!Txid(tx, 1u, 0, out), "more than MAX_OUTPUTS outputs: Txid refuses");
  }
  {
    auto tx = MakeValidTx();
    tx.fee_max = specie::consensus::A_MAX;
    BOOST_CHECK_MESSAGE(Txid(tx, 1u, 0, out), "fee_max == A_MAX: Txid computes");
    tx.fee_max = specie::consensus::A_MAX + 1;
    BOOST_CHECK_MESSAGE(!Txid(tx, 1u, 0, out), "fee_max > A_MAX: Txid refuses (would alias the digest)");
  }
  {
    auto tx = MakeValidTx();
    tx.expiry_height = specie::consensus::A_MAX;
    BOOST_CHECK_MESSAGE(Txid(tx, 1u, 0, out), "expiry_height == A_MAX: Txid computes");
    tx.expiry_height = specie::consensus::A_MAX + 1;
    BOOST_CHECK_MESSAGE(!Txid(tx, 1u, 0, out), "expiry_height > A_MAX: Txid refuses");
  }
  {
    for (uint32_t net : {1u, 2u, 3u})
      BOOST_CHECK_MESSAGE(Txid(MakeValidTx(), net, 0, out), "network id " << net << " is known: Txid computes");
    for (uint32_t net : {0u, 4u, 0xFFFFFFFFu})
      BOOST_CHECK_MESSAGE(!Txid(MakeValidTx(), net, 0, out), "unknown network id " << net << ": Txid refuses");
  }
  {
    auto tx = MakeValidTx();
    tx.a_lock = specie::consensus::A_MAX;
    BOOST_CHECK_MESSAGE(Txid(tx, 1u, 0, out), "a_lock == A_MAX: Txid computes");
    tx.a_lock = specie::consensus::A_MAX + 1;
    BOOST_CHECK_MESSAGE(!Txid(tx, 1u, 0, out), "a_lock > A_MAX: Txid refuses");
  }
}

BOOST_AUTO_TEST_SUITE_END()
