// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests how the two block-body codecs relate: relay/storage and producer/fold.
// The relay codec (tx::SerializeBlockBody) is used for gossip and disk and may evolve freely.
// The producer codec (node::SerializeProducerBody) is parsed in-circuit, so its layout is frozen.
// Checks: (A) every body decodes to the same logical BlockBody under both codecs,
// (B) release and witness sections are byte-identical in both framings (def:relayedextra),
// (C) each parser rejects the other's bytes, so the mapping is not a byte collision.

#include <node/producer_body.hpp>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <vector>

using specie::tx::BlockBody;
using specie::tx::BlockRelease;
using specie::tx::CoinbaseOutput;
using specie::tx::ReleaseWitness;
using specie::tx::SpecieTransaction;
using specie::tx::Word;
using specie::node::SerializeProducerBody;
using specie::node::DeserializeProducerBody;

namespace {

Word Wd(uint8_t base) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(base + i);
  return w;
}

SpecieTransaction OneInOneOut(uint8_t base) {
  SpecieTransaction tx;
  tx.fee_max = 7;
  tx.expiry_height = 1000;
  specie::tx::TxInput in;
  in.amount = 1000;
  in.owner = Wd(base);
  in.salt = Wd(base + 1);
  in.sig = std::vector<uint8_t>(6404, 0xAB);
  in.index = 2;
  tx.inputs.push_back(in);
  specie::tx::TxOutput out;
  out.amount = 993;
  out.owner = Wd(base + 2);
  out.salt = Wd(base + 3);
  out.index = 3;
  tx.outputs.push_back(out);
  return tx;
}

bool LogicallyEqual(const BlockBody& a, const BlockBody& b) {
  if (a.coinbase.size() != b.coinbase.size())
    return false;
  for (size_t i = 0; i < a.coinbase.size(); ++i)
    if (a.coinbase[i].amount != b.coinbase[i].amount || a.coinbase[i].owner != b.coinbase[i].owner)
      return false;
  if (a.matured_slots != b.matured_slots)
    return false;
  if (a.txs.size() != b.txs.size())
    return false;
  for (size_t i = 0; i < a.txs.size(); ++i)
    if (specie::tx::Serialize(a.txs[i]) != specie::tx::Serialize(b.txs[i]))
      return false;
  if (a.releases.size() != b.releases.size())
    return false;
  for (size_t i = 0; i < a.releases.size(); ++i) {
    const auto& x = a.releases[i];
    const auto& y = b.releases[i];
    if (x.chain_id != y.chain_id || x.gross != y.gross || x.dest != y.dest || x.nf != y.nf || x.index != y.index)
      return false;
  }
  if (a.witnesses.size() != b.witnesses.size())
    return false;
  for (size_t i = 0; i < a.witnesses.size(); ++i) {
    const auto& x = a.witnesses[i];
    const auto& y = b.witnesses[i];
    if (x.b_cnt != y.b_cnt || x.proof != y.proof || x.vk != y.vk || x.params != y.params)
      return false;
  }
  return true;
}

std::vector<BlockBody> Bodies() {
  std::vector<BlockBody> v;

  {
    BlockBody bb;
    bb.coinbase.push_back({5000, Wd(0x10)});
    v.push_back(bb);
  }

  {
    BlockBody bb;
    bb.coinbase.push_back({5000, Wd(0x10)});
    bb.txs.push_back(OneInOneOut(0x20));
    bb.txs.push_back(OneInOneOut(0x40));
    v.push_back(bb);
  }

  {
    BlockBody bb;
    bb.coinbase.push_back({5000, Wd(0x10)});
    bb.matured_slots = {3, 7};
    bb.txs.push_back(OneInOneOut(0x20));
    v.push_back(bb);
  }

  {
    BlockBody bb;
    bb.coinbase.push_back({5000, Wd(0x10)});
    BlockRelease rel{};
    rel.chain_id = Wd(0x60);
    rel.gross = 40000;
    rel.dest = Wd(0x70);
    rel.nf = Wd(0x80);
    rel.index = 11;
    bb.releases.push_back(rel);
    bb.witnesses.push_back(ReleaseWitness{});
    v.push_back(bb);
  }

  {
    BlockBody bb;
    bb.coinbase.push_back({4000, Wd(0x10)});
    bb.coinbase.push_back({1000, Wd(0x14)});
    bb.matured_slots = {5};
    bb.txs.push_back(OneInOneOut(0x20));
    for (uint8_t i = 0; i < 3; ++i) {
      BlockRelease rel{};
      rel.chain_id = Wd(0x60);
      rel.gross = 40000 + i;
      rel.dest = Wd(static_cast<uint8_t>(0x70 + i));
      rel.nf = Wd(static_cast<uint8_t>(0x80 + i));
      rel.index = 20u + i;
      bb.releases.push_back(rel);
    }
    for (uint32_t j = 0; j < 2; ++j) {
      ReleaseWitness w;
      w.b_cnt = j == 0 ? 2 : 1;
      w.proof = std::vector<uint8_t>(17 + j, static_cast<uint8_t>(0xA0 + j));
      w.vk = std::vector<uint8_t>(9 + j, static_cast<uint8_t>(0xC0 + j));
      for (size_t k = 0; k < specie::tx::pw::COUNT; ++k)
        w.params[k] = Wd(static_cast<uint8_t>(0x51 + 12 * j + k));
      bb.witnesses.push_back(w);
    }
    v.push_back(bb);
  }

  return v;
}

}

BOOST_AUTO_TEST_SUITE(producer_relay_body_equivalence)

// spec: def:relayedextra
BOOST_AUTO_TEST_CASE(both_codecs_decode_to_the_same_logical_body) {
  for (const BlockBody& bb : Bodies()) {
    const std::vector<uint8_t> relay = specie::tx::SerializeBlockBody(bb);
    const std::vector<uint8_t> prod = SerializeProducerBody(bb);

    BlockBody from_relay, from_prod;
    BOOST_REQUIRE(specie::tx::DeserializeBlockBody(relay, from_relay));
    BOOST_REQUIRE(DeserializeProducerBody(prod, from_prod));

    BOOST_CHECK(LogicallyEqual(from_relay, bb));
    BOOST_CHECK(LogicallyEqual(from_prod, bb));
    BOOST_CHECK(LogicallyEqual(from_relay, from_prod));

    std::vector<uint8_t> shared;
    specie::tx::AppendBridgeInSections(shared, bb);
    if (!shared.empty()) {
      BOOST_REQUIRE_GE(relay.size(), shared.size());
      BOOST_REQUIRE_GE(prod.size(), shared.size());
      BOOST_CHECK_MESSAGE(std::equal(shared.rbegin(), shared.rend(), relay.rbegin()),
                          "relay body must end with the canonical bridge-in bytes");
      BOOST_CHECK_MESSAGE(std::equal(shared.rbegin(), shared.rend(), prod.rbegin()),
                          "producer body must end with the SAME canonical bridge-in bytes");
    }
  }
}

BOOST_AUTO_TEST_CASE(the_two_framings_are_distinct_and_each_rejects_the_other) {
  for (const BlockBody& bb : Bodies()) {
    const std::vector<uint8_t> relay = specie::tx::SerializeBlockBody(bb);
    const std::vector<uint8_t> prod = SerializeProducerBody(bb);

    BOOST_CHECK_MESSAGE(relay != prod, "the two framings must not coincide byte-for-byte");

    BlockBody scratch;
    BOOST_CHECK_MESSAGE(!DeserializeProducerBody(relay, scratch),
                        "the producer parser must reject a relay-framed body");
    BOOST_CHECK_MESSAGE(!specie::tx::DeserializeBlockBody(prod, scratch),
                        "the relay parser must reject a producer-framed body");
  }
}

BOOST_AUTO_TEST_CASE(both_codecs_reject_over_maxcb_and_zero_output_bridge_txs) {
  auto both_reject = [](const BlockBody& bb, const char* label) {
    BlockBody out;
    BOOST_CHECK_MESSAGE(!specie::tx::DeserializeBlockBody(specie::tx::SerializeBlockBody(bb), out),
                        label << ": relay codec must reject");
    BOOST_CHECK_MESSAGE(!DeserializeProducerBody(SerializeProducerBody(bb), out),
                        label << ": producer codec must reject");
  };

  {
    BlockBody bb;
    bb.coinbase.push_back({1000, Wd(0x10)});
    bb.coinbase.push_back({1000, Wd(0x20)});
    bb.coinbase.push_back({1000, Wd(0x30)});
    both_reject(bb, "n_cb == 3 (> MAXCB)");
  }
  {
    BlockBody bb;
    bb.coinbase.push_back({5000, Wd(0x10)});
    SpecieTransaction v2 = OneInOneOut(0x20);
    v2.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    v2.chain_id = Wd(0x33);
    v2.a_lock = 21000;
    v2.mint_selector = 1;
    v2.dest = Wd(0x90);
    v2.nonce = Wd(0x91);
    v2.outputs.clear();
    bb.txs.push_back(v2);
    both_reject(bb, "v2 BRIDGE_LOCK with n_out == 0");
  }
  {
    BlockBody bb;
    bb.coinbase.push_back({5000, Wd(0x10)});
    SpecieTransaction v3 = OneInOneOut(0x40);
    v3.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    v3.reg_params.burn_contract = Wd(0x83);
    v3.reg_params.anchor_genesis = Wd(0x84);
    v3.reg_params.recovery_rule = Wd(0x85);
    v3.reg_params.release_vk_commit = Wd(0x86);
    v3.reg_params.envelope_version = 1;
    v3.outputs.clear();
    bb.txs.push_back(v3);
    both_reject(bb, "v3 BRIDGE_REGISTER with n_out == 0");
  }
}

BOOST_AUTO_TEST_SUITE_END()
