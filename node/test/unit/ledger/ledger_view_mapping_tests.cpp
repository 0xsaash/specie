// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the typed mapping from the node's block body to the validator's block view.
// BuildLedgerBlockView is the single field list between the node and the vendored validator, so a
// field cannot drift between a write side and a read side. The tests check that the mapping copies
// every field and that fields reach the validator:
//   view_carries_every_field: every view field equals its source in a field-exhaustive block body.
//   expiry_field_is_load_bearing: a non-expired block connects (including expiry == height) and its
//     expired twins (expiry below height, expiry 0) are rejected ExpiredTx (ordinal 24).
//   view_maps_every_element_of_a_multi_element_body: every coinbase, tx, input and output is mapped,
//     coinbase j gets CoinbaseSalt(H, j), and a v3 tx carries the chain id derived from reg_params.
//   version_survives_the_view_to_core_conversion: a version 4 tx is rejected UnsupportedTxVersion
//     (ordinal 23), which only happens if the version survives the view-to-core copy.

#include <chainstate/block_commit.hpp>
#include <ledger/ledger_abi.h>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <cstring>
#include <set>
#include <utility>
#include <vector>

namespace tx = specie::tx;
using specie::tx::Word;
using specie::tx::Commitment;
using specie::tx::CoinbaseSalt;
using specie::tx::Emission;

namespace {

Word Pat(uint8_t base) {
  Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(base + i);
  return w;
}
bool Eq48(const uint8_t* a, const Word& b) {
  return std::memcmp(a, b.data(), 48) == 0;
}

tx::BlockBody FieldExhaustiveFixture() {
  tx::BlockBody bb;
  bb.coinbase.push_back(tx::CoinbaseOutput{0x1111'0001ull, Pat(0x20)});
  tx::SpecieTransaction t;
  t.version = 2;
  t.fee_max = 0x2222'0002ull;
  t.expiry_height = 0x3333'0003ull;
  t.chain_id = Pat(0x40);
  t.a_lock = 0x5555'0005ull;
  t.mint_selector = 0x6666'0006u;
  t.dest = Pat(0x70);
  t.nonce = Pat(0x80);
  tx::TxInput in;
  in.amount = 0x9999'0009ull;
  in.owner = Pat(0xA0);
  in.salt = Pat(0xB0);
  in.index = 0x0000'CCCCu;
  tx::TxOutput out;
  out.amount = 0xDDDD'000Dull;
  out.owner = Pat(0xE0);
  out.salt = Pat(0xF0);
  out.index = 0x0000'1234u;
  t.inputs.push_back(in);
  t.outputs.push_back(out);
  bb.txs.push_back(t);
  return bb;
}

std::set<Word> g_live;
int32_t LiveFn(const uint8_t* c, void*) {
  Word w{};
  for (int i = 0; i < 48; ++i)
    w[i] = c[i];
  return g_live.count(w) ? 1 : 0;
}

}

BOOST_AUTO_TEST_SUITE(ledger_view_mapping)

BOOST_AUTO_TEST_CASE(view_carries_every_field) {
  const uint64_t H = 7;
  const tx::BlockBody bb = FieldExhaustiveFixture();
  specie::chainstate::LedgerBlockView lv;
  specie::chainstate::BuildLedgerBlockView(bb, H, lv);
  const SpecieBlockView v = lv.view();

  BOOST_REQUIRE_EQUAL(v.n_coinbase, 1u);
  BOOST_REQUIRE_EQUAL(v.n_txs, 1u);
  const SpecieOutputView& cb = v.coinbase[0];
  BOOST_CHECK_EQUAL(cb.amount, bb.coinbase[0].amount);
  BOOST_CHECK_MESSAGE(Eq48(cb.owner, bb.coinbase[0].owner), "coinbase owner carried");
  BOOST_CHECK_MESSAGE(Eq48(cb.salt, CoinbaseSalt(H, 0)), "coinbase salt is the DERIVED CoinbaseSalt(H,0)");
  BOOST_CHECK_EQUAL(cb.index, 0u);

  const SpecieTxView& t = v.txs[0];
  const tx::SpecieTransaction& s = bb.txs[0];
  BOOST_CHECK_EQUAL(t.version, static_cast<uint32_t>(s.version));
  BOOST_CHECK_EQUAL(t.fee_max, s.fee_max);
  BOOST_CHECK_EQUAL(t.expiry_height, s.expiry_height);
  BOOST_CHECK_MESSAGE(Eq48(t.chain_id, s.chain_id), "tx chain_id carried");
  BOOST_CHECK_EQUAL(t.a_lock, s.a_lock);
  BOOST_CHECK_EQUAL(t.mint_selector, s.mint_selector);
  BOOST_CHECK_MESSAGE(Eq48(t.dest, s.dest), "tx dest carried");
  BOOST_CHECK_MESSAGE(Eq48(t.nonce, s.nonce), "tx nonce carried");
  BOOST_REQUIRE_EQUAL(t.n_in, 1u);
  BOOST_REQUIRE_EQUAL(t.n_out, 1u);

  const SpecieOutputView& in = t.inputs[0];
  BOOST_CHECK_EQUAL(in.amount, s.inputs[0].amount);
  BOOST_CHECK_MESSAGE(Eq48(in.owner, s.inputs[0].owner), "input owner carried");
  BOOST_CHECK_MESSAGE(Eq48(in.salt, s.inputs[0].salt), "input salt carried");
  BOOST_CHECK_EQUAL(in.index, s.inputs[0].index);

  const SpecieOutputView& out = t.outputs[0];
  BOOST_CHECK_EQUAL(out.amount, s.outputs[0].amount);
  BOOST_CHECK_MESSAGE(Eq48(out.owner, s.outputs[0].owner), "output owner carried");
  BOOST_CHECK_MESSAGE(Eq48(out.salt, s.outputs[0].salt), "output salt carried");
  BOOST_CHECK_EQUAL(out.index, s.outputs[0].index);
}

BOOST_AUTO_TEST_CASE(expiry_field_is_load_bearing) {
  const uint64_t H = 5, BASE_FEE = 2;
  const Word owner = Pat(0xA0);
  const uint64_t IN_AMT = 100000;
  const uint64_t REALIZED = specie_realized_fee(BASE_FEE, 1, 1, 2);
  const uint64_t SEC = specie_sec_fee(H, IN_AMT);

  Word in_c{};
  BOOST_REQUIRE_MESSAGE(Commitment(IN_AMT, owner, Pat(0x11), in_c), "input commitment");
  g_live.clear();
  g_live.insert(in_c);

  auto gate = [&](uint64_t expiry) {
    tx::BlockBody bb;
    bb.coinbase.push_back(tx::CoinbaseOutput{Emission(H) + SEC, owner});
    tx::SpecieTransaction t;
    t.version = 1;
    t.fee_max = 1000;
    t.expiry_height = expiry;
    tx::TxInput in;
    in.amount = IN_AMT;
    in.owner = owner;
    in.salt = Pat(0x11);
    in.index = 0;
    tx::TxOutput o1;
    o1.amount = 40000;
    o1.owner = Pat(0xC0);
    o1.salt = Pat(0xC1);
    o1.index = 0;
    tx::TxOutput o2;
    o2.amount = IN_AMT - 40000 - REALIZED - SEC;
    o2.owner = owner;
    o2.salt = Pat(0xC2);
    o2.index = 0;
    t.inputs.push_back(in);
    t.outputs.push_back(o1);
    t.outputs.push_back(o2);
    bb.txs.push_back(std::move(t));
    specie::chainstate::LedgerBlockView lv;
    specie::chainstate::BuildLedgerBlockView(bb, H, lv);
    const SpecieBlockView v = lv.view();
    int32_t sub = 0;
    const int32_t r = specie_ledger_check_block_view(&v, H, BASE_FEE, &LiveFn, nullptr, &sub, nullptr, 0);
    return std::pair<int32_t, int32_t>{r, sub};
  };

  {
    const auto pr = gate(H + 100);
    BOOST_CHECK_MESSAGE(pr.first == 0,
                        "non-expired block connects through the view mapping — r=" << pr.first << " sub=" << pr.second);
  }
  {
    const auto pr = gate(H);
    BOOST_CHECK_MESSAGE(pr.first == 0,
                        "expiry_height == height is still valid (expired only when height > expiry) — r="
                            << pr.first << " sub=" << pr.second);
  }
  {
    const auto pr = gate(H - 1);
    BOOST_CHECK_MESSAGE(pr.first == 5 && pr.second == 24,
                        "expired tx rejects ExpiredTx (ord 24) through the view mapping — r=" << pr.first
                                                                                              << " sub=" << pr.second);
  }
  {
    const auto pr = gate(0);
    BOOST_CHECK_MESSAGE(pr.first == 5 && pr.second == 24,
                        "expiry_height 0 rejects ExpiredTx (ord 24) — r=" << pr.first << " sub=" << pr.second);
  }
}

// Every coinbase output, tx, input and output is mapped, not only the first; coinbase j gets
// CoinbaseSalt(H, j); a register tx (v3) carries the chain id derived from reg_params.
BOOST_AUTO_TEST_CASE(view_maps_every_element_of_a_multi_element_body) {
  const uint64_t H = 9;
  tx::BlockBody bb;
  bb.coinbase.push_back(tx::CoinbaseOutput{111, Pat(0x01)});
  bb.coinbase.push_back(tx::CoinbaseOutput{222, Pat(0x02)});
  bb.coinbase.push_back(tx::CoinbaseOutput{333, Pat(0x03)});
  for (int t = 0; t < 2; ++t) {
    tx::SpecieTransaction s;
    s.version = 1;
    s.fee_max = 1000u + t;
    s.expiry_height = 500u + t;
    for (int k = 0; k < 2; ++k) {
      tx::TxInput in;
      in.amount = 10000u + 100u * t + k;
      in.owner = Pat(static_cast<uint8_t>(0x10 + 4 * t + k));
      in.salt = Pat(static_cast<uint8_t>(0x30 + 4 * t + k));
      in.index = 70u + 10u * t + k;
      s.inputs.push_back(in);
      tx::TxOutput out;
      out.amount = 20000u + 100u * t + k;
      out.owner = Pat(static_cast<uint8_t>(0x50 + 4 * t + k));
      out.salt = Pat(static_cast<uint8_t>(0x70 + 4 * t + k));
      out.index = 90u + 10u * t + k;
      s.outputs.push_back(out);
    }
    bb.txs.push_back(s);
  }
  tx::SpecieTransaction reg;
  reg.version = 3;
  reg.chain_id = Pat(0x99);
  reg.reg_params.burn_contract = Pat(0xA1);
  reg.reg_params.anchor_genesis = Pat(0xA2);
  reg.reg_params.recovery_rule = Pat(0xA3);
  reg.reg_params.release_vk_commit = Pat(0xA4);
  reg.reg_params.envelope_version = 1;
  reg.reg_params.staleness_window = 7;
  bb.txs.push_back(reg);

  specie::chainstate::LedgerBlockView lv;
  specie::chainstate::BuildLedgerBlockView(bb, H, lv);
  const SpecieBlockView v = lv.view();

  BOOST_REQUIRE_EQUAL(v.n_coinbase, 3u);
  for (uint32_t j = 0; j < 3; ++j) {
    BOOST_CHECK_EQUAL(v.coinbase[j].amount, bb.coinbase[j].amount);
    BOOST_CHECK_MESSAGE(Eq48(v.coinbase[j].owner, bb.coinbase[j].owner), "coinbase " << j << " owner");
    BOOST_CHECK_MESSAGE(Eq48(v.coinbase[j].salt, CoinbaseSalt(H, j)),
                        "coinbase " << j << " salt is CoinbaseSalt(H, j)");
  }
  BOOST_CHECK_MESSAGE(!Eq48(v.coinbase[1].salt, CoinbaseSalt(H, 0)), "coinbase salts differ per output index");

  BOOST_REQUIRE_EQUAL(v.n_txs, 3u);
  for (size_t t = 0; t < 2; ++t) {
    const SpecieTxView& tv = v.txs[t];
    const tx::SpecieTransaction& s = bb.txs[t];
    BOOST_CHECK_EQUAL(tv.fee_max, s.fee_max);
    BOOST_CHECK_EQUAL(tv.expiry_height, s.expiry_height);
    BOOST_REQUIRE_EQUAL(tv.n_in, 2u);
    BOOST_REQUIRE_EQUAL(tv.n_out, 2u);
    for (size_t k = 0; k < 2; ++k) {
      BOOST_CHECK_EQUAL(tv.inputs[k].amount, s.inputs[k].amount);
      BOOST_CHECK_EQUAL(tv.inputs[k].index, s.inputs[k].index);
      BOOST_CHECK_MESSAGE(Eq48(tv.inputs[k].owner, s.inputs[k].owner), "tx " << t << " input " << k << " owner");
      BOOST_CHECK_MESSAGE(Eq48(tv.inputs[k].salt, s.inputs[k].salt), "tx " << t << " input " << k << " salt");
      BOOST_CHECK_EQUAL(tv.outputs[k].amount, s.outputs[k].amount);
      BOOST_CHECK_EQUAL(tv.outputs[k].index, s.outputs[k].index);
      BOOST_CHECK_MESSAGE(Eq48(tv.outputs[k].owner, s.outputs[k].owner), "tx " << t << " output " << k << " owner");
      BOOST_CHECK_MESSAGE(Eq48(tv.outputs[k].salt, s.outputs[k].salt), "tx " << t << " output " << k << " salt");
    }
  }
  const SpecieTxView& rv = v.txs[2];
  BOOST_CHECK_EQUAL(rv.version, 3u);
  BOOST_CHECK_MESSAGE(Eq48(rv.chain_id, tx::RegParamsChainId(reg.reg_params)),
                      "a v3 view carries RegParamsChainId(reg_params)");
  BOOST_CHECK_MESSAGE(!Eq48(rv.chain_id, reg.chain_id), "a v3 view does not carry the raw chain_id field");
}

BOOST_AUTO_TEST_CASE(version_survives_the_view_to_core_conversion) {
  const uint64_t H = 5, BASE_FEE = 2;
  const Word owner = Pat(0xA0);
  Word in_c{};
  BOOST_REQUIRE(Commitment(100000, owner, Pat(0x11), in_c));
  g_live.clear();
  g_live.insert(in_c);

  tx::BlockBody bb;
  bb.coinbase.push_back(tx::CoinbaseOutput{Emission(H), owner});
  tx::SpecieTransaction t;
  t.version = 4;
  t.fee_max = 1000;
  t.expiry_height = H + 100;
  tx::TxInput in;
  in.amount = 100000;
  in.owner = owner;
  in.salt = Pat(0x11);
  in.index = 0;
  tx::TxOutput o;
  o.amount = 90000;
  o.owner = owner;
  o.salt = Pat(0xC2);
  o.index = 0;
  t.inputs.push_back(in);
  t.outputs.push_back(o);
  bb.txs.push_back(std::move(t));

  specie::chainstate::LedgerBlockView lv;
  specie::chainstate::BuildLedgerBlockView(bb, H, lv);
  const SpecieBlockView v = lv.view();
  int32_t sub = 0;
  const int32_t r = specie_ledger_check_block_view(&v, H, BASE_FEE, &LiveFn, nullptr, &sub, nullptr, 0);
  BOOST_CHECK_MESSAGE(
      r != 0 && sub == 23,
      "a v4 tx must reject UnsupportedTxVersion (ord 23) through the view entry — proves `version` survives "
      "the view->core copy; got r="
          << r << " sub=" << sub);
}

BOOST_AUTO_TEST_SUITE_END()
