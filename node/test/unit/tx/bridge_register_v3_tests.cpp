// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the tx v3 (BRIDGE_REGISTER) wire codec, chain_id derivation and digest, checked against
// conformance/tx_kats.json::bridge_register_1in1out and registry_kats.json::chain_id_derivation.
// Registration (op-5) is applied at connect: v3 is parseable, admitted to the mempool, and
// value-validated by the ledger gate, and the cases below assert each of those steps.
// The txid is a pure function of the openings, fee_max, expiry and the derived chain_id, so
// reproducing the KAT txid checks the wire layout, the seven-word parameter fold and the v3
// digest shape together. Most cases rely on the single KAT registration, since the wallet and
// test framework have no builder that signs a new v3.
#include <tx/transaction.hpp>
#include <ledger/word_codec.h>
#include <consensus/consensus_constants.h>
#include <mempool/mempool.hpp>
#include <chainstate/block_commit.hpp>
#include <ledger/ledger_abi.h>
#include <consensus/ledger.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <set>
#include <vector>

using namespace specie::tx;

namespace {

std::vector<uint8_t> BytesFromHex(const std::string& s) {
  BOOST_REQUIRE(s.size() % 2 == 0);
  std::vector<uint8_t> b(s.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = static_cast<uint8_t>(std::strtoul(s.substr(i * 2, 2).c_str(), nullptr, 16));
  return b;
}

std::string TxidHex(const Word& w) {
  uint32_t limbs[12];
  specie::ledger::WordFromBytes(w.data(), limbs);
  char buf[9];
  std::string s;
  for (uint32_t l : limbs) {
    std::snprintf(buf, sizeof buf, "%08x", l);
    s += buf;
  }
  return s;
}

UniValue Load(const char* path) {
  std::ifstream f(path);
  BOOST_REQUIRE_MESSAGE(f.good(), std::string("cannot open ") + path);
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE(j.read(ss.str()));
  return j;
}

Word Pat(uint8_t base) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(base + i);
  return w;
}

std::set<Word> g_live;
int32_t LiveFn(const uint8_t* c, void*) {
  Word w{};
  for (int i = 0; i < 48; ++i)
    w[i] = c[i];
  return g_live.count(w) ? 1 : 0;
}

UniValue RegisterVector() {
  const UniValue j = Load("conformance/tx_kats.json");
  const UniValue& vs = j["vectors"];
  for (size_t i = 0; i < vs.size(); ++i)
    if (vs[i]["name"].get_str() == "bridge_register_1in1out")
      return vs[i];
  BOOST_FAIL("tx_kats has no bridge_register_1in1out vector");
  return UniValue{};
}

}

BOOST_AUTO_TEST_SUITE(bridge_register_v3)

BOOST_AUTO_TEST_CASE(v3_wire_round_trips_byte_identically) {
  const UniValue v = RegisterVector();
  const auto bytes = BytesFromHex(v["serialized_hex"].get_str());

  SpecieTransaction tx;
  BOOST_REQUIRE_MESSAGE(Deserialize(bytes, tx), "the v3 vector must deserialize");
  BOOST_CHECK_EQUAL(static_cast<int>(tx.version), 3);
  BOOST_CHECK_EQUAL(tx.inputs.size(), static_cast<size_t>(v["n_in"].getInt<int>()));
  BOOST_CHECK_EQUAL(tx.outputs.size(), static_cast<size_t>(v["n_out"].getInt<int>()));
  BOOST_CHECK_EQUAL(tx.fee_max, v["fee_max_units"].getInt<uint64_t>());
  BOOST_CHECK_EQUAL(tx.expiry_height, v["expiry_height"].getInt<uint64_t>());

  BOOST_CHECK_MESSAGE(Serialize(tx) == bytes,
                      "v3 must re-serialize byte-identically — the RegParams blob is fixed-width and fixed-order");
}

BOOST_AUTO_TEST_CASE(regparams_wire_is_200_bytes_over_four_words_plus_two_u32) {
  BOOST_CHECK_EQUAL(REGPARAMS_WIRE_BYTES, 4u * 48u + 2u * 4u);
  BOOST_CHECK_EQUAL(REGPARAMS_WIRE_BYTES, 200u);

  const UniValue v = RegisterVector();
  const auto bytes = BytesFromHex(v["serialized_hex"].get_str());
  SpecieTransaction tx;
  BOOST_REQUIRE(Deserialize(bytes, tx));

  SpecieTransaction as_v1 = tx;
  as_v1.version = TX_VERSION;
  BOOST_CHECK_EQUAL(Serialize(tx).size() - Serialize(as_v1).size(), REGPARAMS_WIRE_BYTES);
}

BOOST_AUTO_TEST_CASE(chain_id_derivation_matches_registry_kats) {
  const UniValue rk = Load("conformance/registry_kats.json");
  const UniValue& d = rk["chain_id_derivation"];
  const UniValue& pw = d["param_words"];
  BOOST_REQUIRE_EQUAL(pw.size(), 5u);

  auto word_at = [&](size_t i) {
    const std::string& h = pw[i].get_str();
    uint32_t limbs[12];
    for (int k = 0; k < 12; ++k)
      limbs[k] = static_cast<uint32_t>(std::strtoul(h.substr(k * 8, 8).c_str(), nullptr, 16));
    Word w{};
    specie::ledger::WordToBytes(limbs, w.data());
    return w;
  };
  SpecieTransaction::RegParams p;
  p.burn_contract = word_at(0);
  p.anchor_genesis = word_at(1);
  p.recovery_rule = word_at(2);
  p.release_vk_commit = word_at(3);
  {
    const Word cfg = word_at(4);
    uint32_t limbs[12];
    specie::ledger::WordFromBytes(cfg.data(), limbs);
    p.envelope_version = limbs[0];
    p.staleness_window = limbs[1];
  }

  BOOST_CHECK_MESSAGE(
      TxidHex(RegParamsChainId(p)) == d["chain_id"].get_str(),
      "chain_id must reproduce the conformance derivation — the fold order and the packed config word are "
      "both consensus, and a reorder would still yield a well-formed id");
}

BOOST_AUTO_TEST_CASE(v3_txid_matches_the_kat) {
  const UniValue v = RegisterVector();
  const auto bytes = BytesFromHex(v["serialized_hex"].get_str());
  SpecieTransaction tx;
  BOOST_REQUIRE(Deserialize(bytes, tx));

  Word id{};
  BOOST_REQUIRE(Txid(tx, 1u, 0, id));
  BOOST_CHECK_MESSAGE(
      TxidHex(id) == v["txid"].get_str(),
      "the v3 txid must match — it folds W0(version=3) ‖ C_in ‖ C_out ‖ chain_id, so a wrong version limb, "
      "a wrong param order, or a missing chain_id fold each give a different id");
}

BOOST_AUTO_TEST_CASE(the_digest_binds_the_registered_params) {
  const UniValue v = RegisterVector();
  SpecieTransaction tx;
  BOOST_REQUIRE(Deserialize(BytesFromHex(v["serialized_hex"].get_str()), tx));
  Word before{};
  BOOST_REQUIRE(Txid(tx, 1u, 0, before));

  SpecieTransaction other = tx;
  other.reg_params.burn_contract[0] ^= 0x01;
  Word after{};
  BOOST_REQUIRE(Txid(other, 1u, 0, after));
  BOOST_CHECK_MESSAGE(
      !(before == after),
      "perturbing a RegParams field must change the txid — otherwise the params are not signed and could "
      "be substituted after the fact");
}

BOOST_AUTO_TEST_CASE(the_digest_binds_every_registered_param_field) {
  const UniValue v = RegisterVector();
  SpecieTransaction tx;
  BOOST_REQUIRE(Deserialize(BytesFromHex(v["serialized_hex"].get_str()), tx));
  Word before{};
  BOOST_REQUIRE(Txid(tx, 1u, 0, before));

  for (int field = 0; field < 6; ++field) {
    SpecieTransaction other = tx;
    auto& p = other.reg_params;
    switch (field) {
    case 0:
      p.burn_contract[44] ^= 0x01;
      break;
    case 1:
      p.anchor_genesis[0] ^= 0x01;
      break;
    case 2:
      p.recovery_rule[0] ^= 0x01;
      break;
    case 3:
      p.release_vk_commit[0] ^= 0x01;
      break;
    case 4:
      p.envelope_version ^= 0x01;
      break;
    default:
      p.staleness_window ^= 0x01;
      break;
    }
    Word after{};
    BOOST_REQUIRE(Txid(other, 1u, 0, after));
    BOOST_CHECK_MESSAGE(!(before == after), "perturbing RegParams field " << field << " changes the txid");
  }
}

BOOST_AUTO_TEST_CASE(non_canonical_regparams_words_are_rejected_at_decode) {
  const UniValue v = RegisterVector();
  const auto bytes = BytesFromHex(v["serialized_hex"].get_str());
  SpecieTransaction tx;
  BOOST_REQUIRE(Deserialize(bytes, tx));
  // v3 header is 19 bytes; the four RegParams words follow at 19, 67, 115 and 163.
  for (size_t w = 0; w < 4; ++w) {
    for (size_t limb : {size_t{0}, size_t{11}}) {
      auto bad = bytes;
      const size_t at = 19 + w * 48 + limb * 4;
      bad[at] = bad[at + 1] = bad[at + 2] = bad[at + 3] = 0xFF;
      SpecieTransaction back;
      BOOST_CHECK_MESSAGE(!Deserialize(bad, back),
                          "RegParams word " << w << " limb " << limb << " with a non-canonical value is rejected");
    }
  }
  {
    auto m = tx;
    m.reg_params.envelope_version = FIELD_MODULUS - 1;
    SpecieTransaction back;
    BOOST_CHECK_MESSAGE(Deserialize(Serialize(m), back), "the max canonical envelope_version (p-1) still decodes");
    m.reg_params.envelope_version = FIELD_MODULUS;
    BOOST_CHECK_MESSAGE(!Deserialize(Serialize(m), back), "envelope_version == p is rejected");
  }
  {
    auto m = tx;
    m.reg_params.staleness_window = FIELD_MODULUS;
    SpecieTransaction back;
    BOOST_CHECK_MESSAGE(!Deserialize(Serialize(m), back), "staleness_window == p is rejected");
  }
}

BOOST_AUTO_TEST_CASE(v3_digest_is_domain_separated_from_v2) {
  const UniValue v = RegisterVector();
  SpecieTransaction tx;
  BOOST_REQUIRE(Deserialize(BytesFromHex(v["serialized_hex"].get_str()), tx));
  Word v3_id{};
  BOOST_REQUIRE(Txid(tx, 1u, 0, v3_id));

  SpecieTransaction as_v2 = tx;
  as_v2.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  Word v2_id{};
  BOOST_REQUIRE(Txid(as_v2, 1u, 0, v2_id));
  BOOST_CHECK_MESSAGE(!(v3_id == v2_id),
                      "the version limb in W0 domain-separates the digests — a registration and a lock over the same "
                      "openings must not share an id");
}

BOOST_AUTO_TEST_CASE(v3_is_admitted_to_the_mempool_now_that_op5_applies) {
  const UniValue v = RegisterVector();
  SpecieTransaction tx;
  BOOST_REQUIRE(Deserialize(BytesFromHex(v["serialized_hex"].get_str()), tx));

  specie::mempool::Mempool pool(1 << 20, [](const uint8_t*) { return 1; });
  const auto r = pool.Accept(tx);
  BOOST_CHECK_MESSAGE(
      r != specie::mempool::AcceptResult::REJECT_STRUCTURE,
      "a v3 BRIDGE_REGISTER must no longer be refused on its VERSION — op-5 application landed, so it is "
      "minable. (It may still be refused on its own merits: this asserts the version gate is gone, not "
      "that this particular KAT tx is economically valid.)");
}

BOOST_AUTO_TEST_CASE(ledger_gate_validates_v3_value_economics) {
  const uint64_t H = 5;
  const uint64_t REG_FEE = static_cast<uint64_t>(specie::consensus::REGISTRATION_FEE_UNITS);
  const Word owner = Pat(0xA0);

  TxInput in;
  in.amount = 1'100'000;
  in.owner = owner;
  in.salt = Pat(0x11);
  Word in_c{};
  BOOST_REQUIRE(Commitment(in.amount, in.owner, in.salt, in_c));
  g_live.clear();
  g_live.insert(in_c);

  const uint64_t realized = specie_realized_fee(2, 3, 1, 1);
  BOOST_REQUIRE_MESSAGE(realized >= 1,
                        "a v3 tx must carry a nonzero realized fee at base_fee 2, else this "
                        "case cannot distinguish a burn from a rounding artefact");
  const uint64_t sec = static_cast<uint64_t>(specie_sec_fee(H, in.amount));
  const uint64_t change = in.amount - REG_FEE - realized - sec;

  {
    BlockBody bb;
    bb.coinbase.push_back({Emission(H) + sec, owner});
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    t.fee_max = 4294967295ull;
    t.expiry_height = H + 100;
    t.inputs.push_back(in);
    t.outputs.push_back({change, owner, Pat(0x70)});
    bb.txs.push_back(t);
    int32_t sub = -1;
    specie::chainstate::LedgerBlockView lv;
    specie::chainstate::BuildLedgerBlockView(bb, H, lv);
    const SpecieBlockView sv = lv.view();
    const int32_t r = specie_ledger_check_block_view(&sv, H, 2, &LiveFn, nullptr, &sub, nullptr, 0);
    BOOST_CHECK_MESSAGE(r == 0,
                        "a v3 BRIDGE_REGISTER burning EXACTLY REGISTRATION_FEE must validate at "
                        "the current ledger (sub=" +
                            std::to_string(sub) + ")");
  }
  {
    BlockBody bb;
    bb.coinbase.push_back({Emission(H), owner});
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    t.fee_max = 4294967295ull;
    t.expiry_height = H + 100;
    t.inputs.push_back(in);
    t.outputs.push_back({change - 30'000, owner, Pat(0x70)});
    t.outputs.push_back({30'000, owner, Pat(0x71)});
    bb.txs.push_back(t);
    int32_t sub = -1;
    specie::chainstate::LedgerBlockView lv;
    specie::chainstate::BuildLedgerBlockView(bb, H, lv);
    const SpecieBlockView sv = lv.view();
    const int32_t r = specie_ledger_check_block_view(&sv, H, 2, &LiveFn, nullptr, &sub, nullptr, 0);
    BOOST_CHECK(r != 0);
    BOOST_CHECK_EQUAL(sub, static_cast<int32_t>(specie_core::Reject::BridgeRegisterInvalidOutputs));
  }
  for (int delta : {-1, +1}) {
    BlockBody bb;
    bb.coinbase.push_back({Emission(H), owner});
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    t.fee_max = 4294967295ull;
    t.expiry_height = H + 100;
    t.inputs.push_back(in);
    t.outputs.push_back({static_cast<uint64_t>(static_cast<int64_t>(change) + delta), owner, Pat(0x70)});
    bb.txs.push_back(t);
    int32_t sub = -1;
    specie::chainstate::LedgerBlockView lv;
    specie::chainstate::BuildLedgerBlockView(bb, H, lv);
    const SpecieBlockView sv = lv.view();
    const int32_t r = specie_ledger_check_block_view(&sv, H, 2, &LiveFn, nullptr, &sub, nullptr, 0);
    BOOST_CHECK_MESSAGE(r != 0 && sub == static_cast<int32_t>(specie_core::Reject::BadConservation),
                        std::string("burning REGISTRATION_FEE") + (delta < 0 ? "+1" : "-1") +
                            " must fail conservation — "
                            "the burn is EXACT, not a floor (sub=" +
                            std::to_string(sub) + ")");
  }
  {
    BlockBody bb;
    bb.coinbase.push_back({Emission(H), owner});
    SpecieTransaction t;
    t.version = 4;
    t.fee_max = 4294967295ull;
    t.expiry_height = H + 100;
    t.inputs.push_back(in);
    t.outputs.push_back({change, owner, Pat(0x70)});
    bb.txs.push_back(t);
    int32_t sub = -1;
    specie::chainstate::LedgerBlockView lv;
    specie::chainstate::BuildLedgerBlockView(bb, H, lv);
    const SpecieBlockView sv = lv.view();
    const int32_t r = specie_ledger_check_block_view(&sv, H, 2, &LiveFn, nullptr, &sub, nullptr, 0);
    BOOST_CHECK_MESSAGE(r != 0 && sub == static_cast<int32_t>(specie_core::Reject::UnsupportedTxVersion),
                        "v4 must still fail-closed: the supported set is {1,2,3}");
  }
}

BOOST_AUTO_TEST_CASE(txf1_noncanonical_config_u32_rejected) {
  const UniValue v = RegisterVector();
  const auto bytes = BytesFromHex(v["serialized_hex"].get_str());
  SpecieTransaction tx;
  BOOST_REQUIRE(Deserialize(bytes, tx));
  const uint32_t P = FIELD_MODULUS;

  Word id0{};
  BOOST_REQUIRE(Txid(tx, 1u, 0, id0));
  BOOST_CHECK_EQUAL(TxidHex(id0), v["txid"].get_str());

  {
    auto m = tx;
    m.reg_params.staleness_window += P;
    SpecieTransaction back;
    BOOST_CHECK_MESSAGE(!Deserialize(Serialize(m), back),
                        "a non-canonical staleness_window (s+p) must be rejected at decode (txid-stable malleability)");
  }
  {
    auto m = tx;
    m.reg_params.envelope_version += P;
    SpecieTransaction back;
    BOOST_CHECK_MESSAGE(!Deserialize(Serialize(m), back),
                        "a non-canonical envelope_version (e+p) must be rejected at decode");
  }
  {
    auto m = tx;
    m.reg_params.staleness_window = P - 1;
    SpecieTransaction back;
    BOOST_CHECK_MESSAGE(Deserialize(Serialize(m), back), "the max canonical staleness_window (p-1) still decodes");
  }
}

BOOST_AUTO_TEST_SUITE_END()
