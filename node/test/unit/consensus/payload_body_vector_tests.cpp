// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Binds the block-body leaf bytes to the normative payloadRoot.
// The reference implementation emits body_vector in conformance/payload_kats.json: a real body
// (coinbase plus a worked-example transaction), its leaf bytes d0/d1, and the payloadRoot. Checks:
//   1. SerializeBlockBody's coinbase-leaf path reproduces d0 byte for byte.
//   2. specie_payload::payload_root over [d0, d1] equals body_vector.root.
//   3. The KAT tx decodes, re-serializes byte for byte, and ComputePayloadRoot of the full body equals the root.
// If (1) fails, the coinbase encoding diverges from the transaction-output encoding the spec requires
// (the coinbase shares its output encoding); the vector is the arbiter.

#include <tx/transaction.hpp>
#include <consensus/payload.hpp>
#include <ledger/payload_root.hpp>
#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {
std::vector<uint8_t> FromHex(const std::string& h) {
  std::vector<uint8_t> v;
  v.reserve(h.size() / 2);
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    v.push_back((uint8_t)std::stoi(h.substr(i, 2), nullptr, 16));
  return v;
}
std::string ToHex(const std::vector<uint8_t>& b) {
  static const char* k = "0123456789abcdef";
  std::string s;
  for (uint8_t c : b) {
    s.push_back(k[c >> 4]);
    s.push_back(k[c & 0xf]);
  }
  return s;
}
std::string ToHex(const specie_payload::Hash& b) {
  static const char* k = "0123456789abcdef";
  std::string s;
  for (uint8_t c : b) {
    s.push_back(k[c >> 4]);
    s.push_back(k[c & 0xf]);
  }
  return s;
}
}

BOOST_AUTO_TEST_SUITE(payload_body_vector)

BOOST_AUTO_TEST_CASE(coinbase_leaf_and_payload_root_match_body_vector) {
  std::ifstream f("conformance/payload_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/payload_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse payload_kats.json");
  const UniValue& bv = j["body_vector"];
  BOOST_REQUIRE_MESSAGE(bv.isObject(), "no body_vector (re-vendor at pin c9b8b78)");

  const uint64_t amount = bv["coinbase"]["outputs"][0]["amount"].getInt<uint64_t>();
  const std::string d0_kat = bv["leaves_hex"][0].get_str();
  const std::string dm_kat = bv["leaves_hex"][1].get_str();
  const std::string d1_kat = bv["leaves_hex"][2].get_str();
  const std::string root_kat = bv["root"].get_str();

  const std::vector<uint8_t> d0b = FromHex(d0_kat);
  BOOST_CHECK_MESSAGE(d0b.size() == 1 + 8 + 48 && d0b[0] == 1, "body_vector coinbase-leaf is n_out=1, 57 bytes");
  specie::tx::Word owner{};
  std::copy(d0b.begin() + 9, d0b.begin() + 57, owner.begin());

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({amount, owner});
  const std::vector<uint8_t> body = specie::tx::SerializeBlockBody(bb);
  const std::vector<uint8_t> d0(body.begin(),
                                body.end() - specie::tx::BODY_MATURED_COUNT_BYTES - specie::tx::BODY_TXCOUNT_BYTES);
  BOOST_CHECK_MESSAGE(ToHex(d0) == d0_kat, "SerializeBlockBody coinbase-leaf == body_vector.leaves_hex[0]");

  BOOST_CHECK_MESSAGE(ToHex(specie::ledger::MaturedLeaf(bb)) == dm_kat,
                      "MaturedLeaf(empty) == body_vector.leaves_hex[1] (the always-present 0x00000000 leaf)");

  const std::vector<uint8_t> d1 = FromHex(d1_kat);
  const auto root = specie_payload::payload_root({d0, FromHex(dm_kat), d1});
  BOOST_CHECK_MESSAGE(ToHex(root) == root_kat,
                      "payload_root([coinbase, matured, tx]) == body_vector.root (got=" << ToHex(root)
                                                                                        << " want=" << root_kat << ")");

  // Drive the tx leaf through production Deserialize/Serialize and ComputePayloadRoot.
  specie::tx::SpecieTransaction tx;
  BOOST_REQUIRE_MESSAGE(specie::tx::Deserialize(d1, tx), "Deserialize(body_vector.leaves_hex[2])");
  BOOST_CHECK_MESSAGE(ToHex(specie::tx::Serialize(tx)) == d1_kat, "Serialize(Deserialize(d1)) round-trips");
  bb.txs.push_back(tx);
  BOOST_CHECK_MESSAGE(ToHex(specie::ledger::ComputePayloadRoot(bb)) == root_kat,
                      "ComputePayloadRoot(coinbase + tx) == body_vector.root (got="
                          << ToHex(specie::ledger::ComputePayloadRoot(bb)) << ")");
}

BOOST_AUTO_TEST_CASE(matured_leaf_and_matured_body_root_match_body_vector_matured) {
  std::ifstream f("conformance/payload_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/payload_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse payload_kats.json");
  const UniValue& bvm = j["body_vector_matured"];
  BOOST_REQUIRE_MESSAGE(bvm.isObject(), "no body_vector_matured (regenerate payload_kats.json)");

  const std::string d0_kat = bvm["leaves_hex"][0].get_str();
  const std::string dm_kat = bvm["leaves_hex"][1].get_str();
  const std::string d1_kat = bvm["leaves_hex"][2].get_str();
  const std::string root_kat = bvm["root"].get_str();

  specie::tx::BlockBody bb;
  for (size_t i = 0; i < bvm["matured_slots"].size(); ++i)
    bb.matured_slots.push_back(static_cast<uint32_t>(bvm["matured_slots"][i].getInt<int64_t>()));
  BOOST_CHECK_MESSAGE(ToHex(specie::ledger::MaturedLeaf(bb)) == dm_kat,
                      "MaturedLeaf([7,666]) == body_vector_matured.leaves_hex[1] (got="
                          << ToHex(specie::ledger::MaturedLeaf(bb)) << ")");

  const auto root = specie_payload::payload_root({FromHex(d0_kat), FromHex(dm_kat), FromHex(d1_kat)});
  BOOST_CHECK_MESSAGE(ToHex(root) == root_kat,
                      "payload_root([coinbase, matured([7,666]), tx]) == body_vector_matured.root (got=" << ToHex(root)
                                                                                                         << ")");

  // Same body through production ComputePayloadRoot: coinbase from the KAT, tx decoded from the KAT leaf.
  const UniValue& cbo = bvm["coinbase"]["outputs"];
  BOOST_REQUIRE_EQUAL(cbo.size(), 1u);
  // The KAT owner is 12 limbs of 8 hex chars each, most significant first; the wire is little-endian per limb.
  const std::string owner_hex = cbo[0]["owner"].get_str();
  BOOST_REQUIRE_EQUAL(owner_hex.size(), 96u);
  specie::tx::Word owner{};
  for (size_t i = 0; i < 12; ++i) {
    const uint32_t limb = static_cast<uint32_t>(std::stoul(owner_hex.substr(i * 8, 8), nullptr, 16));
    for (size_t b = 0; b < 4; ++b)
      owner[i * 4 + b] = static_cast<uint8_t>(limb >> (8 * b));
  }
  BOOST_CHECK_MESSAGE(ToHex(std::vector<uint8_t>(owner.begin(), owner.end())) == d0_kat.substr(18, 96),
                      "coinbase.outputs[0].owner encodes to leaves_hex[0] bytes 9..57");
  bb.coinbase.push_back({cbo[0]["amount"].getInt<uint64_t>(), owner});
  specie::tx::SpecieTransaction tx;
  BOOST_REQUIRE_MESSAGE(specie::tx::Deserialize(FromHex(d1_kat), tx), "Deserialize(body_vector_matured.leaves_hex[2])");
  BOOST_CHECK_MESSAGE(ToHex(specie::tx::Serialize(tx)) == d1_kat, "Serialize(Deserialize(d1)) round-trips");
  bb.txs.push_back(tx);
  BOOST_CHECK_MESSAGE(ToHex(specie::ledger::ComputePayloadRoot(bb)) == root_kat,
                      "ComputePayloadRoot(coinbase + matured + tx) == body_vector_matured.root (got="
                          << ToHex(specie::ledger::ComputePayloadRoot(bb)) << ")");
}

BOOST_AUTO_TEST_CASE(release_leaf_and_release_body_root_match_body_vector_release) {
  std::ifstream f("conformance/payload_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/payload_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse payload_kats.json");

  const UniValue& bvr = j["body_vector_release"];
  BOOST_REQUIRE_MESSAGE(bvr.isObject(), "no body_vector_release (regenerate conformance/payload_kats.json)");

  auto W = [](uint8_t seed) {
    specie::tx::Word w{};
    for (int i = 0; i < 12; ++i)
      w[static_cast<size_t>(i) * 4] = static_cast<uint8_t>(seed + i);
    return w;
  };

  specie::tx::BlockRelease rel;
  rel.chain_id = W(0x10);
  rel.gross = 1000;
  rel.dest = W(0x11);
  rel.nf = W(0x12);
  specie::tx::ReleaseWitness wit;
  wit.proof = std::vector<uint8_t>(8, 0x00);
  wit.vk = std::vector<uint8_t>(8, 0x00);
  for (auto& p : wit.params)
    p = W(0x77);

  const std::string d3_kat = bvr["leaves_hex"][3].get_str();
  const std::vector<uint8_t> d3 = specie::ledger::ReleaseLeaf(rel, wit);
  BOOST_REQUIRE_EQUAL(d3.size(), 188u);

  BOOST_CHECK_MESSAGE(ToHex(std::vector<uint8_t>(d3.begin(), d3.begin() + 156)) == d3_kat.substr(0, 156 * 2),
                      "ReleaseLeaf 156-byte release prefix must match body_vector_release.leaves_hex[3]");
  BOOST_CHECK_MESSAGE(ToHex(d3) != d3_kat, "b_cnt=1 prefix changes the witness digest vs pre-batch payload_kats.json");

  const std::vector<uint8_t> d0 = FromHex(bvr["leaves_hex"][0].get_str());
  BOOST_REQUIRE_MESSAGE(d0.size() == 1 + 8 + 48 && d0[0] == 1, "d0 is an n_out=1 coinbase leaf (57 bytes)");
  uint64_t amount = 0;
  for (int i = 0; i < 8; ++i)
    amount |= static_cast<uint64_t>(d0[1 + i]) << (8 * i);
  specie::tx::Word owner{};
  std::copy(d0.begin() + 9, d0.begin() + 57, owner.begin());
  specie::tx::BlockBody bb;
  bb.coinbase.push_back({amount, owner});
  bb.releases.push_back(rel);
  bb.witnesses.push_back(wit);
  const auto driven = specie::ledger::ComputePayloadRoot(bb);
  BOOST_CHECK_MESSAGE(ToHex(driven) == ToHex(specie_payload::payload_root({d0, specie::ledger::MaturedLeaf(bb), d3})),
                      "ComputePayloadRoot([coinbase, matured, release]) folds in that order (got=" << ToHex(driven)
                                                                                                   << ")");
  {
    specie::tx::BlockBody mb;
    mb.coinbase = bb.coinbase;
    specie::tx::BlockRelease r0 = rel, r1 = rel, r2 = rel;
    r1.nf = W(0x22);
    r1.index = 1;
    r2.nf = W(0x33);
    r2.index = 2;
    specie::tx::ReleaseWitness w0 = wit;
    w0.b_cnt = 2;
    specie::tx::ReleaseWitness w1 = wit;
    w1.b_cnt = 1;
    w1.proof = std::vector<uint8_t>(8, 0xAA);
    mb.releases = {r0, r1, r2};
    mb.witnesses = {w0, w1};
    const auto l0 = specie::ledger::ReleaseLeaf(r0, w0);
    const auto l1 = specie::ledger::ReleaseLeaf(r1, w0);
    const auto l2 = specie::ledger::ReleaseLeaf(r2, w1);
    const auto expect_mb = specie_payload::payload_root({d0, specie::ledger::MaturedLeaf(mb), l0, l1, l2});
    BOOST_CHECK_MESSAGE(
        ToHex(specie::ledger::ComputePayloadRoot(mb)) == ToHex(expect_mb),
        "unequal batch partition (b_cnt=2, b_cnt=1) maps each release to its owning WireBatchWitness digest");
  }
  specie::tx::BlockBody cb_only;
  cb_only.coinbase = bb.coinbase;
  BOOST_CHECK_MESSAGE(ToHex(driven) != ToHex(specie::ledger::ComputePayloadRoot(cb_only)),
                      "the release leaf changed the payloadRoot — ComputePayloadRoot did not drop the append");
}

BOOST_AUTO_TEST_CASE(release_index_is_bound_into_payload_root) {
  auto W = [](uint8_t seed) {
    specie::tx::Word w{};
    for (int i = 0; i < 12; ++i)
      w[static_cast<size_t>(i) * 4] = static_cast<uint8_t>(seed + i);
    return w;
  };
  specie::tx::ReleaseWitness wit;
  wit.proof = std::vector<uint8_t>(8, 0x00);
  wit.vk = std::vector<uint8_t>(8, 0x00);
  for (auto& p : wit.params)
    p = W(0x77);

  auto body_with_release_index = [&](uint32_t idx) {
    specie::tx::BlockRelease rel;
    rel.chain_id = W(0x10);
    rel.gross = 1000;
    rel.dest = W(0x11);
    rel.nf = W(0x12);
    rel.index = idx;
    specie::tx::BlockBody bb;
    bb.coinbase.push_back({specie::tx::Emission(1), specie::tx::Word{}});
    bb.releases.push_back(rel);
    bb.witnesses.push_back(wit);
    return bb;
  };

  const auto root_at_7 = specie::ledger::ComputePayloadRoot(body_with_release_index(7));
  const auto root_at_42 = specie::ledger::ComputePayloadRoot(body_with_release_index(42));
  BOOST_CHECK_MESSAGE(
      ToHex(root_at_7) != ToHex(root_at_42),
      "changing ONLY a release's placement index must change payloadRoot (idx is hashed into release_leaf); "
      "equal roots mean the leaf dropped idx and an index-mutated body would pass the payload-binding check");

  auto release_only = [&](uint32_t idx) {
    specie::tx::BlockRelease rel;
    rel.chain_id = W(0x10);
    rel.gross = 1000;
    rel.dest = W(0x11);
    rel.nf = W(0x12);
    rel.index = idx;
    specie::tx::BlockBody bb;
    bb.releases.push_back(rel);
    bb.witnesses.push_back(wit);
    return specie::ledger::ReleaseLeaf(bb.releases[0], bb.witnesses[0]);
  };
  BOOST_CHECK_MESSAGE(ToHex(release_only(0)) != ToHex(release_only(1)),
                      "ReleaseLeaf bytes must change with idx (the u32 LE slot is part of the leaf)");
}

BOOST_AUTO_TEST_CASE(matured_slots_are_bound_into_payload_root) {
  auto W = [](uint8_t seed) {
    specie::tx::Word w{};
    for (int i = 0; i < 12; ++i)
      w[static_cast<size_t>(i) * 4] = static_cast<uint8_t>(seed + i);
    return w;
  };

  BOOST_CHECK_MESSAGE(ToHex(specie::ledger::MaturedLeaf(specie::tx::BlockBody{})) == "00000000",
                      "empty matured section → the 4-byte zero count leaf (always present)");
  {
    specie::tx::BlockBody one;
    one.matured_slots = {0x29Au};
    BOOST_CHECK_MESSAGE(ToHex(specie::ledger::MaturedLeaf(one)) == "010000009a020000",
                        "MaturedLeaf([0x29A]) == count(1 LE) ‖ 0x29A LE");
  }

  specie::tx::ReleaseWitness wit;
  wit.proof = std::vector<uint8_t>(64, 0xAB);
  wit.vk = std::vector<uint8_t>(32, 0xCD);
  for (auto& p : wit.params)
    p = W(0x77);
  specie::tx::BlockRelease rel;
  rel.chain_id = W(0x10);
  rel.gross = 1000;
  rel.dest = W(0x11);
  rel.nf = W(0x12);
  rel.index = 5;

  auto body_with = [&](std::vector<uint32_t> slots) {
    specie::tx::BlockBody bb;
    bb.coinbase.push_back({5000, W(0x11)});
    bb.matured_slots = std::move(slots);
    bb.releases.push_back(rel);
    bb.witnesses.push_back(wit);
    return bb;
  };

  const auto root_empty = specie::ledger::ComputePayloadRoot(body_with({}));
  const auto root_x = specie::ledger::ComputePayloadRoot(body_with({3u}));
  const auto root_y = specie::ledger::ComputePayloadRoot(body_with({9u}));
  const auto root_xy = specie::ledger::ComputePayloadRoot(body_with({3u, 9u}));
  const auto root_yx = specie::ledger::ComputePayloadRoot(body_with({9u, 3u}));

  BOOST_CHECK_MESSAGE(ToHex(root_x) != ToHex(root_empty),
                      "adding a matured slot MUST change payloadRoot (the matured section is now bound)");
  BOOST_CHECK_MESSAGE(ToHex(root_xy) != ToHex(root_x), "an EXTRA matured slot changes the root");
  BOOST_CHECK_MESSAGE(ToHex(root_x) != ToHex(root_y),
                      "a same-count slot CHANGE ([3]→[9]) changes the root (placements are bound, not just the count)");
  BOOST_CHECK_MESSAGE(ToHex(root_xy) != ToHex(root_yx),
                      "REORDERING the slots ([3,9]→[9,3]) changes the root (order is bound)");

  const specie::tx::BlockBody bb = body_with({3u, 9u});
  const std::vector<uint8_t> cb_body = specie::tx::SerializeBlockBody(specie::tx::BlockBody{bb.coinbase, {}});
  const std::vector<uint8_t> cb_leaf(cb_body.begin(),
                                     cb_body.end() - specie::tx::BODY_MATURED_COUNT_BYTES -
                                         specie::tx::BODY_TXCOUNT_BYTES);
  const auto expected =
      specie_payload::payload_root({cb_leaf, specie::ledger::MaturedLeaf(bb), specie::ledger::ReleaseLeaf(rel, wit)});
  BOOST_CHECK_MESSAGE(ToHex(specie::ledger::ComputePayloadRoot(bb)) == ToHex(expected),
                      "ComputePayloadRoot folds [coinbase_leaf, matured_leaf, release_leaf] in WIRE ORDER");
}

BOOST_AUTO_TEST_SUITE_END()
