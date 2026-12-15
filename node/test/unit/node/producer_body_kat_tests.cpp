// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Gates the node's producer-body emitter against the conformance vector producer_body_kats.json.
// The producer body is what the prover receives, and the fold rebuilds the block from those exact
// bytes. It is not the node's own block body: the framing differs, and a drift would make the
// proof attest a different block than the one that connected.
//   producer body := emission(u64 LE) | coinbase_leaf | matured slots | n_tx | WireTxs | [releases]
//   node body     := cb_present(u8) | [coinbase] | u32 n | n x (u32 len | txbytes) | [releases...]
// The test asserts the full byte string, not a digest, so a failure shows which part moved.
// It also checks parser round trips and that op-4 releases are expressible.

#include <node/producer_body.hpp>
#include <tx/transaction.hpp>
#include <consensus/bridge_op_ceiling.hpp>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {

std::vector<uint8_t> Unhex(const std::string& s) {
  std::vector<uint8_t> v;
  v.reserve(s.size() / 2);
  for (size_t i = 0; i + 1 < s.size(); i += 2)
    v.push_back(static_cast<uint8_t>(std::strtoul(s.substr(i, 2).c_str(), nullptr, 16)));
  return v;
}

std::string Hex(const std::vector<uint8_t>& v) {
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(v.size() * 2);
  for (uint8_t b : v) {
    s.push_back(k[b >> 4]);
    s.push_back(k[b & 0x0f]);
  }
  return s;
}

UniValue LoadKats() {
  std::ifstream f("conformance/producer_body_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/producer_body_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue root;
  BOOST_REQUIRE_MESSAGE(root.read(ss.str()), "conformance/producer_body_kats.json is not valid JSON");
  return root;
}

constexpr size_t kEmissionBytes = 8;

}

BOOST_AUTO_TEST_SUITE(producer_body_kat)

BOOST_AUTO_TEST_CASE(emitter_reproduces_the_conformance_bytes) {
  const UniValue root = LoadKats();
  const UniValue& vectors = root["vectors"];
  BOOST_REQUIRE_MESSAGE(vectors.isArray() && !vectors.empty(), "producer_body_kats.json has no vectors");

  for (size_t i = 0; i < vectors.size(); ++i) {
    const UniValue& v = vectors[i];
    const std::string name = v["name"].get_str();
    const std::string want = v["serialized_hex"].get_str();

    specie::tx::BlockBody bb;

    BOOST_REQUIRE_MESSAGE(v.exists("coinbase_leaf_hex") && v.exists("tx_hex"),
                          name << ": vector is not parts-complete (no coinbase_leaf_hex/tx_hex). every vector "
                               << "ships parts; a serialized_hex-only vector would silently weaken this gate to a "
                               << "round trip, so it is refused rather than accommodated");

    const std::vector<uint8_t> leaf = Unhex(v["coinbase_leaf_hex"].get_str());
    BOOST_REQUIRE_MESSAGE(!leaf.empty(), name << ": empty coinbase_leaf_hex");
    const size_t n_cb = leaf[0];
    BOOST_CHECK_EQUAL(n_cb, static_cast<size_t>(v["n_coinbase"].getInt<int>()));
    BOOST_REQUIRE_MESSAGE(leaf.size() == 1 + n_cb * (8 + 48),
                          name << ": coinbase_leaf_hex is " << leaf.size() << " bytes, not the 1+" << n_cb << "x56 the "
                               << "n_cb prefix claims");
    for (size_t c = 0; c < n_cb; ++c) {
      const size_t off = 1 + c * (8 + 48);
      specie::tx::CoinbaseOutput o;
      o.amount = 0;
      for (int b = 0; b < 8; ++b)
        o.amount |= static_cast<uint64_t>(leaf[off + b]) << (8 * b);
      std::copy(leaf.begin() + off + 8, leaf.begin() + off + 8 + 48, o.owner.begin());
      bb.coinbase.push_back(o);
    }

    const UniValue& txs = v["tx_hex"];
    BOOST_CHECK_EQUAL(txs.size(), static_cast<size_t>(v["n_tx"].getInt<int>()));
    for (size_t t = 0; t < txs.size(); ++t) {
      specie::tx::SpecieTransaction tx;
      const std::vector<uint8_t> raw = Unhex(txs[t].get_str());
      BOOST_REQUIRE_MESSAGE(specie::tx::Deserialize(raw, tx),
                            name << ": tx_hex[" << t << "] does not decode through the node's WireTx reader");
      bb.txs.push_back(std::move(tx));
    }

    // spec: def:relayedextra
    std::vector<uint8_t> want_sections;
    if (v.exists("release_hex")) {
      const auto rel = Unhex(v["release_hex"].get_str());
      const auto wit = Unhex(v["witness_hex"].get_str());
      want_sections.insert(want_sections.end(), rel.begin(), rel.end());
      want_sections.insert(want_sections.end(), wit.begin(), wit.end());

      std::size_t soff = 0;
      BOOST_REQUIRE_MESSAGE(specie::tx::ParseBridgeInSections(want_sections, soff, bb),
                            name << ": the node's section reader rejected release_hex ‖ batch_witness_hex");
      BOOST_CHECK_MESSAGE(soff == want_sections.size(),
                          name << ": the section reader consumed " << soff << " of " << want_sections.size()
                               << " bytes — release_hex ‖ witness_hex must be exactly the two sections");
    }

    BOOST_CHECK_MESSAGE(bb.coinbase.size() == static_cast<size_t>(v["n_coinbase"].getInt<int>()),
                        name << ": n_coinbase " << bb.coinbase.size() << " != declared "
                             << v["n_coinbase"].getInt<int>());
    BOOST_CHECK_MESSAGE(bb.txs.size() == static_cast<size_t>(v["n_tx"].getInt<int>()),
                        name << ": n_tx " << bb.txs.size() << " != declared " << v["n_tx"].getInt<int>());
    const size_t want_rel = v.exists("n_releases") ? static_cast<size_t>(v["n_releases"].getInt<int>()) : 0;
    const size_t want_wit = v.exists("n_witnesses") ? static_cast<size_t>(v["n_witnesses"].getInt<int>()) : 0;
    BOOST_CHECK_MESSAGE(bb.releases.size() == want_rel,
                        name << ": n_releases " << bb.releases.size() << " != declared " << want_rel
                             << " — the def:relayedextra sections are the whole point of this vector");
    BOOST_CHECK_MESSAGE(bb.witnesses.size() == want_wit,
                        name << ": n_witnesses " << bb.witnesses.size() << " != declared " << want_wit);

    if (!want_sections.empty()) {
      std::vector<uint8_t> got_sections;
      specie::tx::AppendBridgeInSections(got_sections, bb);
      BOOST_CHECK_MESSAGE(got_sections == want_sections,
                          name << ": AppendBridgeInSections wrote " << got_sections.size() << " bytes, the vector pins "
                               << want_sections.size() << " (release_hex ‖ witness_hex) — the def:relayedextra "
                               << "sections diverge from the oracle's serialize_releases/serialize_release_witnesses");
    }

    const std::vector<uint8_t> got = specie::node::SerializeProducerBody(bb);

    const std::string got_hex = Hex(got);
    size_t at = 0;
    while (at < got_hex.size() && at < want.size() && got_hex[at] == want[at])
      ++at;
    BOOST_CHECK_MESSAGE(got_hex == want,
                        name << ": SerializeProducerBody diverges from the conformance bytes at byte offset "
                             << (at / 2) << " (got " << got_hex.size() / 2 << " bytes, want " << want.size() / 2
                             << ") — offset < " << kEmissionBytes
                             << " is the emission field, then coinbase_leaf, then n_matured at "
                             << (1 + bb.coinbase.size() * 56 + kEmissionBytes) << ", then n_tx, then the txs");

    uint64_t sum = 0;
    for (const auto& o : bb.coinbase)
      sum += o.amount;
    BOOST_CHECK_MESSAGE(sum == static_cast<uint64_t>(v["emission"].getInt<int64_t>()),
                        name << ": Sigma(coinbase) = " << sum << " but the vector's emission is "
                             << v["emission"].getInt<int64_t>());
  }
}

BOOST_AUTO_TEST_CASE(every_vector_body_round_trips_through_the_parser) {
  const UniValue root = LoadKats();
  const UniValue& vectors = root["vectors"];
  BOOST_REQUIRE(vectors.isArray() && !vectors.empty());

  for (size_t i = 0; i < vectors.size(); ++i) {
    const UniValue& v = vectors[i];
    const std::string name = v["name"].get_str();
    const auto body = Unhex(v["serialized_hex"].get_str());

    specie::tx::BlockBody bb;
    BOOST_REQUIRE_MESSAGE(specie::node::DeserializeProducerBody(body, bb),
                          name << ": the node's producer-body parser rejected a canonical vector body");

    BOOST_CHECK_MESSAGE(bb.releases.size() ==
                            (v.exists("n_releases") ? static_cast<size_t>(v["n_releases"].getInt<int>()) : 0u),
                        name << ": parsed " << bb.releases.size() << " releases, vector declares "
                             << (v.exists("n_releases") ? v["n_releases"].getInt<int>() : 0));

    BOOST_CHECK_MESSAGE(specie::node::SerializeProducerBody(bb) == body,
                        name << ": parse -> serialize did not reproduce the canonical bytes");
  }
}

BOOST_AUTO_TEST_CASE(producer_framing_is_not_the_node_block_body_framing) {
  const UniValue root = LoadKats();
  const UniValue& v = root["vectors"][0];

  specie::tx::BlockBody bb;
  const std::vector<uint8_t> leaf = Unhex(v["coinbase_leaf_hex"].get_str());
  const size_t n_cb = leaf[0];
  for (size_t c = 0; c < n_cb; ++c) {
    const size_t off = 1 + c * (8 + 48);
    specie::tx::CoinbaseOutput o;
    o.amount = 0;
    for (int b = 0; b < 8; ++b)
      o.amount |= static_cast<uint64_t>(leaf[off + b]) << (8 * b);
    std::copy(leaf.begin() + off + 8, leaf.begin() + off + 8 + 48, o.owner.begin());
    bb.coinbase.push_back(o);
  }
  for (size_t t = 0; t < v["tx_hex"].size(); ++t) {
    specie::tx::SpecieTransaction tx;
    BOOST_REQUIRE(specie::tx::Deserialize(Unhex(v["tx_hex"][t].get_str()), tx));
    bb.txs.push_back(std::move(tx));
  }

  const std::vector<uint8_t> producer = specie::node::SerializeProducerBody(bb);
  const std::vector<uint8_t> node_body = specie::tx::SerializeBlockBody(bb);
  BOOST_CHECK_MESSAGE(
      producer != node_body,
      "SerializeProducerBody and SerializeBlockBody produced IDENTICAL bytes — one has been aliased onto "
      "the other. They are different wire formats (emission prefix + self-delimiting txs vs cb_present "
      "flag + length-prefixed txs); handing the fold the wrong one makes the proof attest a different "
      "block than the one that connected, and only under -prove");

  BOOST_CHECK_MESSAGE(node_body[0] == 0 || node_body[0] == 1,
                      "node block body byte 0 must be the cb_present flag (0 or 1), got "
                          << static_cast<int>(node_body[0]));
}

// spec: def:relayedextra
BOOST_AUTO_TEST_CASE(producer_body_expresses_op4_releases) {
  const UniValue root = LoadKats();
  const UniValue& v = root["vectors"][0];

  specie::tx::BlockBody bb;
  const std::vector<uint8_t> leaf = Unhex(v["coinbase_leaf_hex"].get_str());
  const size_t n_cb = leaf[0];
  for (size_t c = 0; c < n_cb; ++c) {
    const size_t off = 1 + c * (8 + 48);
    specie::tx::CoinbaseOutput o;
    o.amount = 0;
    for (int b = 0; b < 8; ++b)
      o.amount |= static_cast<uint64_t>(leaf[off + b]) << (8 * b);
    std::copy(leaf.begin() + off + 8, leaf.begin() + off + 8 + 48, o.owner.begin());
    bb.coinbase.push_back(o);
  }

  const std::vector<uint8_t> without = specie::node::SerializeProducerBody(bb);

  specie::tx::BlockRelease rel{};
  rel.gross = 40000;
  rel.chain_id.fill(0);
  rel.chain_id[0] = 0x11;
  rel.dest.fill(0);
  rel.dest[0] = 0x22;
  rel.nf.fill(0);
  rel.nf[0] = 0x33;
  bb.releases.push_back(rel);
  bb.witnesses.push_back(specie::tx::ReleaseWitness{});
  const std::vector<uint8_t> with = specie::node::SerializeProducerBody(bb);

  BOOST_CHECK_MESSAGE(
      with != without,
      "SerializeProducerBody produced the SAME bytes for a release-bearing body as for one with no "
      "releases — the op-4 sections have been dropped again. Under -prove the fold would reconstruct, and "
      "prove, a different block than the one that connected (fail-closed, but op-4 stops working)");

  specie::tx::BlockBody back;
  BOOST_REQUIRE_MESSAGE(specie::node::DeserializeProducerBody(with, back),
                        "a release-bearing producer body must parse back through the node's own producer-body parser");
  BOOST_CHECK_EQUAL(back.releases.size(), 1u);
  BOOST_CHECK_EQUAL(back.witnesses.size(), 1u);
  BOOST_CHECK_MESSAGE(back.releases[0].gross == rel.gross && back.releases[0].nf == rel.nf,
                      "the round-tripped release must carry the same gross/nullifier it went in with");

  specie::tx::BlockBody bare = bb;
  bare.releases.clear();
  BOOST_CHECK_MESSAGE(specie::tx::SerializeBlockBody(bb) != specie::tx::SerializeBlockBody(bare),
                      "the node's own SerializeBlockBody must distinguish a release-bearing body — if it does not, the "
                      "problem is far worse than the producer hand-off");
}

BOOST_AUTO_TEST_SUITE_END()
