// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Runs the producer-body parser against the conformance corpus parse_boundary_kats.json.
// Each vector gives a body_hex and an accept flag; accepted vectors also give a parse_digest, the
// sha256 of the re-serialized parse. The parser must match on both accept-parity and digest-parity,
// because accepting the right set while decoding a field at the wrong offset would pass the first
// alone. The vectors cover emission equal to the coinbase sum, bounded allocation for an
// attacker-supplied transaction count, absence-only empty sections and exact length. The body
// wire form is the producer form pinned by def:relayedextra.
// A second test checks that accepted bodies re-serialize byte for byte.

#include <node/producer_body.hpp>
#include <tx/transaction.hpp>

#include <consensus/consensus_constants.h>
#include <consensus/ledger.hpp>
#include <crypto/sha256.h>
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

std::string Sha256Hex(const std::vector<uint8_t>& v) {
  std::array<uint8_t, 32> h{};
  CSHA256().Write(v.data(), v.size()).Finalize(h.data());
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(64);
  for (uint8_t b : h) {
    s.push_back(k[b >> 4]);
    s.push_back(k[b & 0x0f]);
  }
  return s;
}

}

BOOST_AUTO_TEST_SUITE(parse_boundary_kat)

BOOST_AUTO_TEST_CASE(producer_body_parser_matches_the_conformance_contract) {
  std::ifstream f("conformance/parse_boundary_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/parse_boundary_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue root;
  BOOST_REQUIRE_MESSAGE(root.read(ss.str()), "parse_boundary_kats.json is not valid JSON");

  const UniValue& vectors = root["vectors"];
  BOOST_REQUIRE_MESSAGE(vectors.isArray() && !vectors.empty(), "parse_boundary_kats.json has no vectors");

  int n_accept = 0, n_reject = 0;

  for (size_t i = 0; i < vectors.size(); ++i) {
    const UniValue& v = vectors[i];
    const std::string name = v["name"].get_str();
    const bool want_accept = v["accept"].get_bool();
    const std::string expect = v["expect"].get_str();
    want_accept ? ++n_accept : ++n_reject;

    const auto body = Unhex(v["body_hex"].get_str());
    if (name == "trailing_after_sections") {
      BOOST_REQUIRE(!body.empty());
      specie::tx::BlockBody control;
      BOOST_REQUIRE(specie::node::DeserializeProducerBody({body.begin(), body.end() - 1}, control));
    }
    specie::tx::BlockBody parsed;
    const bool got_accept = specie::node::DeserializeProducerBody(body, parsed);

    BOOST_CHECK_MESSAGE(got_accept == want_accept,
                        name << ": accept-parity — the oracle says " << (want_accept ? "ACCEPT" : "REJECT") << " ("
                             << expect << ") and this parser says " << (got_accept ? "ACCEPT" : "REJECT"));

    if (!want_accept || !got_accept)
      continue;

    const std::string got_digest = Sha256Hex(specie::node::SerializeProducerBody(parsed));
    BOOST_CHECK_MESSAGE(got_digest == v["parse_digest"].get_str(),
                        name << ": digest-parity — sha256(re-serialize(parse)) is " << got_digest << " but the oracle "
                             << "pins " << v["parse_digest"].get_str());
  }

  BOOST_CHECK_MESSAGE(n_accept > 0 && n_reject > 0,
                      "the corpus must exercise BOTH polarities; got "
                          << n_accept << " accept / " << n_reject << " reject — a one-sided corpus passes vacuously");

  bool has_trailing_after_sections = false;
  for (size_t i = 0; i < vectors.size(); ++i) {
    if (vectors[i]["name"].get_str() != "trailing_after_sections")
      continue;
    has_trailing_after_sections = true;
    BOOST_CHECK_MESSAGE(!vectors[i]["accept"].get_bool(),
                        "trailing_after_sections must be a REJECT vector (the post-sections exact-length check)");
  }
  BOOST_CHECK_MESSAGE(
      has_trailing_after_sections,
      "the corpus must retain trailing_after_sections — the only vector that reaches the exact-length check "
      "after the bridge-in sections are fully parsed");
}

namespace {

void PutU32(std::vector<uint8_t>& b, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    b.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xFF));
}
void PutU64(std::vector<uint8_t>& b, uint64_t v) {
  for (int i = 0; i < 8; ++i)
    b.push_back(static_cast<uint8_t>((v >> (8 * i)) & 0xFF));
}

specie::tx::Word Wd(uint8_t base) {
  specie::tx::Word w{};
  for (int i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(base + i);
  return w;
}

struct RawWitness {
  uint32_t b_cnt{1};
  size_t plen{0};
  size_t vlen{0};
};

// The bridge-in sections written field by field, with no shape checks, so over-cap values can be encoded.
std::vector<uint8_t> RawSections(const std::vector<specie::tx::BlockRelease>& rels, const std::vector<RawWitness>& ws) {
  std::vector<uint8_t> o;
  PutU32(o, static_cast<uint32_t>(rels.size()));
  for (const auto& r : rels) {
    o.insert(o.end(), r.chain_id.begin(), r.chain_id.end());
    PutU64(o, r.gross);
    o.insert(o.end(), r.dest.begin(), r.dest.end());
    o.insert(o.end(), r.nf.begin(), r.nf.end());
    PutU32(o, r.index);
  }
  PutU32(o, static_cast<uint32_t>(ws.size()));
  for (const auto& w : ws) {
    PutU32(o, w.b_cnt);
    PutU32(o, static_cast<uint32_t>(w.plen));
    o.insert(o.end(), w.plen, 0xAB);
    PutU32(o, static_cast<uint32_t>(w.vlen));
    o.insert(o.end(), w.vlen, 0xCD);
    for (size_t k = 0; k < specie::tx::pw::COUNT; ++k) {
      const auto p = Wd(static_cast<uint8_t>(0x51 + k));
      o.insert(o.end(), p.begin(), p.end());
    }
  }
  return o;
}

std::vector<specie::tx::BlockRelease> Releases(size_t n) {
  std::vector<specie::tx::BlockRelease> v(n);
  for (size_t i = 0; i < n; ++i) {
    v[i].chain_id = Wd(0x70);
    v[i].gross = 40'000;
    v[i].dest = Wd(static_cast<uint8_t>(0x10 + i));
    v[i].nf = Wd(static_cast<uint8_t>(0x80 + i));
    v[i].index = static_cast<uint32_t>(i);
  }
  return v;
}

std::vector<uint8_t> BodyWith(const std::vector<specie::tx::BlockRelease>& rels, const std::vector<RawWitness>& ws) {
  specie::tx::BlockBody bb;
  bb.coinbase.push_back(specie::tx::CoinbaseOutput{5000, Wd(0x01)});
  auto b = specie::node::SerializeProducerBody(bb);
  const auto sec = RawSections(rels, ws);
  b.insert(b.end(), sec.begin(), sec.end());
  return b;
}

bool Parses(const std::vector<uint8_t>& body) {
  specie::tx::BlockBody parsed;
  return specie::node::DeserializeProducerBody(body, parsed);
}

}

// Every cap in the bridge-in sections, at exactly the cap (accepted) and one over (rejected). Each
// over-cap body differs from its accepted neighbour in that one field only.
BOOST_AUTO_TEST_CASE(bridge_in_section_caps_accept_at_the_cap_and_reject_one_over) {
  const uint32_t K = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  const uint32_t M = static_cast<uint32_t>(specie::consensus::MAX_RELEASE_BATCHES);
  BOOST_REQUIRE_EQUAL(K, 32u);
  BOOST_REQUIRE_EQUAL(M, 4u);

  {
    specie::tx::BlockBody bb;
    bb.coinbase.push_back(specie::tx::CoinbaseOutput{5000, Wd(0x01)});
    bb.releases = Releases(2);
    specie::tx::ReleaseWitness w;
    w.b_cnt = 2;
    w.proof.assign(3, 0xAB);
    w.vk.assign(5, 0xCD);
    for (size_t k = 0; k < specie::tx::pw::COUNT; ++k)
      w.params[k] = Wd(static_cast<uint8_t>(0x51 + k));
    bb.witnesses.push_back(w);
    BOOST_REQUIRE_MESSAGE(specie::node::SerializeProducerBody(bb) == BodyWith(Releases(2), {{2, 3, 5}}),
                          "control: the raw section writer matches the serializer");
  }

  BOOST_CHECK(Parses(BodyWith(Releases(K), {{K, 0, 0}})));
  BOOST_CHECK_MESSAGE(!Parses(BodyWith(Releases(K + 1), {{K, 0, 0}, {1, 0, 0}})), "K + 1 releases are rejected");

  {
    std::vector<RawWitness> m_ws(M, RawWitness{});
    BOOST_CHECK(Parses(BodyWith(Releases(M), m_ws)));
    m_ws.push_back(RawWitness{});
    BOOST_CHECK_MESSAGE(!Parses(BodyWith(Releases(M + 1), m_ws)), "M + 1 batch witnesses are rejected");
    BOOST_CHECK_MESSAGE(!Parses(BodyWith(Releases(1), {})), "zero batch witnesses are rejected");
    BOOST_CHECK_MESSAGE(!Parses(BodyWith(Releases(2), {{2, 0, 0}, {0, 0, 0}})), "a b_cnt of 0 is rejected");
  }

  {
    auto rels = Releases(1);
    rels[0].gross = static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS);
    BOOST_CHECK(Parses(BodyWith(rels, {{1, 0, 0}})));
    ++rels[0].gross;
    BOOST_CHECK_MESSAGE(!Parses(BodyWith(rels, {{1, 0, 0}})), "gross == MAX_RELEASE_AMOUNT_UNITS + 1 is rejected");
  }

  {
    auto rels = Releases(1);
    rels[0].index = static_cast<uint32_t>(specie_core::LEDGER_CAPACITY - 1);
    BOOST_CHECK(Parses(BodyWith(rels, {{1, 0, 0}})));
    rels[0].index = static_cast<uint32_t>(specie_core::LEDGER_CAPACITY);
    BOOST_CHECK_MESSAGE(!Parses(BodyWith(rels, {{1, 0, 0}})), "release index == LEDGER_CAPACITY is rejected");
  }

  {
    const size_t P = specie::tx::MAX_RELEASE_PROOF_BYTES, V = specie::tx::MAX_RELEASE_VK_BYTES;
    BOOST_CHECK(Parses(BodyWith(Releases(1), {{1, P, 0}})));
    BOOST_CHECK_MESSAGE(!Parses(BodyWith(Releases(1), {{1, P + 1, 0}})), "a proof of MAX + 1 bytes is rejected");
    BOOST_CHECK(Parses(BodyWith(Releases(1), {{1, 0, V}})));
    BOOST_CHECK_MESSAGE(!Parses(BodyWith(Releases(1), {{1, 0, V + 1}})), "a vk of MAX + 1 bytes is rejected");
  }
}

BOOST_AUTO_TEST_CASE(accepted_bodies_round_trip_byte_exactly) {
  std::ifstream f("conformance/parse_boundary_kats.json");
  BOOST_REQUIRE(f.good());
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue root;
  BOOST_REQUIRE(root.read(ss.str()));

  const UniValue& vectors = root["vectors"];
  for (size_t i = 0; i < vectors.size(); ++i) {
    const UniValue& v = vectors[i];
    if (!v["accept"].get_bool())
      continue;
    const std::string name = v["name"].get_str();
    const auto body = Unhex(v["body_hex"].get_str());
    specie::tx::BlockBody parsed;
    BOOST_REQUIRE_MESSAGE(specie::node::DeserializeProducerBody(body, parsed), name << ": expected accept");

    const std::vector<uint8_t> again = specie::node::SerializeProducerBody(parsed);
    BOOST_CHECK_MESSAGE(again == body,
                        name << ": parse->serialize did not reproduce the input (" << again.size() << " vs "
                             << body.size()
                             << " bytes) — the accepted encoding must be canonical, one byte string per logical body");
  }
}

BOOST_AUTO_TEST_SUITE_END()
