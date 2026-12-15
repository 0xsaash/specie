// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the optional bridge-in sections of the block body: releases and their witnesses.
// The sections round-trip through SerializeBlockBody and DeserializeBlockBody, and the parser enforces
// canonical encoding. A release-free block has exactly one encoding (the sections are absent).
// With releases, 1..=MAX_RELEASE_BATCHES witnesses must cover them (sum of b_cnt equals n_releases).
// Without that coverage rule one logical block would have several legal encodings, and payloadRoot
// commits the body bytes, so each encoding would give a different block hash.
// The positive round-trips would pass without the rule; the negative cases check it.
#include <tx/transaction.hpp>
#include <consensus/consensus_constants.h>

#include <boost/test/unit_test.hpp>

#include <vector>

using namespace specie::tx;

namespace {

Word W(uint8_t seed) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

BlockBody WithOneRelease() {
  BlockBody bb;
  bb.coinbase.push_back({5000, W(0x11)});
  BlockRelease r;
  r.chain_id = W(0x21);
  r.gross = 123456;
  r.dest = W(0x31);
  r.nf = W(0x41);
  bb.releases.push_back(r);
  return bb;
}

ReleaseWitness OneWitness() {
  ReleaseWitness w;
  w.proof = std::vector<uint8_t>(64, 0xAB);
  w.vk = std::vector<uint8_t>(32, 0xCD);
  for (size_t i = 0; i < specie::tx::pw::COUNT; ++i)
    w.params[i] = W(static_cast<uint8_t>(0x51 + i));
  return w;
}

BlockBody WithReleaseAndWitness() {
  auto bb = WithOneRelease();
  bb.witnesses.push_back(OneWitness());
  return bb;
}

// n_rel releases with distinct canonical words and slots, covered by one witness per entry of b_cnts.
BlockBody WithReleases(uint32_t n_rel, const std::vector<uint32_t>& b_cnts) {
  BlockBody bb;
  bb.coinbase.push_back({5000, W(0x11)});
  for (uint32_t i = 0; i < n_rel; ++i) {
    BlockRelease r;
    r.chain_id = W(0x21);
    r.gross = 123456 + i;
    r.dest = W(static_cast<uint8_t>(0x30 + i));
    r.nf = W(static_cast<uint8_t>(0x70 + i));
    r.index = 100 + i;
    bb.releases.push_back(r);
  }
  for (uint32_t b : b_cnts) {
    ReleaseWitness w = OneWitness();
    w.b_cnt = b;
    bb.witnesses.push_back(w);
  }
  return bb;
}

uint32_t GetU32(const std::vector<uint8_t>& b, size_t off) {
  return static_cast<uint32_t>(b[off]) | (static_cast<uint32_t>(b[off + 1]) << 8) |
         (static_cast<uint32_t>(b[off + 2]) << 16) | (static_cast<uint32_t>(b[off + 3]) << 24);
}

void PutU32(std::vector<uint8_t>& b, size_t off, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    b[off + i] = static_cast<uint8_t>((v >> (8 * i)) & 0xFFu);
}

// Byte offsets of the bridge-in sections of SerializeBlockBody(bb). The prefix is the release-free
// encoding of the same body; each release record is chain_id, gross, dest, nf, index; each witness
// record is b_cnt, proof and vk with u32 length prefixes, then the params. The constructor checks the
// counts it finds at those offsets, so a test that mutates a field mutates the field it names.
struct Layout {
  size_t n_rel_off{0}, n_wit_off{0};
  std::vector<size_t> rel, wit;
  static constexpr size_t kRelRecord = 48 + 8 + 48 + 48 + 4, kNfInRel = 48 + 8 + 48;

  Layout(const BlockBody& bb, const std::vector<uint8_t>& bytes) {
    BlockBody prefix = bb;
    prefix.releases.clear();
    prefix.witnesses.clear();
    n_rel_off = SerializeBlockBody(prefix).size();
    for (size_t i = 0; i < bb.releases.size(); ++i)
      rel.push_back(n_rel_off + 4 + i * kRelRecord);
    n_wit_off = n_rel_off + 4 + bb.releases.size() * kRelRecord;
    size_t at = n_wit_off + 4;
    for (const auto& w : bb.witnesses) {
      wit.push_back(at);
      at += 4 + 4 + w.proof.size() + 4 + w.vk.size() + w.params.size() * sizeof(Word);
    }
    BOOST_REQUIRE_EQUAL(at, bytes.size());
    BOOST_REQUIRE_EQUAL(GetU32(bytes, n_rel_off), bb.releases.size());
    BOOST_REQUIRE_EQUAL(GetU32(bytes, n_wit_off), bb.witnesses.size());
    for (size_t i = 0; i < bb.witnesses.size(); ++i)
      BOOST_REQUIRE_EQUAL(GetU32(bytes, wit[i]), bb.witnesses[i].b_cnt);
  }
  size_t proof_len(size_t w) const { return wit[w] + 4; }
};

bool Parses(const std::vector<uint8_t>& bytes) {
  BlockBody rt;
  return DeserializeBlockBody(bytes, rt);
}

}

BOOST_AUTO_TEST_SUITE(block_release_codec)

BOOST_AUTO_TEST_CASE(release_free_body_is_byte_identical_to_pre_bridge_in) {
  BlockBody bb;
  bb.coinbase.push_back({5000, W(0x11)});
  const auto bytes = SerializeBlockBody(bb);

  BOOST_CHECK_EQUAL(bytes.size(), 1u + 8u + 48u + 4u + 4u);

  BlockBody rt;
  BOOST_REQUIRE(DeserializeBlockBody(bytes, rt));
  BOOST_CHECK(rt.releases.empty());
  BOOST_CHECK(rt.witnesses.empty());
}

BOOST_AUTO_TEST_CASE(a_release_without_its_witness_is_rejected) {
  auto bytes = SerializeBlockBody(WithReleaseAndWitness());
  {
    BlockBody ok;
    BOOST_REQUIRE_MESSAGE(DeserializeBlockBody(bytes, ok), "the canonical body must parse");
  }
  // n_witnesses == 0 also leaves the release uncovered, so the coverage rule rejects this body too;
  // the zero-count check can never be the only one that fires.
  const size_t wit_count_off = (1 + 8 + 48 + 4 + 4 + 4) + (48 + 8 + 48 + 48 + 4);
  BOOST_REQUIRE(wit_count_off + 4 <= bytes.size());
  bytes.resize(wit_count_off);
  bytes.insert(bytes.end(), {0x00, 0x00, 0x00, 0x00});
  BlockBody rt;
  BOOST_CHECK_MESSAGE(
      !DeserializeBlockBody(bytes, rt),
      "a release with no proof must be refused — the fold would have nothing to verify in-circuit, so the "
      "body is unprovable regardless and accepting it only moves the failure further from its cause");
}

BOOST_AUTO_TEST_CASE(releases_with_witness_round_trip) {
  auto bb = WithOneRelease();
  bb.witnesses.push_back(OneWitness());
  BlockBody rt;
  BOOST_REQUIRE(DeserializeBlockBody(SerializeBlockBody(bb), rt));
  BOOST_REQUIRE_EQUAL(rt.witnesses.size(), 1u);
  BOOST_CHECK(rt.witnesses[0].proof == bb.witnesses[0].proof);
  BOOST_CHECK(rt.witnesses[0].vk == bb.witnesses[0].vk);
  BOOST_CHECK(rt.witnesses[0].params[specie::tx::pw::CFG] == bb.witnesses[0].params[specie::tx::pw::CFG]);
}

BOOST_AUTO_TEST_CASE(release_index_round_trips_and_sits_after_the_release_statement) {
  auto bb = WithReleaseAndWitness();
  bb.releases[0].index = 0x0A0B0C0Du;
  const auto bytes = SerializeBlockBody(bb);

  const size_t idx_off = (1 + 8 + 48) + 4 + 4 + 4 + (48 + 8 + 48 + 48);
  BOOST_REQUIRE(bytes.size() >= idx_off + 4);
  uint32_t on_wire = 0;
  for (int i = 0; i < 4; ++i)
    on_wire |= static_cast<uint32_t>(bytes[idx_off + i]) << (8 * i);
  BOOST_CHECK_EQUAL(on_wire, 0x0A0B0C0Du);

  BlockBody rt;
  BOOST_REQUIRE(DeserializeBlockBody(bytes, rt));
  BOOST_REQUIRE_EQUAL(rt.releases.size(), 1u);
  BOOST_CHECK_EQUAL(rt.releases[0].index, 0x0A0B0C0Du);
  BOOST_CHECK_MESSAGE(SerializeBlockBody(rt) == bytes, "canonical re-encode is byte-identical (release idx preserved)");
}

BOOST_AUTO_TEST_CASE(release_index_capacity_boundary_is_enforced_at_parse) {
  constexpr uint32_t CAP = uint32_t{1} << 30;
  BlockBody rt;
  {
    auto bb = WithReleaseAndWitness();
    bb.releases[0].index = CAP - 1;
    BOOST_CHECK_MESSAGE(DeserializeBlockBody(SerializeBlockBody(bb), rt), "release idx == CAPACITY-1 is valid");
  }
  {
    auto bb = WithReleaseAndWitness();
    bb.releases[0].index = CAP;
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(SerializeBlockBody(bb), rt), "release idx == CAPACITY rejected at parse");
  }
}

BOOST_AUTO_TEST_CASE(release_net_ceiling_is_enforced_at_parse) {
  const uint64_t ceiling = static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS);
  BlockBody rt;
  {
    auto bb = WithReleaseAndWitness();
    bb.releases[0].gross = ceiling;
    BOOST_CHECK_MESSAGE(DeserializeBlockBody(SerializeBlockBody(bb), rt),
                        "gross == MAX_RELEASE_AMOUNT_UNITS is the largest provable release and parses");
  }
  {
    auto bb = WithReleaseAndWitness();
    bb.releases[0].gross = ceiling + 1;
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(SerializeBlockBody(bb), rt),
                        "gross > MAX_RELEASE_AMOUNT_UNITS is refused at parse");
  }
}

BOOST_AUTO_TEST_CASE(explicitly_empty_release_section_is_rejected) {
  BlockBody bb;
  bb.coinbase.push_back({5000, W(0x11)});
  auto bytes = SerializeBlockBody(bb);
  bytes.insert(bytes.end(), {0x00, 0x00, 0x00, 0x00});
  BlockBody rt;
  BOOST_CHECK_MESSAGE(
      !DeserializeBlockBody(bytes, rt),
      "n_releases=0 must be REFUSED — absence is the canonical spelling of 'no releases', and accepting "
      "both gives one logical block two payloadRoots");
}

BOOST_AUTO_TEST_CASE(a_truncated_witness_section_is_rejected) {
  auto bytes = SerializeBlockBody(WithReleaseAndWitness());
  bytes.resize(bytes.size() - 4);
  BlockBody rt;
  BOOST_CHECK(!DeserializeBlockBody(bytes, rt));
}

BOOST_AUTO_TEST_CASE(witness_count_must_match_release_count) {
  // Two releases covered by two witnesses of one release each. Raising the second b_cnt to 2 leaves every
  // field in range and breaks only coverage; the control keeps coverage with a different split.
  const auto bb = WithReleases(2, {1, 1});
  auto bytes = SerializeBlockBody(bb);
  const Layout L(bb, bytes);
  BOOST_REQUIRE_MESSAGE(Parses(bytes), "the canonical body must parse");

  auto over = bytes;
  PutU32(over, L.wit[1], 2);
  BOOST_CHECK_MESSAGE(!Parses(over), "witnesses covering 3 releases in a 2-release body are malformed");

  const auto one = WithReleases(2, {2});
  BOOST_CHECK_MESSAGE(Parses(SerializeBlockBody(one)), "one witness covering both releases is a legal split");
}

BOOST_AUTO_TEST_CASE(release_count_beyond_K_is_rejected) {
  auto bytes = SerializeBlockBody(WithReleaseAndWitness());
  const size_t nrel_off = 1 + 8 + 48 + 4 + 4;
  const uint32_t over_k = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS) + 1;
  for (int i = 0; i < 4; ++i)
    bytes[nrel_off + i] = static_cast<uint8_t>((over_k >> (8 * i)) & 0xFF);
  BlockBody rt;
  BOOST_CHECK_MESSAGE(
      !DeserializeBlockBody(bytes, rt),
      "more than MAX_BRIDGE_PROOFS releases must be refused at parse — K is the fold's in-circuit verify "
      "budget, so a block claiming more than K could never be proven");

  // The patched count above also fails on the missing records. A fully backed K+1 body, covered by
  // witnesses {K, 1}, is otherwise well formed, so only the count cap can reject it.
  const auto k1 = WithReleases(over_k, {over_k - 1, 1});
  const auto k1_bytes = SerializeBlockBody(k1);
  const Layout L(k1, k1_bytes);
  BOOST_CHECK_MESSAGE(!Parses(k1_bytes), "a fully backed body of K+1 releases is refused");
  BOOST_CHECK_MESSAGE(Parses(SerializeBlockBody(WithReleases(over_k - 1, {over_k - 2, 1}))),
                      "the same shape with K releases parses (control)");
}

BOOST_AUTO_TEST_CASE(non_canonical_release_word_is_rejected) {
  const auto bb = WithReleaseAndWitness();
  auto bytes = SerializeBlockBody(bb);
  const Layout L(bb, bytes);
  BOOST_REQUIRE_MESSAGE(Parses(bytes), "the canonical body must parse");
  const size_t nf_off = L.rel[0] + Layout::kNfInRel;

  auto bad = bytes;
  PutU32(bad, nf_off, 0xFFFFFFFFu);
  BOOST_CHECK_MESSAGE(!Parses(bad), "a non-canonical nf must be refused, exactly as tx words are");

  auto ok = bytes;
  PutU32(ok, nf_off, 1);
  BOOST_CHECK_MESSAGE(Parses(ok), "the same limb with a canonical value parses (control)");
}

BOOST_AUTO_TEST_CASE(non_canonical_chain_id_dest_and_witness_params_are_rejected) {
  const auto bb = WithReleases(2, {2});
  const auto bytes = SerializeBlockBody(bb);
  const Layout L(bb, bytes);
  BOOST_REQUIRE_MESSAGE(Parses(bytes), "the canonical body must parse");
  // Release record: chain_id at +0, gross at +48, dest at +56, nf at +104. A limb of 0xFFFFFFFF is
  // above the field modulus.
  for (size_t r = 0; r < 2; ++r) {
    for (size_t off : {size_t{0}, size_t{56}, size_t{104}}) {
      for (size_t limb : {size_t{0}, size_t{11}}) {
        auto bad = bytes;
        PutU32(bad, L.rel[r] + off + 4 * limb, 0xFFFFFFFFu);
        BOOST_CHECK_MESSAGE(!Parses(bad),
                            "release " << r << " word at +" << off << " limb " << limb
                                       << " with a non-canonical value is refused");
      }
    }
  }
  const auto& w0 = bb.witnesses[0];
  const size_t params_off = L.wit[0] + 4 + 4 + w0.proof.size() + 4 + w0.vk.size();
  for (size_t k = 0; k < specie::tx::pw::COUNT; ++k) {
    auto bad = bytes;
    PutU32(bad, params_off + k * sizeof(Word), 0xFFFFFFFFu);
    BOOST_CHECK_MESSAGE(!Parses(bad), "witness param word " << k << " with a non-canonical limb is refused");
    auto ok = bytes;
    PutU32(ok, params_off + k * sizeof(Word), 7);
    BOOST_CHECK_MESSAGE(Parses(ok), "witness param word " << k << " with a canonical limb parses (control)");
  }
}

BOOST_AUTO_TEST_CASE(trailing_bytes_after_the_sections_are_rejected) {
  auto bb = WithOneRelease();
  bb.witnesses.push_back(OneWitness());
  auto bytes = SerializeBlockBody(bb);
  bytes.push_back(0x00);
  BlockBody rt;
  BOOST_CHECK(!DeserializeBlockBody(bytes, rt));
}

BOOST_AUTO_TEST_CASE(oversized_proof_length_is_rejected_before_allocating) {
  const auto bb = WithReleaseAndWitness();
  auto bytes = SerializeBlockBody(bb);
  const Layout L(bb, bytes);
  BOOST_REQUIRE_EQUAL(GetU32(bytes, L.proof_len(0)), bb.witnesses[0].proof.size());
  BOOST_REQUIRE_MESSAGE(Parses(bytes), "the canonical body must parse");

  auto bad = bytes;
  PutU32(bad, L.proof_len(0), static_cast<uint32_t>(MAX_RELEASE_PROOF_BYTES) + 1);
  BOOST_CHECK_MESSAGE(
      !Parses(bad),
      "a proof_len over the ceiling must be refused on the claim — the body is only a few hundred bytes, "
      "so honouring it would be a large allocation driven by a peer-supplied number");
}

BOOST_AUTO_TEST_CASE(proof_len_at_ceiling_with_short_body_is_refused_before_resize) {
  const auto bb = WithReleaseAndWitness();
  auto bytes = SerializeBlockBody(bb);
  const Layout L(bb, bytes);
  BOOST_REQUIRE_EQUAL(GetU32(bytes, L.proof_len(0)), bb.witnesses[0].proof.size());
  BOOST_REQUIRE_MESSAGE(Parses(bytes), "the canonical body must parse");

  auto bad = bytes;
  PutU32(bad, L.proof_len(0), static_cast<uint32_t>(MAX_RELEASE_PROOF_BYTES));
  BOOST_CHECK_MESSAGE(
      !Parses(bad),
      "proof_len == MAX with a body shorter than MAX must be refused BEFORE the resize (no alloc on a truncated body)");
}

BOOST_AUTO_TEST_CASE(proof_length_ceiling_is_isolated_with_a_fully_backed_body) {
  {
    auto bb = WithOneRelease();
    ReleaseWitness w = OneWitness();
    w.proof.assign(MAX_RELEASE_PROOF_BYTES, 0xAB);
    bb.witnesses.push_back(w);
    BlockBody rt;
    BOOST_CHECK_MESSAGE(DeserializeBlockBody(SerializeBlockBody(bb), rt),
                        "a fully-backed proof at exactly MAX_RELEASE_PROOF_BYTES must PARSE (boundary acceptance)");
    BOOST_REQUIRE_EQUAL(rt.witnesses.size(), 1u);
    BOOST_CHECK_EQUAL(rt.witnesses[0].proof.size(), static_cast<size_t>(MAX_RELEASE_PROOF_BYTES));
  }
  {
    auto bb = WithOneRelease();
    ReleaseWitness w = OneWitness();
    w.proof.assign(MAX_RELEASE_PROOF_BYTES + 1, 0xAB);
    bb.witnesses.push_back(w);
    BlockBody rt;
    BOOST_CHECK_MESSAGE(
        !DeserializeBlockBody(SerializeBlockBody(bb), rt),
        "a fully-backed proof at MAX+1 must be REJECTED by the proof ceiling alone (not the backing guard)");
  }
}

BOOST_AUTO_TEST_CASE(vk_length_ceiling_is_isolated_with_a_fully_backed_body) {
  {
    auto bb = WithOneRelease();
    ReleaseWitness w = OneWitness();
    w.vk.assign(MAX_RELEASE_VK_BYTES, 0xCD);
    bb.witnesses.push_back(w);
    BlockBody rt;
    BOOST_CHECK_MESSAGE(DeserializeBlockBody(SerializeBlockBody(bb), rt),
                        "a fully-backed vk at exactly MAX_RELEASE_VK_BYTES must PARSE (boundary acceptance)");
    BOOST_REQUIRE_EQUAL(rt.witnesses.size(), 1u);
    BOOST_CHECK_EQUAL(rt.witnesses[0].vk.size(), static_cast<size_t>(MAX_RELEASE_VK_BYTES));
  }
  {
    auto bb = WithOneRelease();
    ReleaseWitness w = OneWitness();
    w.vk.assign(MAX_RELEASE_VK_BYTES + 1, 0xCD);
    bb.witnesses.push_back(w);
    BlockBody rt;
    BOOST_CHECK_MESSAGE(!DeserializeBlockBody(SerializeBlockBody(bb), rt),
                        "a fully-backed vk at MAX+1 must be REJECTED by the vk ceiling alone (not the backing guard)");
  }
}

BOOST_AUTO_TEST_CASE(k_releases_in_up_to_m_batches_round_trip) {
  const uint32_t K = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  const uint32_t M = static_cast<uint32_t>(specie::consensus::MAX_RELEASE_BATCHES);
  BOOST_REQUIRE_EQUAL(K, 32u);
  BOOST_REQUIRE_EQUAL(M, 4u);
  for (const std::vector<uint32_t>& split : {std::vector<uint32_t>{32}, {8, 8, 8, 8}, {29, 1, 1, 1}, {16, 16}}) {
    const auto bb = WithReleases(K, split);
    const auto bytes = SerializeBlockBody(bb);
    const Layout L(bb, bytes);
    BlockBody rt;
    BOOST_REQUIRE_MESSAGE(DeserializeBlockBody(bytes, rt), split.size() << " batches covering K releases must parse");
    BOOST_CHECK_EQUAL(rt.releases.size(), K);
    BOOST_REQUIRE_EQUAL(rt.witnesses.size(), split.size());
    for (size_t i = 0; i < split.size(); ++i)
      BOOST_CHECK_EQUAL(rt.witnesses[i].b_cnt, split[i]);
    BOOST_CHECK_MESSAGE(SerializeBlockBody(rt) == bytes, "the K-release body re-encodes byte for byte");
  }
}

BOOST_AUTO_TEST_CASE(more_than_m_batches_is_refused) {
  // The serializer refuses to write M+1 witnesses, so the last record is split in two on the wire. The
  // control applies the same split to M-1 witnesses and must give exactly the canonical M-witness body.
  auto split_last = [](const BlockBody& bb) {
    auto bytes = SerializeBlockBody(bb);
    const Layout L(bb, bytes);
    const uint32_t last = bb.witnesses.back().b_cnt;
    std::vector<uint8_t> tail(bytes.begin() + static_cast<std::ptrdiff_t>(L.wit.back()), bytes.end());
    PutU32(bytes, L.wit.back(), last / 2);
    PutU32(tail, 0, last - last / 2);
    bytes.insert(bytes.end(), tail.begin(), tail.end());
    PutU32(bytes, L.n_wit_off, static_cast<uint32_t>(bb.witnesses.size() + 1));
    return bytes;
  };
  BOOST_CHECK_MESSAGE(split_last(WithReleases(32, {8, 8, 16})) == SerializeBlockBody(WithReleases(32, {8, 8, 8, 8})),
                      "splitting the last of 3 witnesses gives the canonical 4-witness body (control)");
  BOOST_CHECK_MESSAGE(!Parses(split_last(WithReleases(32, {8, 8, 8, 8}))),
                      "five release batches exceed MAX_RELEASE_BATCHES and must be refused");
}

BOOST_AUTO_TEST_CASE(batch_coverage_must_equal_the_release_count_at_k) {
  const auto bb = WithReleases(32, {8, 8, 8, 8});
  const auto bytes = SerializeBlockBody(bb);
  const Layout L(bb, bytes);
  BOOST_REQUIRE(Parses(bytes));

  auto short_by_one = bytes;
  PutU32(short_by_one, L.wit[3], 7);
  BOOST_CHECK_MESSAGE(!Parses(short_by_one), "witnesses covering 31 of 32 releases are refused");

  auto over_by_one = bytes;
  PutU32(over_by_one, L.wit[3], 9);
  BOOST_CHECK_MESSAGE(!Parses(over_by_one), "witnesses covering 33 of 32 releases are refused");

  auto moved = bytes;
  PutU32(moved, L.wit[0], 9);
  PutU32(moved, L.wit[3], 7);
  BOOST_CHECK_MESSAGE(Parses(moved), "moving one release between batches keeps coverage and parses (control)");
}

BOOST_AUTO_TEST_CASE(an_empty_batch_witness_is_refused) {
  // {0, 16, 8, 8} covers all 32 releases, so only the b_cnt >= 1 rule rejects it; without the rule an
  // empty witness would be a second encoding of the same block. A b_cnt above K cannot be isolated the
  // same way (it would also break coverage, as at most K releases exist), so that check is a backstop.
  const auto bb = WithReleases(32, {8, 8, 8, 8});
  const auto bytes = SerializeBlockBody(bb);
  const Layout L(bb, bytes);

  auto empty = bytes;
  PutU32(empty, L.wit[0], 0);
  PutU32(empty, L.wit[1], 16);
  BOOST_CHECK_MESSAGE(!Parses(empty), "a batch witness covering no release is refused");

  auto control = bytes;
  PutU32(control, L.wit[0], 1);
  PutU32(control, L.wit[1], 15);
  BOOST_CHECK_MESSAGE(Parses(control), "the same body with b_cnt {1, 15, 8, 8} parses (control)");

  const auto single = WithReleases(32, {32});
  auto over_k = SerializeBlockBody(single);
  PutU32(over_k, Layout(single, over_k).wit[0], 33);
  BOOST_CHECK_MESSAGE(!Parses(over_k), "a b_cnt above K is refused");
}

BOOST_AUTO_TEST_SUITE_END()
