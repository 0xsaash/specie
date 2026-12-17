// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the unplaced release-batch wire codec, ABI adapters, and CheckRelease.
// SerializeUnplaced / DeserializeUnplaced round-trip a batch, ComputeBatchId is
// stable, and the parser rejects a trailing byte, a truncated buffer, a buffer
// over MAX_RELEASE_BATCH_WIRE_BYTES (791,548), b_cnt of 0 or 33, empty proof
// or vk, and a non-canonical Word. Gross above the release cap or above 2^32-1
// still decodes, so later checks can emit AmountLimitExceeded vs AmountRange. The wire layout is
// pinned against hand-built bytes, every Word field is checked for canonical limbs, and the proof
// and vk caps and the wire ceiling are checked at the cap and one past it.
// EncodeAbiReleases writes placeholder index 0; ToPlacedReleases stamps slot
// indexes; FromPlacedSlice recovers the same batch id. A block body with two
// witnesses covering three releases round-trips, and payloadRoot matches.
// CheckRelease applies the height-dependent fee and the gross-cap / range bounds.
#include <tx/release_batch.hpp>
#include <tx/transaction.hpp>
#include <ledger/payload_root.hpp>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/payload.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <string>
#include <vector>

using namespace specie::tx;

namespace {

Word CanonWord(uint8_t seed) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

Word NonCanonWord() {
  Word w = CanonWord(0x01);
  w[0] = 0x01;
  w[1] = 0x00;
  w[2] = 0x00;
  w[3] = 0x7F;
  return w;
}

ReleaseBatch MakeSampleBatch(uint32_t count, uint8_t seed) {
  ReleaseBatch b;
  for (uint32_t i = 0; i < count; ++i) {
    b.records.push_back(UnplacedBurnRecord{
        CanonWord(seed),
        static_cast<uint64_t>(specie::consensus::MIN_LOCK_AMOUNT_UNITS) + 1000u * i,
        CanonWord(static_cast<uint8_t>(seed + 10 + i)),
        CanonWord(static_cast<uint8_t>(seed + 50 + i)),
    });
  }
  b.witness.b_cnt = count;
  b.witness.proof = std::vector<uint8_t>(48, static_cast<uint8_t>(seed ^ 0xA5));
  b.witness.vk = std::vector<uint8_t>(24, static_cast<uint8_t>(seed ^ 0x5A));
  for (size_t i = 0; i < pw::COUNT; ++i) {
    b.witness.params[i] = CanonWord(static_cast<uint8_t>(seed + 100 + i));
  }
  return b;
}

}

BOOST_AUTO_TEST_SUITE(release_batch_codec_tests)

BOOST_AUTO_TEST_CASE(unplaced_roundtrip_and_boundaries) {
  BOOST_CHECK_EQUAL(MAX_RELEASE_PROOF_BYTES, 1u << 19);
  BOOST_CHECK_EQUAL(MAX_RELEASE_BATCH_WIRE_BYTES, 791548u);

  const ReleaseBatch b = MakeSampleBatch(3, 0x11);
  const auto raw = SerializeUnplaced(b);
  BOOST_CHECK_EQUAL(raw.size(), 4u + 3u * 152u + 4u + 48u + 4u + 24u + 5u * 48u);

  ReleaseBatch decoded;
  BOOST_REQUIRE(DeserializeUnplaced(raw, decoded));
  BOOST_CHECK_EQUAL(decoded.records.size(), 3u);
  BOOST_CHECK_EQUAL(decoded.witness.b_cnt, 3u);
  BOOST_CHECK(decoded.witness.proof == b.witness.proof);
  BOOST_CHECK(decoded.witness.vk == b.witness.vk);
  BOOST_CHECK(ComputeBatchId(raw) == ComputeBatchId(decoded));

  {
    auto trail = raw;
    trail.push_back(0x00);
    ReleaseBatch out;
    BOOST_CHECK(!DeserializeUnplaced(trail, out));
  }

  {
    std::vector<uint8_t> trunc(raw.begin(), raw.end() - 1);
    ReleaseBatch out;
    BOOST_CHECK(!DeserializeUnplaced(trunc, out));
  }

  {
    // This buffer also fails on its zero count; the ceiling itself is checked with a valid
    // maximum-size batch in proof_and_vk_caps_and_the_wire_ceiling.
    std::vector<uint8_t> huge(MAX_RELEASE_BATCH_WIRE_BYTES + 1, 0x00);
    ReleaseBatch out;
    BOOST_CHECK(!DeserializeUnplaced(huge, out));
  }

  {
    auto zero = MakeSampleBatch(0, 0x20);
    ReleaseBatch out;
    BOOST_CHECK(!DeserializeUnplaced(SerializeUnplaced(zero), out));
    auto over = MakeSampleBatch(33, 0x20);
    BOOST_CHECK(!DeserializeUnplaced(SerializeUnplaced(over), out));
    // Every size up to K is accepted, K itself included.
    for (size_t n : {size_t{1}, size_t{31}, size_t{32}}) {
      const auto ok = MakeSampleBatch(n, 0x21);
      ReleaseBatch got;
      BOOST_REQUIRE_MESSAGE(DeserializeUnplaced(SerializeUnplaced(ok), got), "a batch of " << n << " records parses");
      BOOST_CHECK_EQUAL(got.records.size(), n);
      BOOST_CHECK_EQUAL(got.witness.b_cnt, n);
      BOOST_CHECK(SerializeUnplaced(got) == SerializeUnplaced(ok));
    }
  }

  {
    auto over_cap = MakeSampleBatch(1, 0x30);
    over_cap.records[0].gross = static_cast<uint64_t>(specie::consensus::MAX_RELEASE_AMOUNT_UNITS) + 1u;
    ReleaseBatch out;
    BOOST_REQUIRE(DeserializeUnplaced(SerializeUnplaced(over_cap), out));
    BOOST_CHECK_EQUAL(out.records[0].gross, over_cap.records[0].gross);

    auto over_u32 = MakeSampleBatch(1, 0x30);
    over_u32.records[0].gross = (1ULL << 32);
    ReleaseBatch out2;
    BOOST_REQUIRE(DeserializeUnplaced(SerializeUnplaced(over_u32), out2));
    BOOST_CHECK_EQUAL(out2.records[0].gross, over_u32.records[0].gross);
  }

  {
    auto no_proof = MakeSampleBatch(1, 0x31);
    no_proof.witness.proof.clear();
    ReleaseBatch out;
    BOOST_CHECK(!DeserializeUnplaced(SerializeUnplaced(no_proof), out));

    auto no_vk = MakeSampleBatch(1, 0x32);
    no_vk.witness.vk.clear();
    BOOST_CHECK(!DeserializeUnplaced(SerializeUnplaced(no_vk), out));
  }

  {
    auto bad_nf = MakeSampleBatch(1, 0x33);
    bad_nf.records[0].nf = NonCanonWord();
    ReleaseBatch out;
    BOOST_CHECK(!DeserializeUnplaced(SerializeUnplaced(bad_nf), out));

    auto bad_pw = MakeSampleBatch(1, 0x34);
    bad_pw.witness.params[pw::BURN_CONTRACT] = NonCanonWord();
    BOOST_CHECK(!DeserializeUnplaced(SerializeUnplaced(bad_pw), out));
  }
}

// Pins the wire layout field by field against bytes built here, so a field reorder that the
// symmetric round trip would hide is caught, and checks every decoded field.
BOOST_AUTO_TEST_CASE(unplaced_wire_layout_and_every_decoded_field) {
  const ReleaseBatch b = MakeSampleBatch(2, 0x15);
  const auto raw = SerializeUnplaced(b);

  std::vector<uint8_t> want;
  auto put32 = [&](uint32_t v) {
    for (int i = 0; i < 4; ++i)
      want.push_back(static_cast<uint8_t>(v >> (8 * i)));
  };
  auto put64 = [&](uint64_t v) {
    for (int i = 0; i < 8; ++i)
      want.push_back(static_cast<uint8_t>(v >> (8 * i)));
  };
  auto putw = [&](const Word& w) { want.insert(want.end(), w.begin(), w.end()); };
  put32(2);
  for (const auto& r : b.records) {
    putw(r.chain_id);
    put64(r.gross);
    putw(r.dest);
    putw(r.nf);
  }
  put32(static_cast<uint32_t>(b.witness.proof.size()));
  want.insert(want.end(), b.witness.proof.begin(), b.witness.proof.end());
  put32(static_cast<uint32_t>(b.witness.vk.size()));
  want.insert(want.end(), b.witness.vk.begin(), b.witness.vk.end());
  for (const auto& w : b.witness.params)
    putw(w);
  BOOST_CHECK_MESSAGE(raw == want,
                      "the unplaced encoding is count, records (chain_id, gross, dest, nf), proof, vk, params");

  ReleaseBatch got;
  BOOST_REQUIRE(DeserializeUnplaced(want, got));
  BOOST_REQUIRE_EQUAL(got.records.size(), 2u);
  for (size_t i = 0; i < 2; ++i) {
    BOOST_CHECK(got.records[i].chain_id == b.records[i].chain_id);
    BOOST_CHECK_EQUAL(got.records[i].gross, b.records[i].gross);
    BOOST_CHECK(got.records[i].dest == b.records[i].dest);
    BOOST_CHECK(got.records[i].nf == b.records[i].nf);
  }
  for (size_t k = 0; k < pw::COUNT; ++k)
    BOOST_CHECK_MESSAGE(got.witness.params[k] == b.witness.params[k], "param word " << k << " decodes");
  BOOST_CHECK(ComputeBatchId(got) == ComputeBatchId(want));
  BOOST_CHECK(ComputeBatchId(got) != ComputeBatchId(MakeSampleBatch(2, 0x16)));
}

// Every Word field is checked for canonical limbs, each on its own.
BOOST_AUTO_TEST_CASE(non_canonical_word_rejected_in_every_field) {
  ReleaseBatch out;
  BOOST_REQUIRE(DeserializeUnplaced(SerializeUnplaced(MakeSampleBatch(2, 0x35)), out));
  for (int field = 0; field < 3; ++field) {
    for (size_t rec = 0; rec < 2; ++rec) {
      auto b = MakeSampleBatch(2, 0x35);
      Word& w = field == 0 ? b.records[rec].chain_id : field == 1 ? b.records[rec].dest : b.records[rec].nf;
      w = NonCanonWord();
      BOOST_CHECK_MESSAGE(!DeserializeUnplaced(SerializeUnplaced(b), out),
                          "record " << rec << " field " << field << " with a non-canonical limb is refused");
    }
  }
  for (size_t k = 0; k < pw::COUNT; ++k) {
    auto b = MakeSampleBatch(1, 0x36);
    b.witness.params[k] = NonCanonWord();
    BOOST_CHECK_MESSAGE(!DeserializeUnplaced(SerializeUnplaced(b), out),
                        "non-canonical param word " << k << " is refused");
  }
}

// Proof and vk length caps at exactly the cap and cap+1, each with the rest of the batch small, so
// only the field cap can reject. A full 32-record batch at both caps is exactly the wire ceiling
// and parses; one more byte is refused (the ceiling check and the trailing-byte check both catch it,
// since no valid batch is longer than the ceiling).
BOOST_AUTO_TEST_CASE(proof_and_vk_caps_and_the_wire_ceiling) {
  ReleaseBatch out;
  {
    auto b = MakeSampleBatch(1, 0x37);
    b.witness.proof.assign(MAX_RELEASE_PROOF_BYTES, 0x11);
    BOOST_CHECK_MESSAGE(DeserializeUnplaced(SerializeUnplaced(b), out), "proof at the cap parses");
    BOOST_CHECK_EQUAL(out.witness.proof.size(), MAX_RELEASE_PROOF_BYTES);
    b.witness.proof.push_back(0x11);
    BOOST_CHECK_MESSAGE(!DeserializeUnplaced(SerializeUnplaced(b), out), "proof at cap+1 is refused");
  }
  {
    auto b = MakeSampleBatch(1, 0x38);
    b.witness.vk.assign(MAX_RELEASE_VK_BYTES, 0x22);
    BOOST_CHECK_MESSAGE(DeserializeUnplaced(SerializeUnplaced(b), out), "vk at the cap parses");
    BOOST_CHECK_EQUAL(out.witness.vk.size(), MAX_RELEASE_VK_BYTES);
    b.witness.vk.push_back(0x22);
    BOOST_CHECK_MESSAGE(!DeserializeUnplaced(SerializeUnplaced(b), out), "vk at cap+1 is refused");
  }
  {
    auto b = MakeSampleBatch(32, 0x39);
    b.witness.proof.assign(MAX_RELEASE_PROOF_BYTES, 0x33);
    b.witness.vk.assign(MAX_RELEASE_VK_BYTES, 0x44);
    auto raw = SerializeUnplaced(b);
    BOOST_REQUIRE_EQUAL(raw.size(), MAX_RELEASE_BATCH_WIRE_BYTES);
    BOOST_CHECK_MESSAGE(DeserializeUnplaced(raw, out),
                        "the largest valid batch is exactly the wire ceiling and parses");
    raw.push_back(0x00);
    BOOST_CHECK_MESSAGE(!DeserializeUnplaced(raw, out), "one byte over the wire ceiling is refused");
  }
  {
    // A claimed length larger than the remaining buffer is refused without reading past the end.
    auto raw = SerializeUnplaced(MakeSampleBatch(1, 0x3A));
    const size_t plen_off = 4 + 152;
    raw[plen_off] = 0x00;
    raw[plen_off + 1] = 0x00;
    raw[plen_off + 2] = 0x01;
    raw[plen_off + 3] = 0x00;
    BOOST_CHECK(!DeserializeUnplaced(raw, out));
  }
}

BOOST_AUTO_TEST_CASE(abi_adapter_and_placement_roundtrip) {
  const ReleaseBatch b = MakeSampleBatch(2, 0x41);
  const auto abi_unplaced = EncodeAbiReleases(b.records);
  BOOST_REQUIRE_EQUAL(abi_unplaced.size(), 4u + 2u * 156u);
  for (size_t j = 0; j < 2; ++j) {
    const size_t off = 4u + j * 156u + 152u;
    BOOST_CHECK_EQUAL(abi_unplaced[off + 0], 0u);
    BOOST_CHECK_EQUAL(abi_unplaced[off + 1], 0u);
    BOOST_CHECK_EQUAL(abi_unplaced[off + 2], 0u);
    BOOST_CHECK_EQUAL(abi_unplaced[off + 3], 0u);
  }

  const std::array<uint32_t, 2> slots{17u, 42u};
  const auto placed = ToPlacedReleases(b, slots);
  BOOST_REQUIRE_EQUAL(placed.size(), 2u);
  BOOST_CHECK_EQUAL(placed[0].index, 17u);
  BOOST_CHECK_EQUAL(placed[1].index, 42u);

  const auto abi_placed = EncodePlacedAbiReleases(placed);
  BOOST_REQUIRE_EQUAL(abi_placed.size(), 4u + 2u * 156u);
  BOOST_CHECK_EQUAL(abi_placed[4u + 152u], 17u);
  BOOST_CHECK_EQUAL(abi_placed[4u + 156u + 152u], 42u);

  const ReleaseBatch recovered = FromPlacedSlice(placed, b.witness);
  BOOST_CHECK(ComputeBatchId(recovered) == ComputeBatchId(b));
}

BOOST_AUTO_TEST_CASE(block_body_multi_batch_and_payload_root) {
  const ReleaseBatch b1 = MakeSampleBatch(1, 0x51);
  const ReleaseBatch b2 = MakeSampleBatch(2, 0x61);
  const std::array<uint32_t, 1> s1{5u};
  const std::array<uint32_t, 2> s2{9u, 12u};

  BlockBody bb;
  bb.coinbase.push_back({50000000u, CanonWord(0x02)});
  for (const auto& r : ToPlacedReleases(b1, s1))
    bb.releases.push_back(r);
  for (const auto& r : ToPlacedReleases(b2, s2))
    bb.releases.push_back(r);
  bb.witnesses.push_back(b1.witness);
  bb.witnesses.push_back(b2.witness);

  const auto wire = SerializeBlockBody(bb);
  BlockBody rt;
  BOOST_REQUIRE(DeserializeBlockBody(wire, rt));
  BOOST_REQUIRE_EQUAL(rt.releases.size(), 3u);
  BOOST_REQUIRE_EQUAL(rt.witnesses.size(), 2u);
  BOOST_CHECK_EQUAL(rt.witnesses[0].b_cnt, 1u);
  BOOST_CHECK_EQUAL(rt.witnesses[1].b_cnt, 2u);

  const auto root_a = specie::ledger::ComputePayloadRoot(rt);
  std::vector<std::vector<uint8_t>> manual_leaves;
  {
    const auto cb_body = SerializeBlockBody(BlockBody{rt.coinbase, {}});
    manual_leaves.emplace_back(cb_body.begin(), cb_body.end() - BODY_MATURED_COUNT_BYTES - BODY_TXCOUNT_BYTES);
  }
  manual_leaves.push_back(specie::ledger::MaturedLeaf(rt));
  manual_leaves.push_back(specie::ledger::ReleaseLeaf(rt.releases[0], rt.witnesses[0]));
  manual_leaves.push_back(specie::ledger::ReleaseLeaf(rt.releases[1], rt.witnesses[1]));
  manual_leaves.push_back(specie::ledger::ReleaseLeaf(rt.releases[2], rt.witnesses[1]));
  BOOST_CHECK(root_a == specie_payload::payload_root(manual_leaves));
}

BOOST_AUTO_TEST_CASE(check_release_fee_and_bounds) {
  using namespace specie::consensus;
  BlockRelease r;
  r.chain_id = CanonWord(0x71);
  r.dest = CanonWord(0x72);
  r.nf = CanonWord(0x73);
  ReleaseEffect eff;

  const uint64_t h_term = 11ull * static_cast<uint64_t>(HALVING_INTERVAL_BLOCKS);
  r.gross = 21084;
  BOOST_CHECK(CheckRelease(r, h_term, eff) == ReleaseGateError::Ok);
  BOOST_CHECK_EQUAL(eff.fee, 84u);
  BOOST_CHECK_EQUAL(eff.net, 21000u);

  r.gross = 21083;
  BOOST_CHECK(CheckRelease(r, h_term, eff) == ReleaseGateError::BelowFee);

  r.gross = 21084;
  BOOST_CHECK(CheckRelease(r, 10, eff) == ReleaseGateError::Ok);
  BOOST_CHECK_EQUAL(eff.fee, 16u);
  BOOST_CHECK_EQUAL(eff.net, 21068u);

  r.gross = static_cast<uint64_t>(MAX_RELEASE_AMOUNT_UNITS);
  BOOST_CHECK(CheckRelease(r, h_term, eff) == ReleaseGateError::Ok);
  r.gross = static_cast<uint64_t>(MAX_RELEASE_AMOUNT_UNITS) + 1u;
  BOOST_CHECK(CheckRelease(r, h_term, eff) == ReleaseGateError::AmountLimitExceeded);
  r.gross = static_cast<uint64_t>(specie::consensus::A_MAX) + 1u;
  BOOST_CHECK(CheckRelease(r, h_term, eff) == ReleaseGateError::AmountRange);
}

// The relayer's encode_unplaced pins the same batch (relayer/src/wire.rs, computed independently): equal
// batch ids mean the relayer and node encodings agree byte for byte.
BOOST_AUTO_TEST_CASE(relayer_cross_vector_batch_id) {
  ReleaseBatch b;
  b.records.push_back(UnplacedBurnRecord{CanonWord(0x10), 0x0102030405060708ULL, CanonWord(0x20), CanonWord(0x30)});
  b.records.push_back(UnplacedBurnRecord{CanonWord(0x40), 42, CanonWord(0x50), CanonWord(0x60)});
  b.witness.b_cnt = 2;
  b.witness.proof = {1, 2, 3};
  b.witness.vk = {4, 5};
  for (size_t i = 0; i < pw::COUNT; ++i)
    b.witness.params[i] = CanonWord(static_cast<uint8_t>(0x70 + 0x10 * i));
  const auto raw = SerializeUnplaced(b);
  BOOST_CHECK_EQUAL(raw.size(), 561u);
  const BatchId id = ComputeBatchId(raw);
  static const char* kHex = "0123456789abcdef";
  std::string hex;
  for (uint8_t c : id) {
    hex.push_back(kHex[c >> 4]);
    hex.push_back(kHex[c & 15]);
  }
  BOOST_CHECK_EQUAL(hex, "b3e230d797106c0ad3263f0f75c07cae92ac78aa3bfb91459f2d627c013476ca");
  ReleaseBatch got;
  BOOST_REQUIRE(DeserializeUnplaced(raw, got));
  BOOST_CHECK(SerializeUnplaced(got) == raw);
}

BOOST_AUTO_TEST_SUITE_END()
