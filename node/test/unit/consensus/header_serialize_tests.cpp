// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Guards the 292-byte block header serialization and hash against dropped fields. A serializer
// or reconstructor that drops the ring or execution root can pass tests that only use the
// array Serialize()/GetHash path. These tests check that the array and stream paths agree, are
// 292 bytes and round-trip every field, that GetHash depends on the ring and execution roots,
// the nonce and the time, and that malformed sizes and the null header behave as specified.

#include <boost/test/unit_test.hpp>

#include <chainstate/block.hpp>
#include <chainstate/blake3_pow.hpp>
#include <consensus/consensus_constants.h>
#include <serialize.h>
#include <streams.h>

#include <array>
#include <cstdint>
#include <cstring>

BOOST_AUTO_TEST_SUITE(header_serialize_tests)

namespace {
CBlockHeader::HeaderBytes SampleHeaderBytes() {
  CBlockHeader::HeaderBytes raw{};
  for (size_t i = 0; i < raw.size(); ++i)
    raw[i] = static_cast<uint8_t>((i * 7 + 1) & 0xff);
  for (size_t off : {CBlockHeader::OFF_STATE, CBlockHeader::OFF_RING, CBlockHeader::OFF_EXEC, CBlockHeader::OFF_BRIDGE})
    for (int g = 0; g < 12; ++g)
      raw[off + 4 * g + 3] = 0;
  return raw;
}
}

BOOST_AUTO_TEST_CASE(array_roundtrip_is_292_with_bridge_basefee) {
  const auto raw = SampleHeaderBytes();
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(raw.data(), raw.size()));
  const auto ser = h.Serialize();
  BOOST_CHECK_EQUAL(ser.size(), size_t{292});
  BOOST_CHECK(std::equal(ser.begin(), ser.end(), raw.begin()));
}

BOOST_AUTO_TEST_CASE(stream_path_matches_array_and_is_292) {
  const auto raw = SampleHeaderBytes();
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(raw.data(), raw.size()));

  BOOST_CHECK_EQUAL(::GetSerializeSize(h), size_t{292});
  DataStream ss{};
  ss << h;
  BOOST_CHECK_EQUAL(ss.size(), size_t{292});
  BOOST_CHECK(std::memcmp(ss.data(), raw.data(), raw.size()) == 0);

  CBlockHeader h2;
  ss >> h2;
  const auto ser2 = h2.Serialize();
  BOOST_CHECK(std::equal(ser2.begin(), ser2.end(), raw.begin()));
}

BOOST_AUTO_TEST_CASE(gethash_depends_on_ring_and_exec) {
  const auto raw = SampleHeaderBytes();
  CBlockHeader full;
  BOOST_REQUIRE(full.Deserialize(raw.data(), raw.size()));
  const uint256 id = *specie::crypto::PowHash(full);

  {
    auto r = raw;
    for (size_t i = CBlockHeader::OFF_RING; i < CBlockHeader::OFF_RING + 48; ++i)
      r[i] = 0;
    CBlockHeader z;
    BOOST_REQUIRE(z.Deserialize(r.data(), r.size()));
    BOOST_CHECK(*specie::crypto::PowHash(z) != id);
  }
  {
    auto r = raw;
    for (size_t i = CBlockHeader::OFF_EXEC; i < CBlockHeader::OFF_EXEC + 48; ++i)
      r[i] = 0;
    CBlockHeader z;
    BOOST_REQUIRE(z.Deserialize(r.data(), r.size()));
    BOOST_CHECK(*specie::crypto::PowHash(z) != id);
  }
}

BOOST_AUTO_TEST_CASE(deserialize_rejects_wrong_size) {
  const auto raw = SampleHeaderBytes();
  CBlockHeader h;

  BOOST_CHECK(h.Deserialize(raw.data(), CBlockHeader::HEADER_SIZE));

  BOOST_CHECK(!h.Deserialize(raw.data(), CBlockHeader::HEADER_SIZE - 1));
  {
    std::array<uint8_t, CBlockHeader::HEADER_SIZE + 1> over{};
    std::copy(raw.begin(), raw.end(), over.begin());
    BOOST_CHECK(!h.Deserialize(over.data(), over.size()));
  }
  BOOST_CHECK(!h.Deserialize(raw.data(), 0));

  {
    std::array<uint8_t, CBlockHeader::HEADER_SIZE + 32> legacy{};
    std::copy(raw.begin(), raw.end(), legacy.begin());
    BOOST_CHECK(!h.Deserialize(legacy.data(), legacy.size()));
  }
}

// spec: def:powdigest
BOOST_AUTO_TEST_CASE(pow_words_limb_stream_is_99_real_plus_zero_pad) {
  const auto raw = SampleHeaderBytes();
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(raw.data(), raw.size()));

  const auto w = specie::crypto::PowWords(h);
  BOOST_REQUIRE_MESSAGE(w.has_value(), "a canonical header yields a limb stream");
  BOOST_CHECK_EQUAL(w->size(), specie::crypto::POW_SLOTS);
  BOOST_CHECK_EQUAL(specie::crypto::POW_SLOTS, size_t{108});
  BOOST_CHECK_EQUAL(static_cast<int>(specie::consensus::POW_LIMBS), 99);
  BOOST_CHECK_EQUAL(static_cast<int>(specie::consensus::POW_WORDS), 9);

  BOOST_CHECK_EQUAL((*w)[0], static_cast<uint32_t>(specie::consensus::POW_DOM));

  for (size_t i = static_cast<size_t>(specie::consensus::POW_LIMBS); i < w->size(); ++i)
    BOOST_CHECK_MESSAGE((*w)[i] == 0u, "pad slot " << i << " must be zero (got " << (*w)[i] << ")");

  bool any_real_nonzero = false;
  for (size_t i = 1; i < static_cast<size_t>(specie::consensus::POW_LIMBS); ++i)
    if ((*w)[i] != 0u) {
      any_real_nonzero = true;
      break;
    }
  BOOST_CHECK_MESSAGE(any_real_nonzero, "the real limbs must carry header data");

  {
    auto bad = raw;
    for (int b = 0; b < 4; ++b)
      bad[CBlockHeader::OFF_STATE + b] = 0xff;
    CBlockHeader nonc;
    BOOST_REQUIRE(nonc.Deserialize(bad.data(), bad.size()));
    BOOST_CHECK_MESSAGE(!specie::crypto::PowWords(nonc).has_value(),
                        "a non-canonical Word-root limb (>= p) must make PowWords return nullopt");
  }
}

BOOST_AUTO_TEST_CASE(gethash_depends_on_nonce_and_time) {
  const auto raw = SampleHeaderBytes();
  CBlockHeader base;
  BOOST_REQUIRE(base.Deserialize(raw.data(), raw.size()));
  const uint256 id = *specie::crypto::PowHash(base);

  CBlockHeader n = base;
  n.nNonce = base.nNonce + 1;
  BOOST_CHECK(*specie::crypto::PowHash(n) != id);
  CBlockHeader t = base;
  t.nTime = base.nTime + 1;
  BOOST_CHECK(*specie::crypto::PowHash(t) != id);
}

BOOST_AUTO_TEST_CASE(isnull_setnull_contract) {
  CBlockHeader h;
  const auto raw = SampleHeaderBytes();
  BOOST_REQUIRE(h.Deserialize(raw.data(), raw.size()));
  BOOST_CHECK(!h.IsNull());
  h.SetNull();
  BOOST_CHECK(h.IsNull());
  const auto ser = h.Serialize();
  BOOST_CHECK(std::all_of(ser.begin(), ser.end(), [](uint8_t b) { return b == 0; }));

  CBlockHeader d;
  BOOST_CHECK(d.IsNull());

  CBlockHeader r;
  r.SetNull();
  r.executionRoot.begin()[0] = 0x01;
  BOOST_CHECK_MESSAGE(r.IsNull(), "IsNull intentionally ignores the roots (documented partial set)");
  CBlockHeader n;
  n.SetNull();
  n.nNonce = 1;
  BOOST_CHECK_MESSAGE(!n.IsNull(), "IsNull inspects nNonce");
}

namespace {
void PutLE(CBlockHeader::HeaderBytes& raw, size_t off, uint64_t v, int nbytes) {
  for (int i = 0; i < nbytes; ++i)
    raw[off + i] = static_cast<uint8_t>(v >> (8 * i));
}

// Header with the high bits of every scalar set.
CBlockHeader::HeaderBytes HighBitHeaderBytes() {
  auto raw = SampleHeaderBytes();
  PutLE(raw, specie::consensus::OFF_N_VERSION, 0xF1E2D3C4u, 4);
  PutLE(raw, specie::consensus::OFF_N_TIME, 0xFFFEFDFCu, 4);
  PutLE(raw, specie::consensus::OFF_N_BITS, 0x9A8B7C6Du, 4);
  PutLE(raw, specie::consensus::OFF_N_NONCE, 0xFFFFFFFFu, 4);
  PutLE(raw, specie::consensus::OFF_RULES_VERSION, 0x80000001u, 4);
  PutLE(raw, specie::consensus::OFF_EXTRA_NONCE, 0xFFFFFFFFFFFFFFFEull, 8);
  PutLE(raw, specie::consensus::OFF_BASE_FEE, 0xFEDCBA9876543210ull, 8);
  // Largest canonical root limbs (p - 1) in the first and last limb of each root.
  for (size_t off : {specie::consensus::OFF_STATE_ROOT,
                     specie::consensus::OFF_RING_ROOT,
                     specie::consensus::OFF_EXECUTION_ROOT,
                     specie::consensus::OFF_BRIDGE_ROOT}) {
    PutLE(raw, off, 0x7F000000u, 4);
    PutLE(raw, off + 44, 0x7F000000u, 4);
  }
  return raw;
}

bool IsRootByte(size_t i) {
  for (size_t off : {specie::consensus::OFF_STATE_ROOT,
                     specie::consensus::OFF_RING_ROOT,
                     specie::consensus::OFF_EXECUTION_ROOT,
                     specie::consensus::OFF_BRIDGE_ROOT})
    if (i >= off && i < off + 48)
      return true;
  return false;
}

// def:powdigest from raw bytes: DOM_POW, then wire order, 4-byte LE limbs inside the
// four Word roots and 2-byte LE limbs everywhere else, zero padded to 108.
std::array<uint32_t, 108> ExpectedPowWords(const CBlockHeader::HeaderBytes& raw) {
  std::array<uint32_t, 108> v{};
  size_t n = 0;
  v[n++] = 1397772375u;
  size_t i = 0;
  while (i < 292) {
    if (IsRootByte(i)) {
      v[n++] =
          uint32_t(raw[i]) | (uint32_t(raw[i + 1]) << 8) | (uint32_t(raw[i + 2]) << 16) | (uint32_t(raw[i + 3]) << 24);
      i += 4;
    } else {
      v[n++] = uint32_t(raw[i]) | (uint32_t(raw[i + 1]) << 8);
      i += 2;
    }
  }
  BOOST_REQUIRE_EQUAL(n, size_t{99});
  return v;
}
}

// spec: def:powdigest
BOOST_AUTO_TEST_CASE(pow_words_full_stream_matches_byte_derivation) {
  const auto raw = HighBitHeaderBytes();
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(raw.data(), raw.size()));
  BOOST_REQUIRE(h.nVersion < 0);
  BOOST_REQUIRE_EQUAL(h.extraNonce, 0xFFFFFFFFFFFFFFFEull);
  BOOST_REQUIRE_EQUAL(h.baseFee, 0xFEDCBA9876543210ull);

  const auto w = specie::crypto::PowWords(h);
  BOOST_REQUIRE(w.has_value());
  const auto exp = ExpectedPowWords(raw);
  for (size_t i = 0; i < exp.size(); ++i)
    BOOST_CHECK_MESSAGE((*w)[i] == exp[i], "limb " << i << ": got " << (*w)[i] << " want " << exp[i]);

  // Spot pins on the scalar limbs.
  BOOST_CHECK_EQUAL((*w)[1], 0xD3C4u);
  BOOST_CHECK_EQUAL((*w)[2], 0xF1E2u);
  BOOST_CHECK_EQUAL((*w)[39], 0xFFFFu);
  BOOST_CHECK_EQUAL((*w)[40], 0xFFFFu);
  BOOST_CHECK_EQUAL((*w)[41], 0x7F000000u);
  BOOST_CHECK_EQUAL((*w)[53], 0x0001u);
  BOOST_CHECK_EQUAL((*w)[54], 0x8000u);
  BOOST_CHECK_EQUAL((*w)[55], 0xFFFEu);
  BOOST_CHECK_EQUAL((*w)[56], 0xFFFFu);
  BOOST_CHECK_EQUAL((*w)[57], 0xFFFFu);
  BOOST_CHECK_EQUAL((*w)[58], 0xFFFFu);
  BOOST_CHECK_EQUAL((*w)[94], 0x7F000000u);
  BOOST_CHECK_EQUAL((*w)[95], 0x3210u);
  BOOST_CHECK_EQUAL((*w)[96], 0x7654u);
  BOOST_CHECK_EQUAL((*w)[97], 0xBA98u);
  BOOST_CHECK_EQUAL((*w)[98], 0xFEDCu);
}

// spec: def:word
BOOST_AUTO_TEST_CASE(root_limb_at_p_rejected_p_minus_one_accepted) {
  const auto base = SampleHeaderBytes();
  for (size_t off : {specie::consensus::OFF_STATE_ROOT,
                     specie::consensus::OFF_RING_ROOT,
                     specie::consensus::OFF_EXECUTION_ROOT,
                     specie::consensus::OFF_BRIDGE_ROOT}) {
    for (size_t limb : {size_t{0}, size_t{11}}) {
      {
        auto raw = base;
        PutLE(raw, off + 4 * limb, 0x7F000001u, 4);
        CBlockHeader h;
        BOOST_REQUIRE(h.Deserialize(raw.data(), raw.size()));
        BOOST_CHECK_MESSAGE(!specie::crypto::PowWords(h).has_value(), "p accepted at off " << off << " limb " << limb);
        BOOST_CHECK_MESSAGE(!specie::crypto::PowHash(h).has_value(), "p hashed at off " << off << " limb " << limb);
        BOOST_CHECK_MESSAGE(h.GetHash() == uint256(), "p id not null at off " << off << " limb " << limb);
      }
      {
        auto raw = base;
        PutLE(raw, off + 4 * limb, 0x7F000000u, 4);
        CBlockHeader h;
        BOOST_REQUIRE(h.Deserialize(raw.data(), raw.size()));
        const auto w = specie::crypto::PowWords(h);
        BOOST_CHECK_MESSAGE(w.has_value(), "p-1 rejected at off " << off << " limb " << limb);
        BOOST_CHECK_MESSAGE(specie::crypto::PowHash(h).has_value(),
                            "p-1 not hashed at off " << off << " limb " << limb);
        BOOST_CHECK_MESSAGE(h.GetHash() != uint256(), "p-1 id null at off " << off << " limb " << limb);
      }
    }
  }
}

BOOST_AUTO_TEST_SUITE_END()
