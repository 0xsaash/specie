// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Checks the Bitcoin light-client primitives against a real Bitcoin mainnet block (957467).
// The header and a Merkle proof are hardcoded as offline known-answer tests. Verifies the exact
// 80-byte wire form and its length check, SHA256d block id, the proof of work check, tamper,
// negative and bad-bits rejection, per-block work, Merkle inclusion of a real transaction, and that
// difficulty retarget reproduces the real new bits and applies the 4x clamps and the pow limit cap.

#include "anchor/bitcoin_spv.h"

#include <arith_uint256.h>
#include <uint256.h>
#include <util/strencodings.h>

#include <boost/test/unit_test.hpp>

using namespace specie::spv;

namespace {
BtcHeader RealBtcHeader957467() {
  BtcHeader h;
  h.version = 1073676288;
  h.hashPrev = uint256::FromHex("00000000000000000000a3301317dbb3690d87bdb6a6dcee5ad440f995f03600").value();
  h.merkleRoot = uint256::FromHex("6eb8b344fd484c1ee9831bb39de48a1aa6bd3aa00ae7ab7735af95a754f48ce1").value();
  h.time = 1783710644;
  h.bits = 0x17021a42;
  h.nonce = 2229898670;
  return h;
}
const char* kBlockId957467 = "000000000000000000000377402124c4fa7ffc8a6467e404803c92d464adbfa1";
const char* kHeaderHex957467 =
    "0000ff3f0036f095f940d45aeedca6b6bd870d69b3db171330a300000000000000000000"
    "e18cf454a795af3577abe70aa03abda61a8ae49db31b83e91e4c48fd44b3b86eb443516a421a0217ae8de984";
}

BOOST_AUTO_TEST_SUITE(bitcoin_spv)

BOOST_AUTO_TEST_CASE(real_mainnet_header_hash_and_pow) {
  const BtcHeader h = RealBtcHeader957467();

  BOOST_CHECK_MESSAGE(h.Hash() == uint256::FromHex(kBlockId957467).value(),
                      "CBlockHeader::GetHash() == the real Bitcoin block id (serialization + SHA256d correct)");

  BOOST_CHECK_MESSAGE(CheckHeaderPoW(h, MainnetPowLimit()),
                      "real Bitcoin header passes CheckHeaderPoW (SHA256d(header) <= target(nBits))");

  const auto bytes = BtcHeaderToBytes(h);
  BOOST_REQUIRE_EQUAL(bytes.size(), 80u);
  const auto reparsed = BtcHeaderFromBytes(bytes);
  BOOST_REQUIRE(reparsed.has_value());
  BOOST_CHECK(reparsed->Hash() == uint256::FromHex(kBlockId957467).value());
}

BOOST_AUTO_TEST_CASE(header_wire_bytes_are_pinned_and_length_is_exact) {
  const BtcHeader h = RealBtcHeader957467();
  BOOST_CHECK_EQUAL(HexStr(BtcHeaderToBytes(h)), std::string(kHeaderHex957467));

  const auto raw = ParseHex(kHeaderHex957467);
  const auto parsed = BtcHeaderFromBytes(raw);
  BOOST_REQUIRE(parsed.has_value());
  BOOST_CHECK_EQUAL(parsed->version, h.version);
  BOOST_CHECK(parsed->hashPrev == h.hashPrev);
  BOOST_CHECK(parsed->merkleRoot == h.merkleRoot);
  BOOST_CHECK_EQUAL(parsed->time, h.time);
  BOOST_CHECK_EQUAL(parsed->bits, h.bits);
  BOOST_CHECK_EQUAL(parsed->nonce, h.nonce);

  std::vector<uint8_t> short_raw(raw.begin(), raw.end() - 1);
  BOOST_CHECK(!BtcHeaderFromBytes(short_raw).has_value());
  std::vector<uint8_t> long_raw = raw;
  long_raw.push_back(0x00);
  BOOST_CHECK(!BtcHeaderFromBytes(long_raw).has_value());
  BOOST_CHECK(!BtcHeaderFromBytes(std::vector<uint8_t>{}).has_value());
}

BOOST_AUTO_TEST_CASE(tampered_header_fails_pow) {
  BtcHeader h = RealBtcHeader957467();
  h.nonce ^= 1;
  BOOST_CHECK_MESSAGE(!CheckHeaderPoW(h, MainnetPowLimit()), "a tampered header (bumped nonce) fails the PoW check");
  BOOST_CHECK_MESSAGE(h.Hash() != uint256::FromHex(kBlockId957467).value(), "and its hash differs");
}

BOOST_AUTO_TEST_CASE(bad_nbits_rejected) {
  BtcHeader h = RealBtcHeader957467();
  h.bits = 0;
  BOOST_CHECK(!CheckHeaderPoW(h, MainnetPowLimit()));
  BtcHeader h2 = RealBtcHeader957467();
  h2.bits = 0x207fffff;
  BOOST_CHECK(!CheckHeaderPoW(h2, MainnetPowLimit()));
}

// A header whose hash meets the magnitude of its bits, but whose bits carry the sign flag, is a
// negative target and must be rejected. The control header with the same magnitude unsigned passes.
BOOST_AUTO_TEST_CASE(negative_compact_target_rejected_even_when_the_hash_meets_it) {
  const uint256 limit = uint256::FromHex(std::string(64, 'f')).value();
  arith_uint256 magnitude;
  magnitude.SetCompact(0x2000ffff);
  auto grind = [&](uint32_t bits) {
    BtcHeader h = RealBtcHeader957467();
    h.bits = bits;
    h.nonce = 0;
    while (UintToArith256(h.Hash()) > magnitude)
      ++h.nonce;
    return h;
  };
  BOOST_CHECK(CheckHeaderPoW(grind(0x2000ffff), limit));
  BOOST_CHECK(!CheckHeaderPoW(grind(0x2080ffff), limit));
}

BOOST_AUTO_TEST_CASE(block_proof_known_values) {
  BOOST_CHECK(GetBlockProof(0x1d00ffff) == arith_uint256(0x100010001ull));
  BOOST_CHECK(GetBlockProof(0x2000ffff) == arith_uint256(0x100));
  BOOST_CHECK(GetBlockProof(0) == arith_uint256(0));
  BOOST_CHECK(GetBlockProof(0x1d80ffff) == arith_uint256(0));
  BOOST_CHECK(GetBlockProof(0xff123456) == arith_uint256(0));
}

BOOST_AUTO_TEST_CASE(real_merkle_inclusion_proof) {
  const uint32_t pos = 1;
  const uint256 txid = uint256::FromHex("c9ed2b294de1b8f140e7ad804d22a20ed3323de0ad4fc21c0b5f477301dccb5e").value();
  const uint256 root = uint256::FromHex("6eb8b344fd484c1ee9831bb39de48a1aa6bd3aa00ae7ab7735af95a754f48ce1").value();
  const std::vector<uint256> branch = {
      uint256::FromHex("facc27f81ad579a83d6e8c33a8816c4e7f1f6aecc200a6fe9ad5698fedaa1dbe").value(),
      uint256::FromHex("b8b2d775ab53c3773277aa1562c7c5f676cf9d8b8da3f4213073c5a472258531").value(),
      uint256::FromHex("a24af4aeaedc993fd6a21e398ecbd5529bba1f3273651d8d14247ddb7516d935").value(),
      uint256::FromHex("b51bfc67db45681231426ab13ff94a4c6c853e2ce796c0ccb93c41d03d90b432").value(),
      uint256::FromHex("4f6a08a15e694a95a9042843d9b45564025671f9b368a7934bc29a1cc043e127").value(),
      uint256::FromHex("66a67a7135d9fd85d5db00d42279ec004a3a8c7c25a0fafa868e7bac1c02cf61").value(),
      uint256::FromHex("c5267b11f1ada30abff983b561fef721f242c39f75dddebb6824926a0ca0e72f").value(),
      uint256::FromHex("5f6c2a9886c25086576a130b5ad3861569876270c6e115a954a2057725b3f718").value(),
      uint256::FromHex("979d9406a691ecb47053be92d41ce150a1a0b8aa4c25f3911c2b16a74d9c8ed3").value(),
      uint256::FromHex("ffa8f6b1bcdef478aa06d5c4643070026cb060b79f695b405d3af354402958b5").value(),
      uint256::FromHex("fa3005f8254f55784de069a3dbb95a4edc088af129ebf597f85a249fc5413703").value(),
      uint256::FromHex("232b77e85d67702ce3ca55e9dafd6c6c542a4e88275bd7b5351898e92c77e128").value(),
      uint256::FromHex("bc893b2c8e86a45f4018bba755e150e76672fa7e8af2d6edc7cfc1777c01d267").value(),
  };
  BOOST_CHECK_MESSAGE(VerifyTxInclusion(txid, branch, pos, root),
                      "real esplora merkle branch folds to block 957467's merkle root");
  BOOST_CHECK_MESSAGE(root == RealBtcHeader957467().merkleRoot,
                      "and that root is exactly what the PoW-validated header commits to (SPV chain closes)");
  BOOST_CHECK_MESSAGE(!VerifyTxInclusion(txid, branch, pos ^ 1, root), "wrong position -> fails");
  auto bad = branch;
  bad[0] = uint256::FromHex(std::string(64, '0')).value();
  BOOST_CHECK_MESSAGE(!VerifyTxInclusion(txid, bad, pos, root), "tampered sibling -> fails");
}

BOOST_AUTO_TEST_CASE(real_difficulty_retarget) {
  const uint32_t next = CalcNextWorkRequired(0x170240c3, 1782525486, 1781396637, MainnetPowLimit());
  BOOST_CHECK_MESSAGE(next == 0x17021a42u,
                      "recovered retarget reproduces the real Bitcoin bits at height 955584 (got " << std::hex << next
                                                                                                   << ")");
}

// Under a configured pow limit near 2^256 the retarget product target * timespan passes 2^256; the
// result is still the exact floor(target * timespan / two weeks), capped at the limit.
BOOST_AUTO_TEST_CASE(retarget_is_exact_under_a_pow_limit_near_two_to_the_256) {
  const uint256 all_ones = uint256::FromHex(std::string(64, 'f')).value();
  const int64_t t0 = 1'700'000'000;
  const int64_t two_weeks = 14 * 24 * 60 * 60;
  // 0x2000ffff is 0xffff * 2^232: times 302400 s the product is 267 bits.
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x2000ffff, t0 + 1, t0, all_ones), 0x1f3fffc0u);
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x2000ffff, t0 + two_weeks, t0, all_ones), 0x2000ffffu);
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x2000ffff, t0 + 1'000'000'000, t0, all_ones), 0x2003fffcu);
  // 0xffff * 2^240 times four is past 2^256, so the result is the limit itself.
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x2100ffff, t0 + 1'000'000'000, t0, all_ones), 0x2100ffffu);
  // Under the 0x2000ffff limit the slower period is capped at that limit.
  arith_uint256 easy;
  easy.SetCompact(0x2000ffff);
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x2000ffff, t0 + 1'000'000'000, t0, ArithToUint256(easy)), 0x2000ffffu);
}

BOOST_AUTO_TEST_CASE(retarget_clamps_and_pow_limit_cap) {
  const int64_t t0 = 1'000'000;
  const int64_t two_weeks = 14 * 24 * 60 * 60;
  // A period far faster than two weeks is clamped to a quarter: the target shrinks 4x, no more.
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x1d00ffff, t0 + 1, t0, MainnetPowLimit()), 0x1c3fffc0u);
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x1d00ffff, t0 - 5000, t0, MainnetPowLimit()), 0x1c3fffc0u);
  // A period far slower is clamped to 4x: the target grows 4x, no more.
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x1b0404cb, t0 + 1'000'000'000, t0, MainnetPowLimit()), 0x1b10132cu);
  // Exactly two weeks leaves the target unchanged.
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x1b0404cb, t0 + two_weeks, t0, MainnetPowLimit()), 0x1b0404cbu);
  // An easing retarget never passes the pow limit.
  BOOST_CHECK_EQUAL(CalcNextWorkRequired(0x1d00ffff, t0 + 1'000'000'000, t0, MainnetPowLimit()), 0x1d00ffffu);
}

BOOST_AUTO_TEST_SUITE_END()
