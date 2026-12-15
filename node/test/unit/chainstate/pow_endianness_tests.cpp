// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Locks the byte-order convention of the proof-of-work target check: CheckProofOfWork compares the
// block id to the target as a little-endian 256-bit integer (as Bitcoin does), not big-endian.
// The test grinds the nonce over a fixed canonical header and asserts that the verdict equals the
// little-endian rule for every nonce. It also requires that the little-endian and big-endian verdicts
// disagree for at least one nonce, so the check cannot pass vacuously. A switch to big-endian would
// flip those nonces and fail here.

#include <chainstate/block.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/blake3_pow.hpp>

#include <uint256.h>
#include <arith_uint256.h>

#include <boost/test/unit_test.hpp>

#include <string>

namespace {
CBlockHeader CanonicalRegtestHeader() {
  CBlockHeader h;
  h.SetNull();
  h.nVersion = 1;
  h.nBits = 0x207fffff;
  h.nTime = 1893456000;
  h.rulesVersion = 1;
  auto fill = [](auto& blob, uint8_t b) {
    for (size_t i = 0; i < blob.size(); ++i)
      blob.begin()[i] = b;
  };
  fill(h.stateRoot, 0x11);
  fill(h.ringRoot, 0x22);
  fill(h.executionRoot, 0x33);
  fill(h.bridgeRoot, 0x44);
  return h;
}
}

BOOST_AUTO_TEST_SUITE(pow_endianness)

BOOST_AUTO_TEST_CASE(checkpow_is_little_endian_matches_bitcoin) {
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  const arith_uint256 target = specie::consensus::GetTargetFromBits(0x207fffff);
  CBlockHeader h = CanonicalRegtestHeader();

  int disagreements = 0;
  for (uint32_t n = 0; n < 4000; ++n) {
    h.nNonce = n;
    const auto id = specie::crypto::PowHash(h);
    BOOST_REQUIRE(id.has_value());

    const bool le = (UintToArith256(*id) <= target);
    uint256 rev;
    for (int i = 0; i < 32; ++i)
      rev.begin()[i] = id->begin()[31 - i];
    const bool be = (UintToArith256(rev) <= target);

    uint256 out;
    const bool cpow =
        specie::consensus::CheckProofOfWork(h, h.nBits, *params, specie::crypto::POWVerifyMode::MINING, &out);

    BOOST_CHECK_MESSAGE(cpow == le,
                        "CheckProofOfWork must equal the little-endian target verdict (nonce " + std::to_string(n) +
                            ")");
    BOOST_CHECK_MESSAGE(out == *id, "the reported PoW hash is the header's PowHash (nonce " + std::to_string(n) + ")");
    if (le != be)
      ++disagreements;
  }
  BOOST_CHECK_MESSAGE(disagreements > 0,
                      "the grind must exercise at least one LE≠BE nonce, or the convention lock is vacuous");
}

BOOST_AUTO_TEST_CASE(mainnet_refuses_bits_above_its_pow_limit) {
  auto main = specie::chainstate::ChainParams::CreateMainNet();
  CBlockHeader h = CanonicalRegtestHeader();
  BOOST_REQUIRE(specie::consensus::GetTargetFromBits(0x207fffff) > UintToArith256(main->GetConsensus().powLimit));

  int would_meet = 0;
  for (uint32_t n = 0; n < 64; ++n) {
    h.nNonce = n;
    const auto id = specie::crypto::PowHash(h);
    BOOST_REQUIRE(id.has_value());
    if (UintToArith256(*id) <= specie::consensus::GetTargetFromBits(0x207fffff))
      ++would_meet;
    uint256 out;
    BOOST_CHECK_MESSAGE(
        !specie::consensus::CheckProofOfWork(h, h.nBits, *main, specie::crypto::POWVerifyMode::MINING, &out),
        "mainnet must refuse a target above its powLimit (nonce " + std::to_string(n) + ")");
  }
  BOOST_CHECK_MESSAGE(would_meet > 0, "some nonces meet the loose target, so the refusal comes from the limit");
}

BOOST_AUTO_TEST_SUITE_END()
