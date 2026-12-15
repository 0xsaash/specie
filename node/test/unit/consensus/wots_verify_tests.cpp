// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Self-test of the native one-time WOTS+ verifier (VerifyWotsSig), independent of the conformance
// JSON. It runs keygen, sign and verify end to end and checks the rejects: wrong owner, wrong
// message, tampered signature, and wrong lengths. The byte-exact conformance check is in
// wots_kat_tests.
// WOTS+ is the leaf primitive under the XMSS-root scheme; VerifyTxSig routes to the XMSS verifier,
// so VerifyWotsSig has no production caller and is exercised only here.

#include <ledger/wots_verify.h>
#include <consensus/wots.hpp>

#include <boost/test/unit_test.hpp>

#include <array>
#include <cstdint>
#include <vector>

using specie::ledger::VerifyWotsSig;

namespace {
std::array<uint8_t, 48> Bytes(const specie_wots::W12& w) {
  std::array<uint8_t, 48> b{};
  for (int i = 0; i < 12; ++i)
    for (int k = 0; k < 4; ++k)
      b[4 * i + k] = static_cast<uint8_t>(w[i] >> (8 * k));
  return b;
}
specie_wots::W12 MakeW12(uint32_t s) {
  specie_wots::W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = (uint32_t)(((uint64_t)s * 2654435761u + (uint64_t)i * 40503u) % specie_core::KB::P);
  return w;
}
uint32_t GetLimb(const std::vector<uint8_t>& s, size_t off) {
  uint32_t v = 0;
  for (int i = 0; i < 4; ++i)
    v |= static_cast<uint32_t>(s.at(off + i)) << (8 * i);
  return v;
}
void PutLimb(std::vector<uint8_t>& s, size_t off, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    s.at(off + i) = static_cast<uint8_t>(v >> (8 * i));
}
}

BOOST_AUTO_TEST_SUITE(wots_verify)

BOOST_AUTO_TEST_CASE(roundtrip_and_rejects) {
  std::array<specie_wots::W12, specie_wots::CHAINS> sk{};
  for (int i = 0; i < specie_wots::CHAINS; ++i)
    sk[i] = MakeW12(0x100u + i);
  specie_wots::KpSeed kp{};
  for (int k = 0; k < specie_wots::KP; ++k)
    kp[k] = MakeW12(0x900u + k)[0];
  const specie_wots::Keypair kpr = specie_wots::keygen(sk, kp);

  const specie_wots::W12 seed = MakeW12(0xABCDu);
  const auto digits = specie_wots::message_digits(seed);
  const specie_wots::Signature sig = specie_wots::sign(kpr, digits);

  const std::vector<uint8_t> wire = specie_wots::serialize(sig);
  BOOST_REQUIRE_MESSAGE(wire.size() == 6404, "one-time WOTS+ wire blob is 6404 bytes (got " << wire.size() << ")");

  const auto owner = Bytes(kpr.owner);
  const auto seedb = Bytes(seed);

  BOOST_CHECK_MESSAGE(VerifyWotsSig(owner.data(), seedb.data(), wire.data(), wire.size()),
                      "valid one-time WOTS+ signature verifies under its owner");

  auto wrong_owner = owner;
  wrong_owner[0] ^= 0x01;
  BOOST_CHECK_MESSAGE(!VerifyWotsSig(wrong_owner.data(), seedb.data(), wire.data(), wire.size()),
                      "wrong owner is rejected");

  auto wrong_seed = seedb;
  wrong_seed[0] ^= 0x01;
  BOOST_CHECK_MESSAGE(!VerifyWotsSig(owner.data(), wrong_seed.data(), wire.data(), wire.size()),
                      "wrong message digest is rejected");

  auto tampered = wire;
  tampered[100] ^= 0x01;
  BOOST_CHECK_MESSAGE(!VerifyWotsSig(owner.data(), seedb.data(), tampered.data(), tampered.size()),
                      "tampered signature is rejected");

  BOOST_CHECK_MESSAGE(!VerifyWotsSig(owner.data(), seedb.data(), wire.data(), wire.size() - 1), "len 6403 is rejected");
  std::vector<uint8_t> longer = wire;
  longer.push_back(0);
  BOOST_CHECK_MESSAGE(!VerifyWotsSig(owner.data(), seedb.data(), longer.data(), longer.size()), "len 6405 is rejected");

  // Adding p to a limb names the same field element; the strict parse must refuse it.
  // Offsets: sigma[i] limb k at 48*i + 4*k, kp[k] at 6384 + 4*k.
  const uint32_t P = specie_core::KB::P;
  for (const size_t off : {size_t{0}, size_t{48 * 132 + 4 * 11}, size_t{6384}, size_t{6384 + 4 * 4}}) {
    auto s = wire;
    const uint32_t orig = GetLimb(s, off);
    BOOST_REQUIRE(orig < P);
    PutLimb(s, off, orig + P);
    specie_wots::Signature parsed;
    BOOST_CHECK_MESSAGE(!specie_wots::deserialize(s, parsed), "limb at byte " << off << " + p must not parse");
    BOOST_CHECK_MESSAGE(!VerifyWotsSig(owner.data(), seedb.data(), s.data(), s.size()),
                        "limb at byte " << off << " + p must be rejected");
  }

  BOOST_CHECK(!VerifyWotsSig(nullptr, seedb.data(), wire.data(), wire.size()));
  BOOST_CHECK(!VerifyWotsSig(owner.data(), nullptr, wire.data(), wire.size()));
  BOOST_CHECK(!VerifyWotsSig(owner.data(), seedb.data(), nullptr, wire.size()));
}

BOOST_AUTO_TEST_SUITE_END()
