// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Known-answer test for the native one-time WOTS+ verifier (VerifyWotsSig) against the conformance
// vector in xmss_signature_kats.json (rules version 1).
// It checks the byte-exact 6404-byte wire layout (133 sigma elements of 48 bytes, then a 5-limb
// kp_seed) and the compress_pk owner binding, and that each listed negative vector is rejected.
#include <consensus/wots.hpp>
#include <ledger/wots_verify.h>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {
std::vector<uint8_t> HexToBytes(const std::string& h) {
  std::vector<uint8_t> b;
  b.reserve(h.size() / 2);
  auto nib = [](char c) -> int { return c <= '9' ? c - '0' : (c | 0x20) - 'a' + 10; };
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    b.push_back((uint8_t)((nib(h[i]) << 4) | nib(h[i + 1])));
  return b;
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

using specie::ledger::VerifyWotsSig;

BOOST_AUTO_TEST_SUITE(wots_kat)

BOOST_AUTO_TEST_CASE(verify_kat_and_negatives) {
  std::ifstream f("conformance/xmss_signature_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/xmss_signature_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue root;
  BOOST_REQUIRE_MESSAGE(root.read(ss.str()), "cannot parse xmss_signature_kats.json");
  const UniValue& j = root["wots_leaf"];
  BOOST_CHECK_EQUAL(j["rules_version"].getInt<int>(), 1);
  BOOST_CHECK_EQUAL(j["params"]["sig_bytes"].getInt<int>(), 6404);

  const UniValue& v = j["vector"];
  const auto owner = HexToBytes(v["owner_wire_hex"].get_str());
  const auto msg = HexToBytes(v["message_wire_hex"].get_str());
  const auto sig = HexToBytes(v["sig_wire_hex"].get_str());
  BOOST_REQUIRE_EQUAL(owner.size(), 48u);
  BOOST_REQUIRE_EQUAL(msg.size(), 48u);
  BOOST_REQUIRE_EQUAL(sig.size(), 6404u);

  BOOST_CHECK_MESSAGE(VerifyWotsSig(owner.data(), msg.data(), sig.data(), sig.size()),
                      "conformance WOTS+ positive vector verifies");

  const UniValue& negs = j["negatives"];
  for (size_t i = 0; i < negs.size(); ++i) {
    const std::string name = negs[i]["name"].get_str();
    BOOST_REQUIRE_MESSAGE(!negs[i]["expected_verify"].get_bool(), name << ": KAT declares expected_verify=false");

    auto o = owner;
    auto m = msg;
    auto s = sig;
    if (name == "flip_sig_byte_500")
      s.at(500) ^= 0x01;
    else if (name == "wrong_owner")
      o.at(0) ^= 0x01;
    else if (name == "wrong_message")
      m.at(0) ^= 0x01;
    else if (name == "tamper_kp_seed")
      s.at(6384) ^= 0x01;
    else if (name == "truncated_sig")
      s.pop_back();
    else
      BOOST_FAIL("unrecognized negative '" << name << "' — add its mutation so it isn't silently skipped");

    BOOST_CHECK_MESSAGE(!VerifyWotsSig(o.data(), m.data(), s.data(), s.size()),
                        "negative '" << name << "' must be rejected");
  }
}

BOOST_AUTO_TEST_CASE(noncanonical_sigma_and_kp_limbs_are_rejected) {
  std::ifstream f("conformance/xmss_signature_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/xmss_signature_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue root;
  BOOST_REQUIRE_MESSAGE(root.read(ss.str()), "cannot parse xmss_signature_kats.json");
  const UniValue& v = root["wots_leaf"]["vector"];
  const auto owner = HexToBytes(v["owner_wire_hex"].get_str());
  const auto msg = HexToBytes(v["message_wire_hex"].get_str());
  const auto sig = HexToBytes(v["sig_wire_hex"].get_str());
  BOOST_REQUIRE(VerifyWotsSig(owner.data(), msg.data(), sig.data(), sig.size()));

  // sigma[i] limb k at 48*i + 4*k; kp[k] at 6384 + 4*k. Each mutant is the original limb plus p.
  const uint32_t P = 0x7F000001u;
  struct Case {
    const char* name;
    size_t off;
  };
  const Case cases[] = {{"sigma[0] limb 0", 0},
                        {"sigma[66] limb 5", 48 * 66 + 4 * 5},
                        {"kp[0]", 6384},
                        {"kp[4]", 6400}};
  for (const Case& c : cases) {
    auto s = sig;
    const uint32_t orig = GetLimb(s, c.off);
    BOOST_REQUIRE(orig < P);
    PutLimb(s, c.off, orig + P);
    specie_wots::Signature parsed;
    BOOST_CHECK_MESSAGE(!specie_wots::deserialize(s, parsed), c.name << " + p must not parse");
    BOOST_CHECK_MESSAGE(!VerifyWotsSig(owner.data(), msg.data(), s.data(), s.size()),
                        c.name << " + p must be rejected");
  }
}

BOOST_AUTO_TEST_SUITE_END()
