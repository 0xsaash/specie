// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Replays conformance/xmss_signature_kats.json against the production verifier (VerifyTxSig).
// It checks that the 7192-byte consensus-height (h=16) signature verifies under its owner root, and
// that wire mutations and malformed encodings are rejected.
// Verification has two layers: chaining the WOTS+ signature to the tree leaf, then folding the
// auth path under leaf_index up to the root, which must equal the coin's owner.
// A signature valid only at its own leaf must not spend a coin owned by that value, so the
// leaf-only case guards layer 2.
#include <consensus/xmss_w24.hpp>
#include <ledger/sig_scheme.h>
#include <ledger/xmss_verify.h>
#include <ledger/wots_verify.h>
#include <ledger/word_codec.h>
#include <tx/transaction.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie::tx::Word;

namespace {

constexpr size_t kWotsPrefix = 6404;
constexpr size_t kAuthBytes = 768;
constexpr size_t kLeafIdxOff = kWotsPrefix + kAuthBytes;
constexpr size_t kKpTreeOff = kLeafIdxOff + 4;
constexpr size_t kSigBytes = kKpTreeOff + 16;
constexpr size_t kWotsKpOff = 133 * 48;
constexpr uint32_t kP = 0x7F000001u;

static_assert(kWotsKpOff == 6384);
static_assert(kWotsPrefix == specie_xmss::WOTS_PREFIX_BYTES);
static_assert(kSigBytes == specie_xmss::XMSS_SIG_BYTES);

void PutLimb(std::vector<uint8_t>& s, size_t off, uint32_t v) {
  for (int i = 0; i < 4; ++i)
    s.at(off + i) = static_cast<uint8_t>((v >> (8 * i)) & 0xff);
}

uint32_t GetLimb(const std::vector<uint8_t>& s, size_t off) {
  uint32_t v = 0;
  for (int i = 0; i < 4; ++i)
    v |= static_cast<uint32_t>(s.at(off + i)) << (8 * i);
  return v;
}

bool Parses(const std::vector<uint8_t>& s) {
  specie_xmss::WireSignature out;
  return specie_xmss::deserialize(s, out);
}

Word WordFromKatHex(const std::string& s) {
  BOOST_REQUIRE_EQUAL(s.size(), 96u);
  uint32_t limbs[12];
  for (int i = 0; i < 12; ++i)
    limbs[i] = static_cast<uint32_t>(std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16));
  Word w{};
  specie::ledger::WordToBytes(limbs, w.data());
  return w;
}

std::vector<uint8_t> BytesFromHex(const std::string& s) {
  BOOST_REQUIRE(s.size() % 2 == 0);
  std::vector<uint8_t> b(s.size() / 2);
  for (size_t i = 0; i < b.size(); ++i)
    b[i] = static_cast<uint8_t>(std::strtoul(s.substr(i * 2, 2).c_str(), nullptr, 16));
  return b;
}

UniValue LoadKat() {
  std::ifstream f("conformance/xmss_signature_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/xmss_signature_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse xmss_signature_kats.json");
  return j;
}

bool Accepts(const Word& owner, const Word& msg, const std::vector<uint8_t>& sig) {
  return specie::ledger::VerifyTxSig(owner.data(), msg.data(), sig.data(), sig.size());
}

}

BOOST_AUTO_TEST_SUITE(xmss_signature_kat)

BOOST_AUTO_TEST_CASE(wire_params_match_the_vector) {
  const UniValue p = LoadKat()["params"];
  BOOST_CHECK_EQUAL(p["sig_bytes"].getInt<uint64_t>(), static_cast<uint64_t>(kSigBytes));
  BOOST_CHECK_EQUAL(p["sig_bytes"].getInt<uint64_t>(), static_cast<uint64_t>(specie::ledger::kSigBytes));
  BOOST_CHECK_EQUAL(p["wots_prefix_bytes"].getInt<uint64_t>(), static_cast<uint64_t>(kWotsPrefix));
  BOOST_CHECK_EQUAL(p["auth_bytes"].getInt<uint64_t>(), static_cast<uint64_t>(kAuthBytes));
  BOOST_CHECK_MESSAGE(p["h"].getInt<uint64_t>() == p["consensus_h"].getInt<uint64_t>(),
                      "the vector must be at the CONSENSUS height — a scaled-down h would make sig_wire_hex an "
                      "illustration rather than the real blob");
}

BOOST_AUTO_TEST_CASE(the_conformance_signature_verifies_under_its_owner_root) {
  const UniValue j = LoadKat();
  const UniValue& v = j["vector"];
  const Word owner = WordFromKatHex(v["owner_root"].get_str());
  const Word msg = WordFromKatHex(v["message"].get_str());
  const auto sig = BytesFromHex(v["sig_wire_hex"].get_str());

  BOOST_REQUIRE_EQUAL(sig.size(), kSigBytes);
  BOOST_CHECK_MESSAGE(
      Accepts(owner, msg, sig) == v["verify"].get_bool(),
      "the spec's own consensus-height signature must verify under our production verifier — this is the "
      "byte-compatibility claim nothing in this repo previously made");
}

BOOST_AUTO_TEST_CASE(verify_leaf_only_is_not_the_consensus_check) {
  const UniValue j = LoadKat();
  const UniValue& v = j["vector"];
  const Word owner = WordFromKatHex(v["owner_root"].get_str());
  const Word leaf_pk = WordFromKatHex(v["leaf_pk"].get_str());
  const Word msg = WordFromKatHex(v["message"].get_str());
  const auto sig = BytesFromHex(v["sig_wire_hex"].get_str());

  const std::vector<uint8_t> prefix(sig.begin(), sig.begin() + kWotsPrefix);
  BOOST_CHECK_MESSAGE(
      specie::ledger::VerifyWotsSig(leaf_pk.data(), msg.data(), prefix.data(), prefix.size()),
      "the WOTS prefix must be leaf-valid — if it were not, the negative below would pass for the wrong "
      "reason and prove nothing about layer 2");

  BOOST_CHECK_MESSAGE(
      !Accepts(leaf_pk, msg, sig),
      "a signature valid at its own LEAF must not spend a coin owned by that leaf value — only the folded "
      "ROOT authorises, which is exactly what layer 2 exists to enforce");

  BOOST_CHECK_MESSAGE(leaf_pk != owner, "leaf_pk and owner_root must differ, or the case above is vacuous");
}

BOOST_AUTO_TEST_CASE(wrong_owner_root_is_rejected) {
  const UniValue j = LoadKat();
  const UniValue& v = j["vector"];
  Word owner = WordFromKatHex(v["owner_root"].get_str());
  const Word msg = WordFromKatHex(v["message"].get_str());
  const auto sig = BytesFromHex(v["sig_wire_hex"].get_str());

  owner[0] ^= 0x01;
  BOOST_CHECK(!Accepts(owner, msg, sig));
}

BOOST_AUTO_TEST_CASE(wire_mutations_are_rejected) {
  const UniValue j = LoadKat();
  const UniValue& v = j["vector"];
  const Word owner = WordFromKatHex(v["owner_root"].get_str());
  const Word msg = WordFromKatHex(v["message"].get_str());
  const auto good = BytesFromHex(v["sig_wire_hex"].get_str());
  BOOST_REQUIRE(Accepts(owner, msg, good));

  {
    auto s = good;
    s[kLeafIdxOff] ^= 0x01;
    BOOST_CHECK_MESSAGE(!Accepts(owner, msg, s), "wrong leaf_index -> reject (auth folds under its bits)");
  }

  {
    auto s = good;
    s[kWotsPrefix] ^= 0x01;
    BOOST_CHECK_MESSAGE(!Accepts(owner, msg, s), "tampered auth[0] -> reject");
  }

  {
    auto s = good;
    s[kKpTreeOff] ^= 0x01;
    BOOST_CHECK_MESSAGE(!Accepts(owner, msg, s), "wrong kp_tree -> reject");
  }

  {
    auto s = good;
    s[6384] ^= 0x01;
    BOOST_CHECK_MESSAGE(!Accepts(owner, msg, s), "tampered WOTS kp_seed -> reject (the malleability gate)");
  }
}

BOOST_AUTO_TEST_CASE(malformed_wire_is_rejected_at_parse) {
  const UniValue j = LoadKat();
  const UniValue& v = j["vector"];
  const Word owner = WordFromKatHex(v["owner_root"].get_str());
  const Word msg = WordFromKatHex(v["message"].get_str());
  const auto good = BytesFromHex(v["sig_wire_hex"].get_str());

  {
    auto s = good;
    s.pop_back();
    BOOST_CHECK_MESSAGE(!Accepts(owner, msg, s), "truncated wire -> reject (exact length is consensus)");
  }

  {
    auto s = good;
    const uint32_t oob = 1u << j["params"]["h"].getInt<uint32_t>();
    for (int i = 0; i < 4; ++i)
      s[kLeafIdxOff + i] = static_cast<uint8_t>((oob >> (8 * i)) & 0xff);
    BOOST_CHECK_MESSAGE(!Accepts(owner, msg, s),
                        "leaf_index == 2^h is outside the 2^h-leaf tree and must be refused at parse");
  }

  {
    auto s = good;
    for (int i = 0; i < 4; ++i)
      s[6384 + i] = 0xFF;
    BOOST_CHECK_MESSAGE(!Accepts(owner, msg, s), "non-canonical limb (>= p) -> reject");
  }

  {
    auto s = good;
    const uint32_t p = 0x7F000001u;
    for (int i = 0; i < 4; ++i)
      s[6384 + i] = static_cast<uint8_t>((p >> (8 * i)) & 0xff);
    BOOST_CHECK_MESSAGE(!Accepts(owner, msg, s),
                        "a kp_seed limb equal to p must be refused — it reduces to 0, so accepting it would admit two "
                        "encodings of the same signature");
  }
}

// Byte offsets in the 7192-byte wire:
//   sigma[i] limb k : 48*i + 4*k               (i < 133)
//   wots kp[k]      : 6384 + 4*k               (k < 5)
//   auth[j] limb k  : 6404 + 48*j + 4*k        (j < 16)
//   leaf_index      : 7172
//   kp_tree[k]      : 7176 + 4*k               (k < 4)
BOOST_AUTO_TEST_CASE(strict_parser_rejects_each_noncanonical_field) {
  const UniValue j = LoadKat();
  const UniValue& v = j["vector"];
  const Word owner = WordFromKatHex(v["owner_root"].get_str());
  const Word msg = WordFromKatHex(v["message"].get_str());
  const auto good = BytesFromHex(v["sig_wire_hex"].get_str());

  BOOST_REQUIRE_MESSAGE(Parses(good), "the KAT signature must parse, or the negatives below are vacuous");
  {
    specie_xmss::WireSignature ws;
    BOOST_REQUIRE(specie_xmss::deserialize(good, ws));
    BOOST_CHECK_EQUAL(ws.leaf_index, v["leaf_index"].getInt<uint32_t>());
    BOOST_CHECK_MESSAGE(specie_xmss::serialize(ws) == good, "serialize(deserialize(wire)) round-trips");
  }

  struct Case {
    const char* name;
    size_t off;
    uint32_t value;
  };
  const size_t sigma_off = 48 * 100 + 4 * 11;
  const size_t auth_off = kWotsPrefix + 48 * 15 + 4 * 11;
  const size_t kp_off = kWotsKpOff + 4 * 4;
  const size_t kp_tree_off = kKpTreeOff + 4 * 3;
  static_assert(48 * 100 + 4 * 11 == 4844);
  static_assert(kWotsPrefix + 48 * 15 + 4 * 11 == 7168);
  static_assert(kWotsKpOff + 4 * 4 == 6400);
  static_assert(kLeafIdxOff == 7172);
  static_assert(kKpTreeOff + 4 * 3 == 7188);

  const uint32_t kp_orig = GetLimb(good, kp_off);
  BOOST_REQUIRE(kp_orig < kP);
  const Case cases[] = {
      {"sigma[100] limb 11 = 0xFFFFFFFF", sigma_off, 0xFFFFFFFFu},
      {"auth[15] limb 11 = p", auth_off, kP},
      {"wots kp[4] = original + p", kp_off, kp_orig + kP},
      {"leaf_index = 2^16", kLeafIdxOff, 1u << 16},
      {"kp_tree[3] = p", kp_tree_off, kP},
  };
  for (const Case& c : cases) {
    auto s = good;
    BOOST_REQUIRE(GetLimb(s, c.off) != c.value);
    PutLimb(s, c.off, c.value);
    BOOST_CHECK_MESSAGE(!Parses(s), "specie_xmss::deserialize must reject: " << c.name);
    BOOST_CHECK_MESSAGE(!specie::ledger::VerifyXmssSig(owner.data(), msg.data(), s.data(), s.size()),
                        "VerifyXmssSig must reject: " << c.name);
  }
  {
    auto s = good;
    PutLimb(s, kLeafIdxOff, (1u << 16) - 1);
    BOOST_CHECK_MESSAGE(Parses(s), "leaf_index = 2^16 - 1 is in range and must parse");
  }
}

BOOST_AUTO_TEST_CASE(json_negatives_are_each_rejected) {
  const UniValue j = LoadKat();
  const UniValue& v = j["vector"];
  const Word owner = WordFromKatHex(v["owner_root"].get_str());
  const Word leaf_pk = WordFromKatHex(v["leaf_pk"].get_str());
  const Word msg = WordFromKatHex(v["message"].get_str());
  const auto good = BytesFromHex(v["sig_wire_hex"].get_str());
  BOOST_REQUIRE(Accepts(owner, msg, good));

  const UniValue& negs = j["negatives"];
  BOOST_REQUIRE(negs.isArray() && negs.size() > 0);
  for (size_t i = 0; i < negs.size(); ++i) {
    const std::string name = negs[i]["name"].get_str();
    const bool parse_case = negs[i].exists("expected_parse");
    if (parse_case)
      BOOST_REQUIRE_MESSAGE(!negs[i]["expected_parse"].get_bool(), name << ": KAT declares expected_parse=false");
    else
      BOOST_REQUIRE_MESSAGE(!negs[i]["expected_accept"].get_bool(), name << ": KAT declares expected_accept=false");

    Word o = owner;
    Word m = msg;
    auto s = good;
    if (name == "verify_leaf_only") {
      const std::vector<uint8_t> prefix(good.begin(), good.begin() + kWotsPrefix);
      BOOST_CHECK(specie::ledger::VerifyWotsSig(leaf_pk.data(), msg.data(), prefix.data(), prefix.size()));
      o = leaf_pk;
    } else if (name == "wrong_root")
      o[0] ^= 0x01;
    else if (name == "wrong_message")
      m[0] ^= 0x01;
    else if (name == "wrong_leaf_index")
      s[kLeafIdxOff] ^= 0x01;
    else if (name == "tamper_auth")
      s[kWotsPrefix] ^= 0x01;
    else if (name == "wrong_kp_tree")
      s[kKpTreeOff] ^= 0x01;
    else if (name == "tamper_wots_kp")
      s[kWotsKpOff] ^= 0x01;
    else if (name == "truncated")
      s.pop_back();
    else if (name == "leaf_index_out_of_range")
      PutLimb(s, kLeafIdxOff, 1u << j["params"]["h"].getInt<uint32_t>());
    else if (name == "non_canonical_wots_kp")
      PutLimb(s, kWotsKpOff, kP);
    else if (name == "non_canonical_limb")
      PutLimb(s, 0, 0xFFFFFFFFu);
    else
      BOOST_FAIL("unrecognized negative '" << name << "' — add its mutation so it isn't silently skipped");

    if (parse_case)
      BOOST_CHECK_MESSAGE(!Parses(s), "negative '" << name << "' must fail to parse");
    else
      BOOST_CHECK_MESSAGE(Parses(s), "negative '" << name << "' is a verify-level case and must still parse");
    BOOST_CHECK_MESSAGE(!Accepts(o, m, s), "negative '" << name << "' must be rejected");
  }
}

BOOST_AUTO_TEST_SUITE_END()
