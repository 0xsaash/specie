// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the node-to-fold witness bundle wire codec. The byte layout is specified in
// node/specs/FOLD-PRODUCER-STATE-MACHINE.md (section 7d) and shared with the prover. The
// freeze is the shared hex in conformance/witness_bundle_v1.json, which both codecs must
// decode and reproduce; a node-only round trip does not establish it. Also covers size caps,
// magic/version/depth skew, truncation, trailing bytes, bad flags (bridge_flag is 0, 1 or 2; 2 needs
// a count of 2..K, so a one-op bundle has one encoding)
// and non-canonical limbs, plus a decoder robustness check on arbitrary bytes.
// The bridge_v3 vectors are also rebuilt from their published recipe, and a mixed flag-2 bundle
// is checked against the concatenation of the single-op vector tails.

#include <consensus/fold/witness_bundle.hpp>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using namespace specie::consensus::fold;
using specie::ledger::Word;

namespace {

Word WordLimb0(uint32_t v) {
  Word w{};
  w[0] = static_cast<uint8_t>(v & 0xFF);
  w[1] = static_cast<uint8_t>((v >> 8) & 0xFF);
  w[2] = static_cast<uint8_t>((v >> 16) & 0xFF);
  w[3] = static_cast<uint8_t>((v >> 24) & 0xFF);
  return w;
}

std::vector<Word> ZeroSiblings(size_t n) {
  return std::vector<Word>(n, Word{});
}

WitnessBundle Fixture() {
  WitnessBundle b;
  b.ring_depth = 7;
  StateWitness s;
  s.index = 7;
  s.leaf = WordLimb0(1);
  s.siblings = ZeroSiblings(kStateDepth);
  b.state.push_back(s);
  b.ring.index = 5;
  b.ring.leaf_old = WordLimb0(9);
  b.ring.siblings = ZeroSiblings(7);
  b.matured.push_back({50, WordLimb0(1), WordLimb0(2)});
  return b;
}

std::string ToHex(const std::vector<uint8_t>& b) {
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(b.size() * 2);
  for (uint8_t x : b) {
    s.push_back(k[x >> 4]);
    s.push_back(k[x & 0xF]);
  }
  return s;
}

std::vector<uint8_t> FromHex(const std::string& h) {
  auto nib = [](char c) -> int {
    if (c >= '0' && c <= '9')
      return c - '0';
    if (c >= 'a' && c <= 'f')
      return c - 'a' + 10;
    if (c >= 'A' && c <= 'F')
      return c - 'A' + 10;
    return -1;
  };
  std::vector<uint8_t> b;
  b.reserve(h.size() / 2);
  for (size_t i = 0; i + 1 < h.size(); i += 2)
    b.push_back(static_cast<uint8_t>((nib(h[i]) << 4) | nib(h[i + 1])));
  return b;
}

std::string ReadKatHex(const std::string& path) {
  std::ifstream f(path);
  if (!f)
    return "";
  std::stringstream ss;
  ss << f.rdbuf();
  const std::string j = ss.str();
  const std::string key = "\"bytes_hex\"";
  const size_t k = j.find(key);
  if (k == std::string::npos)
    return "";
  const size_t q1 = j.find('"', k + key.size());
  if (q1 == std::string::npos)
    return "";
  const size_t q2 = j.find('"', q1 + 1);
  if (q2 == std::string::npos)
    return "";
  return j.substr(q1 + 1, q2 - q1 - 1);
}

std::string ReadKeyedKatHex(const std::string& path, const std::string& parent_key) {
  std::ifstream f(path);
  if (!f)
    return "";
  std::stringstream ss;
  ss << f.rdbuf();
  const std::string j = ss.str();
  const std::string pk = "\"" + parent_key + "\"";
  size_t p = 0, obj = std::string::npos;
  while ((p = j.find(pk, p)) != std::string::npos) {
    const size_t colon = j.find_first_not_of(" \t\r\n", p + pk.size());
    if (colon != std::string::npos && j[colon] == ':') {
      const size_t val = j.find_first_not_of(" \t\r\n", colon + 1);
      if (val != std::string::npos && j[val] == '{') {
        obj = val;
        break;
      }
    }
    p += pk.size();
  }
  if (obj == std::string::npos)
    return "";
  const std::string key = "\"bytes_hex\"";
  const size_t k = j.find(key, obj);
  if (k == std::string::npos)
    return "";
  const size_t q1 = j.find('"', k + key.size());
  if (q1 == std::string::npos)
    return "";
  const size_t q2 = j.find('"', q1 + 1);
  if (q2 == std::string::npos)
    return "";
  return j.substr(q1 + 1, q2 - q1 - 1);
}

bool WordEq(const Word& a, const Word& b) {
  return a == b;
}

// Builders for the bridge_v3.recipe in conformance/witness_bundle_v1.json.
// word(seed): limb i = seed + i, little-endian u32 limbs.
Word RecipeWord(uint32_t seed) {
  Word w{};
  for (uint32_t i = 0; i < 12; ++i) {
    const uint32_t v = seed + i;
    w[4 * i] = static_cast<uint8_t>(v & 0xFF);
    w[4 * i + 1] = static_cast<uint8_t>((v >> 8) & 0xFF);
    w[4 * i + 2] = static_cast<uint8_t>((v >> 16) & 0xFF);
    w[4 * i + 3] = static_cast<uint8_t>((v >> 24) & 0xFF);
  }
  return w;
}

std::vector<Word> RecipeSiblings(uint32_t base, size_t n) {
  std::vector<Word> v;
  for (uint32_t i = 0; i < n; ++i)
    v.push_back(RecipeWord(base + i));
  return v;
}

RegPath RecipeRegPath(uint32_t seed) {
  RegPath p;
  p.index = seed;
  p.entry.chain_id = RecipeWord(seed);
  p.entry.anchor_state = RecipeWord(seed + 1);
  p.entry.mono = seed;
  p.entry.balance = 1000000u + seed;
  p.entry.next_index = seed + 3;
  p.entry.next_value = RecipeWord(seed + 2);
  p.siblings = RecipeSiblings(seed, kBridgeTreeSiblings);
  return p;
}

RegSplice RecipeRegSplice(uint32_t seed) {
  RegSplice s;
  s.low = RecipeRegPath(seed);
  s.new_index = seed + 100;
  s.new_siblings = RecipeSiblings(seed + 500, kBridgeTreeSiblings);
  s.prev.leaf = RecipeWord(seed + 900);
  s.prev.siblings = RecipeSiblings(seed + 600, kBridgeTreeSiblings);
  return s;
}

NullSplice RecipeNullSplice(uint32_t seed) {
  NullSplice s;
  s.low.low_index = seed;
  s.low.low_key = RecipeWord(seed);
  s.low.low_next_value = RecipeWord(seed + 1000);
  s.low.low_next_index = seed + 7;
  s.low.siblings = RecipeSiblings(seed, kBridgeTreeSiblings);
  s.new_index = seed + 200;
  s.new_siblings = RecipeSiblings(seed + 700, kBridgeTreeSiblings);
  s.prev.leaf = RecipeWord(seed + 950);
  s.prev.siblings = RecipeSiblings(seed + 800, kBridgeTreeSiblings);
  return s;
}

// shared_v1_envelope: one state path auth_path(1), ring_slot, no matured preimages.
WitnessBundle RecipeEnvelope() {
  WitnessBundle b;
  b.ring_depth = 7;
  StateWitness sw;
  sw.index = 1;
  sw.leaf = RecipeWord(1001);
  sw.siblings = RecipeSiblings(1, kStateDepth);
  b.state.push_back(sw);
  b.ring.index = 5;
  b.ring.leaf_old = WordLimb0(9);
  b.ring.siblings = RecipeSiblings(100, 7);
  return b;
}

BridgeWitness RecipeLock() {
  BridgeWitness w;
  w.op_tag = BridgeOpTag::Lock;
  w.reg = RecipeRegPath(7);
  return w;
}
BridgeWitness RecipeRegister() {
  BridgeWitness w;
  w.op_tag = BridgeOpTag::Register;
  w.reg_splice = RecipeRegSplice(11);
  return w;
}
BridgeWitness RecipeRelease() {
  BridgeWitness w;
  w.op_tag = BridgeOpTag::Release;
  w.reg = RecipeRegPath(13);
  w.null_splice = RecipeNullSplice(17);
  return w;
}

WitnessBundle RecipeBundle(const std::vector<BridgeWitness>& ops) {
  WitnessBundle b = RecipeEnvelope();
  b.bridges = ops;
  return b;
}

Word WithLimb(Word w, int limb, uint32_t v) {
  w[4 * limb] = static_cast<uint8_t>(v & 0xFF);
  w[4 * limb + 1] = static_cast<uint8_t>((v >> 8) & 0xFF);
  w[4 * limb + 2] = static_cast<uint8_t>((v >> 16) & 0xFF);
  w[4 * limb + 3] = static_cast<uint8_t>((v >> 24) & 0xFF);
  return w;
}

constexpr uint32_t kP = 0x7F000001u;

void CheckSiblings(const std::vector<Word>& got, const std::vector<Word>& want, const std::string& ctx) {
  BOOST_REQUIRE_MESSAGE(got.size() == want.size(), ctx << " sibling count");
  for (size_t i = 0; i < got.size(); ++i)
    BOOST_CHECK_MESSAGE(got[i] == want[i], ctx << " sibling " << i);
}

void CheckRegPath(const RegPath& got, const RegPath& want, const std::string& ctx) {
  BOOST_CHECK_MESSAGE(got.index == want.index, ctx << " index");
  BOOST_CHECK_MESSAGE(got.entry.chain_id == want.entry.chain_id, ctx << " chain_id");
  BOOST_CHECK_MESSAGE(got.entry.anchor_state == want.entry.anchor_state, ctx << " anchor_state");
  BOOST_CHECK_MESSAGE(got.entry.mono == want.entry.mono, ctx << " mono");
  BOOST_CHECK_MESSAGE(got.entry.balance == want.entry.balance,
                      ctx << " balance " << got.entry.balance << " != " << want.entry.balance);
  BOOST_CHECK_MESSAGE(got.entry.next_index == want.entry.next_index,
                      ctx << " next_index " << got.entry.next_index << " != " << want.entry.next_index);
  BOOST_CHECK_MESSAGE(got.entry.next_value == want.entry.next_value, ctx << " next_value");
  CheckSiblings(got.siblings, want.siblings, ctx);
}

void CheckSlot(const SlotOpening& got, const SlotOpening& want, const std::string& ctx) {
  BOOST_CHECK_MESSAGE(got.leaf == want.leaf, ctx << " leaf");
  CheckSiblings(got.siblings, want.siblings, ctx);
}

void CheckBridge(const BridgeWitness& got, const BridgeWitness& want, const std::string& ctx) {
  BOOST_REQUIRE_MESSAGE(got.op_tag == want.op_tag, ctx << " op_tag");
  switch (want.op_tag) {
  case BridgeOpTag::Lock:
    CheckRegPath(got.reg, want.reg, ctx + " reg");
    break;
  case BridgeOpTag::Register:
    CheckRegPath(got.reg_splice.low, want.reg_splice.low, ctx + " reg_splice.low");
    BOOST_CHECK_MESSAGE(got.reg_splice.new_index == want.reg_splice.new_index, ctx << " reg_splice.new_index");
    CheckSiblings(got.reg_splice.new_siblings, want.reg_splice.new_siblings, ctx + " reg_splice.new");
    CheckSlot(got.reg_splice.prev, want.reg_splice.prev, ctx + " reg_splice.prev");
    break;
  case BridgeOpTag::Release:
    CheckRegPath(got.reg, want.reg, ctx + " reg");
    BOOST_CHECK_MESSAGE(got.null_splice.low.low_index == want.null_splice.low.low_index, ctx << " low_index");
    BOOST_CHECK_MESSAGE(got.null_splice.low.low_key == want.null_splice.low.low_key, ctx << " low_key");
    BOOST_CHECK_MESSAGE(got.null_splice.low.low_next_value == want.null_splice.low.low_next_value,
                        ctx << " low_next_value");
    BOOST_CHECK_MESSAGE(got.null_splice.low.low_next_index == want.null_splice.low.low_next_index,
                        ctx << " low_next_index");
    CheckSiblings(got.null_splice.low.siblings, want.null_splice.low.siblings, ctx + " null.low");
    BOOST_CHECK_MESSAGE(got.null_splice.new_index == want.null_splice.new_index, ctx << " null.new_index");
    CheckSiblings(got.null_splice.new_siblings, want.null_splice.new_siblings, ctx + " null.new");
    CheckSlot(got.null_splice.prev, want.null_splice.prev, ctx + " null.prev");
    break;
  }
}

const char* const kKatPath = "conformance/witness_bundle_v1.json";

// Envelope bytes before the bridge flag in the bridge_v3 vectors:
// 7 header + 4 n_s + (8 + 48 + 30*48) path + (4 + 48 + 7*48) ring + 4 n_matured.
constexpr size_t kBridgeV3EnvLen = 1899;

std::vector<uint8_t> LoadBridgeKat(const char* key) {
  const std::string hex = ReadKeyedKatHex(kKatPath, key);
  BOOST_REQUIRE_MESSAGE(!hex.empty(), "conformance/witness_bundle_v1.json missing " << key);
  return FromHex(hex);
}

}

BOOST_AUTO_TEST_SUITE(witness_bundle)

BOOST_AUTO_TEST_CASE(max_bundle_size_is_sane) {
  BOOST_CHECK_EQUAL(kMaxSegs, size_t{4095});
  BOOST_CHECK_GT(kMaxBundleSize, size_t{10} * 1024 * 1024);
  BOOST_CHECK_LT(kMaxBundleSize, size_t{20} * 1024 * 1024);
}

BOOST_AUTO_TEST_CASE(round_trip_identity) {
  const WitnessBundle in = Fixture();
  const std::vector<uint8_t> wire = EncodeWitnessBundle(in);

  WitnessBundle out;
  BOOST_REQUIRE(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::Ok);

  BOOST_CHECK_EQUAL(out.ring_depth, in.ring_depth);
  BOOST_REQUIRE_EQUAL(out.state.size(), 1u);
  BOOST_CHECK_EQUAL(out.state[0].index, 7u);
  BOOST_CHECK(WordEq(out.state[0].leaf, in.state[0].leaf));
  BOOST_CHECK_EQUAL(out.state[0].siblings.size(), size_t{kStateDepth});
  BOOST_CHECK_EQUAL(out.ring.index, 5u);
  BOOST_CHECK(WordEq(out.ring.leaf_old, in.ring.leaf_old));
  BOOST_CHECK_EQUAL(out.ring.siblings.size(), 7u);
  BOOST_REQUIRE_EQUAL(out.matured.size(), 1u);
  BOOST_CHECK_EQUAL(out.matured[0].amount, 50u);
  BOOST_CHECK(EncodeWitnessBundle(out) == wire);
}

BOOST_AUTO_TEST_CASE(round_trip_empty_state_ring_present) {
  WitnessBundle in;
  in.ring_depth = 3;
  in.ring.index = 0;
  in.ring.leaf_old = Word{};
  in.ring.siblings = ZeroSiblings(3);
  const std::vector<uint8_t> wire = EncodeWitnessBundle(in);
  WitnessBundle out;
  BOOST_REQUIRE(DecodeWitnessBundle(wire, 3, out) == BundleDecodeStatus::Ok);
  BOOST_CHECK(out.state.empty());
  BOOST_CHECK(out.matured.empty());
  BOOST_CHECK_EQUAL(out.ring.siblings.size(), 3u);
}

BOOST_AUTO_TEST_CASE(over_cap_rejected) {
  std::vector<uint8_t> huge(kMaxBundleSize + 1, 0);
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(huge, 7, out) == BundleDecodeStatus::TooLarge);
}

BOOST_AUTO_TEST_CASE(n_s_over_max_segs_rejected_before_loop) {
  std::vector<uint8_t> wire = {'S', 'W', 'B', 'N', 1, kStateDepth, 7};
  const uint32_t bad = kMaxSegs + 1;
  wire.push_back(bad & 0xFF);
  wire.push_back((bad >> 8) & 0xFF);
  wire.push_back((bad >> 16) & 0xFF);
  wire.push_back((bad >> 24) & 0xFF);
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::CountExceedsBound);
}

BOOST_AUTO_TEST_CASE(n_matured_over_max_rejected_before_loop) {
  WitnessBundle in;
  in.ring_depth = 3;
  in.ring.siblings = ZeroSiblings(3);
  std::vector<uint8_t> wire = EncodeWitnessBundle(in);
  const size_t nm_off = wire.size() - 5;
  wire[nm_off] = 0x01;
  wire[nm_off + 1] = 0x01;
  wire[nm_off + 2] = 0x00;
  wire[nm_off + 3] = 0x00;
  wire.pop_back();
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 3, out) == BundleDecodeStatus::CountExceedsBound);
}

BOOST_AUTO_TEST_CASE(bad_magic_rejected) {
  std::vector<uint8_t> wire = EncodeWitnessBundle(Fixture());
  wire[0] ^= 0xFF;
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::BadMagic);
}

BOOST_AUTO_TEST_CASE(version_skew_rejected) {
  std::vector<uint8_t> wire = EncodeWitnessBundle(Fixture());
  wire[4] = 2;
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::VersionSkew);
}

BOOST_AUTO_TEST_CASE(state_depth_skew_rejected) {
  std::vector<uint8_t> wire = EncodeWitnessBundle(Fixture());
  wire[5] = 29;
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::StateDepthSkew);
}

BOOST_AUTO_TEST_CASE(ring_depth_skew_rejected) {
  WitnessBundle in;
  in.ring_depth = 3;
  in.ring.siblings = ZeroSiblings(3);
  const std::vector<uint8_t> wire = EncodeWitnessBundle(in);
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::RingDepthSkew);
  BOOST_CHECK(DecodeWitnessBundle(wire, 3, out) == BundleDecodeStatus::Ok);
}

BOOST_AUTO_TEST_CASE(truncated_rejected) {
  const std::vector<uint8_t> full = EncodeWitnessBundle(Fixture());
  for (size_t cut : {size_t{3}, size_t{7}, size_t{50}, full.size() / 2, full.size() - 1}) {
    std::vector<uint8_t> wire(full.begin(), full.begin() + cut);
    WitnessBundle out;
    BOOST_CHECK_MESSAGE(DecodeWitnessBundle(wire, 7, out) != BundleDecodeStatus::Ok,
                        "a buffer truncated at " << cut << " must not decode Ok");
  }
}

BOOST_AUTO_TEST_CASE(short_envelope_is_truncated) {
  const std::vector<uint8_t> env = {'S', 'W', 'B', 'N', 1, kStateDepth, 7};
  for (size_t len : {size_t{0}, size_t{3}, size_t{4}, size_t{5}, size_t{6}}) {
    std::vector<uint8_t> wire(env.begin(), env.begin() + len);
    WitnessBundle out;
    BOOST_CHECK_MESSAGE(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::Truncated,
                        "a " << len << "-byte envelope must be Truncated, not a skew");
  }
}

BOOST_AUTO_TEST_CASE(trailing_bytes_rejected) {
  std::vector<uint8_t> wire = EncodeWitnessBundle(Fixture());
  wire.push_back(0x00);
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::TrailingBytes);
}

BOOST_AUTO_TEST_CASE(bad_bridge_flag_rejected) {
  std::vector<uint8_t> wire = EncodeWitnessBundle(Fixture());
  wire.back() = 3;
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::BadFlag);

  wire.back() = 2;
  wire.push_back(0);
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::CountExceedsBound);
  wire.back() = static_cast<uint8_t>(specie::consensus::MAX_BRIDGE_PROOFS + 1);
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::CountExceedsBound);
}

BOOST_AUTO_TEST_CASE(bridge_flag_set_but_truncated) {
  std::vector<uint8_t> wire = EncodeWitnessBundle(Fixture());
  wire.back() = 1;
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::Truncated);
}

BOOST_AUTO_TEST_CASE(bad_bridge_op_tag_rejected) {
  std::vector<uint8_t> wire = EncodeWitnessBundle(Fixture());
  wire.back() = 1;
  wire.push_back(3);
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::BadBridgeTag);
}

BOOST_AUTO_TEST_CASE(non_canonical_limb_rejected) {
  WitnessBundle in = Fixture();
  in.state[0].leaf = WordLimb0(0x7F000001u);
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(EncodeWitnessBundle(in), 7, out) == BundleDecodeStatus::NonCanonical);
}

BOOST_AUTO_TEST_CASE(kat_shared_hex) {
  const std::vector<uint8_t> enc = EncodeWitnessBundle(Fixture());
  const std::string kat = ReadKatHex("conformance/witness_bundle_v1.json");
  BOOST_REQUIRE_MESSAGE(!kat.empty(),
                        "conformance/witness_bundle_v1.json missing bytes_hex; fixture hex = " << ToHex(enc));
  BOOST_CHECK_EQUAL(ToHex(enc), kat);
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(FromHex(kat), 7, out) == BundleDecodeStatus::Ok);
}

BOOST_AUTO_TEST_CASE(kat_bridge_ops) {
  struct Case {
    const char* key;
    BridgeOpTag tag;
  };
  const Case cases[] = {
      {"bridge_lock", BridgeOpTag::Lock},
      {"bridge_register", BridgeOpTag::Register},
      {"bridge_release", BridgeOpTag::Release},
  };
  for (const Case& c : cases) {
    const std::string kat = ReadKeyedKatHex("conformance/witness_bundle_v1.json", c.key);
    BOOST_REQUIRE_MESSAGE(
        !kat.empty(),
        "conformance/witness_bundle_v1.json missing "
            << c.key
            << " — the vendored opening-root weld v3 stream-2 vector regressed (it landed in 83c7b747; do NOT hand-edit it)");
    const std::vector<uint8_t> wire = FromHex(kat);

    WitnessBundle out;
    BOOST_REQUIRE_MESSAGE(DecodeWitnessBundle(wire, 7, out) == BundleDecodeStatus::Ok, c.key << " must decode Ok");
    BOOST_REQUIRE_MESSAGE(out.bridges.size() == 1, c.key << " must carry one bridge witness");
    BOOST_CHECK_MESSAGE(out.bridges[0].op_tag == c.tag, c.key << " op_tag mismatch");
    BOOST_CHECK_MESSAGE(ToHex(EncodeWitnessBundle(out)) == kat, c.key << " must re-encode byte-for-byte");
  }
}

// Several bridge ops round-trip under flag 2 up to K; one op has exactly one encoding (flag 1), so
// flag 2 with a count of 1 is refused, as are 0 and K+1.
BOOST_AUTO_TEST_CASE(flag_2_carries_two_to_k_ops_and_one_op_has_one_encoding) {
  const std::vector<uint8_t> kat = FromHex(ReadKeyedKatHex("conformance/witness_bundle_v1.json", "bridge_release"));
  WitnessBundle one;
  BOOST_REQUIRE(DecodeWitnessBundle(kat, 7, one) == BundleDecodeStatus::Ok);
  BOOST_REQUIRE_EQUAL(one.bridges.size(), 1u);

  for (const size_t n : {size_t{2}, static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS)}) {
    WitnessBundle many = one;
    many.bridges.assign(n, one.bridges[0]);
    const std::vector<uint8_t> wire = EncodeWitnessBundle(many);
    WitnessBundle back;
    BOOST_REQUIRE_MESSAGE(DecodeWitnessBundle(wire, 7, back) == BundleDecodeStatus::Ok, n << " ops decode");
    BOOST_CHECK_EQUAL(back.bridges.size(), n);
    BOOST_CHECK_MESSAGE(EncodeWitnessBundle(back) == wire, n << " ops re-encode byte for byte");
  }

  // The flag byte sits where a bundle without bridge ops ends.
  WitnessBundle none = one;
  none.bridges.clear();
  const size_t at = EncodeWitnessBundle(none).size() - 1;
  BOOST_REQUIRE_EQUAL(kat[at], 1);
  std::vector<uint8_t> as_flag2 = kat;
  as_flag2[at] = 2;
  as_flag2.insert(as_flag2.begin() + static_cast<std::ptrdiff_t>(at) + 1, 1);
  WitnessBundle out;
  BOOST_CHECK(DecodeWitnessBundle(as_flag2, 7, out) == BundleDecodeStatus::CountExceedsBound);
  as_flag2[at + 1] = 2;
  BOOST_CHECK_MESSAGE(DecodeWitnessBundle(as_flag2, 7, out) == BundleDecodeStatus::Truncated,
                      "control: the same bytes with count 2 pass the count check and run out of witnesses");
}

BOOST_AUTO_TEST_CASE(regtest_depth_maturation_codec) {
  WitnessBundle original = Fixture();
  original.ring_depth = 3;
  original.ring.siblings.resize(3);
  const std::vector<uint8_t> wire = EncodeWitnessBundle(original);

  WitnessBundle out;
  BOOST_REQUIRE(DecodeWitnessBundle(wire, 3, out) == BundleDecodeStatus::Ok);
  BOOST_CHECK_EQUAL(out.state.size(), original.state.size());
  BOOST_CHECK_EQUAL(out.matured.size(), original.matured.size());
  BOOST_CHECK_EQUAL(out.ring.index, original.ring.index);
  BOOST_CHECK(out.ring.leaf_old == original.ring.leaf_old);
  BOOST_CHECK_EQUAL(out.ring_depth, 3);
  BOOST_CHECK_EQUAL(out.ring.siblings.size(), 3u);
  BOOST_CHECK(out.bridges.empty());
  BOOST_CHECK(EncodeWitnessBundle(out) == wire);
}

BOOST_AUTO_TEST_CASE(codec_n_s_count_boundary) {
  auto put_le32 = [](std::vector<uint8_t>& w, size_t off, uint32_t v) {
    w[off] = v & 0xFF;
    w[off + 1] = (v >> 8) & 0xFF;
    w[off + 2] = (v >> 16) & 0xFF;
    w[off + 3] = (v >> 24) & 0xFF;
  };
  const std::vector<uint8_t> enc = EncodeWitnessBundle(Fixture());
  BOOST_REQUIRE_GE(enc.size(), size_t{11});

  std::vector<uint8_t> at_max(enc.begin(), enc.begin() + 11);
  put_le32(at_max, 7, kMaxSegs);
  WitnessBundle out;
  BOOST_CHECK_MESSAGE(DecodeWitnessBundle(at_max, 7, out) == BundleDecodeStatus::Truncated,
                      "n_s == kMaxSegs must be WITHIN bound (entries then truncate) — not rejected on the count");

  std::vector<uint8_t> over = at_max;
  put_le32(over, 7, kMaxSegs + 1);
  BOOST_CHECK_MESSAGE(DecodeWitnessBundle(over, 7, out) == BundleDecodeStatus::CountExceedsBound,
                      "n_s == kMaxSegs + 1 must be rejected CountExceedsBound");
}

BOOST_AUTO_TEST_CASE(codec_n_matured_boundary) {
  WitnessBundle b = Fixture();
  b.matured.clear();
  for (uint32_t i = 0; i < kMaxMatured; ++i)
    b.matured.push_back({i + 1, WordLimb0(i + 1), WordLimb0(i + 2)});
  WitnessBundle out;
  BOOST_REQUIRE_MESSAGE(DecodeWitnessBundle(EncodeWitnessBundle(b), 7, out) == BundleDecodeStatus::Ok,
                        "n_matured == 256 (kMaxMatured) must be accepted");
  BOOST_CHECK_EQUAL(out.matured.size(), static_cast<size_t>(kMaxMatured));

  b.matured.push_back({999, WordLimb0(9), WordLimb0(9)});
  BOOST_CHECK_MESSAGE(DecodeWitnessBundle(EncodeWitnessBundle(b), 7, out) == BundleDecodeStatus::CountExceedsBound,
                      "n_matured == 257 must be rejected CountExceedsBound");
}

// The bridge_v3 vectors rebuilt from the published recipe must encode to the vector bytes, and
// the decoded vector must equal the recipe field by field (a decoder that swaps balance and
// next_index together with the encoder still round-trips, but fails here).
BOOST_AUTO_TEST_CASE(kat_bridge_ops_match_published_recipe) {
  struct Case {
    const char* key;
    BridgeWitness built;
  };
  const Case cases[] = {
      {"bridge_lock", RecipeLock()},
      {"bridge_register", RecipeRegister()},
      {"bridge_release", RecipeRelease()},
  };
  for (const Case& c : cases) {
    const std::vector<uint8_t> kat = LoadBridgeKat(c.key);
    const WitnessBundle built = RecipeBundle({c.built});
    BOOST_CHECK_MESSAGE(ToHex(EncodeWitnessBundle(built)) == ToHex(kat), c.key << ": recipe must encode to the vector");

    WitnessBundle out;
    BOOST_REQUIRE_MESSAGE(DecodeWitnessBundle(kat, 7, out) == BundleDecodeStatus::Ok, c.key << " decodes");
    BOOST_CHECK_EQUAL(out.ring_depth, 7);
    BOOST_REQUIRE_EQUAL(out.state.size(), 1u);
    BOOST_CHECK_EQUAL(out.state[0].index, 1u);
    BOOST_CHECK(out.state[0].leaf == built.state[0].leaf);
    CheckSiblings(out.state[0].siblings, built.state[0].siblings, std::string(c.key) + " state");
    BOOST_CHECK_EQUAL(out.ring.index, 5u);
    BOOST_CHECK(out.ring.leaf_old == built.ring.leaf_old);
    CheckSiblings(out.ring.siblings, built.ring.siblings, std::string(c.key) + " ring");
    BOOST_CHECK(out.matured.empty());
    BOOST_REQUIRE_EQUAL(out.bridges.size(), 1u);
    CheckBridge(out.bridges[0], c.built, c.key);
  }
}

// A flag-2 bundle mixing all three op kinds: wire = envelope || 2 || 3 || lock || register || release,
// where each op's bytes are its single-op vector's tail after `flag=1`.
BOOST_AUTO_TEST_CASE(flag_2_mixed_ops_concatenate_single_op_tails) {
  const std::vector<uint8_t> lock = LoadBridgeKat("bridge_lock");
  const std::vector<uint8_t> reg = LoadBridgeKat("bridge_register");
  const std::vector<uint8_t> rel = LoadBridgeKat("bridge_release");
  for (const auto* k : {&lock, &reg, &rel}) {
    BOOST_REQUIRE_GT(k->size(), kBridgeV3EnvLen + 1);
    BOOST_REQUIRE_EQUAL((*k)[kBridgeV3EnvLen], 1);
    BOOST_REQUIRE(std::equal(k->begin(), k->begin() + kBridgeV3EnvLen, lock.begin()));
  }

  WitnessBundle dl, dr, drel;
  BOOST_REQUIRE(DecodeWitnessBundle(lock, 7, dl) == BundleDecodeStatus::Ok);
  BOOST_REQUIRE(DecodeWitnessBundle(reg, 7, dr) == BundleDecodeStatus::Ok);
  BOOST_REQUIRE(DecodeWitnessBundle(rel, 7, drel) == BundleDecodeStatus::Ok);
  BOOST_REQUIRE(dl.bridges.size() == 1 && dr.bridges.size() == 1 && drel.bridges.size() == 1);

  WitnessBundle mixed = dl;
  mixed.bridges = {dl.bridges[0], dr.bridges[0], drel.bridges[0]};
  const std::vector<uint8_t> wire = EncodeWitnessBundle(mixed);

  std::vector<uint8_t> expect(lock.begin(), lock.begin() + kBridgeV3EnvLen);
  expect.push_back(2);
  expect.push_back(3);
  for (const auto* k : {&lock, &reg, &rel})
    expect.insert(expect.end(), k->begin() + kBridgeV3EnvLen + 1, k->end());
  BOOST_CHECK_EQUAL(ToHex(wire), ToHex(expect));

  WitnessBundle back;
  BOOST_REQUIRE(DecodeWitnessBundle(expect, 7, back) == BundleDecodeStatus::Ok);
  BOOST_REQUIRE_EQUAL(back.bridges.size(), 3u);
  const BridgeOpTag tags[] = {BridgeOpTag::Lock, BridgeOpTag::Register, BridgeOpTag::Release};
  const std::vector<uint8_t>* singles[] = {&lock, &reg, &rel};
  for (size_t i = 0; i < 3; ++i) {
    BOOST_CHECK_MESSAGE(back.bridges[i].op_tag == tags[i], "op " << i << " tag");
    WitnessBundle one = back;
    one.bridges = {back.bridges[i]};
    BOOST_CHECK_MESSAGE(EncodeWitnessBundle(one) == *singles[i],
                        "op " << i << " must re-encode to its single-op vector");
  }
  CheckBridge(back.bridges[0], RecipeLock(), "mixed lock");
  CheckBridge(back.bridges[1], RecipeRegister(), "mixed register");
  CheckBridge(back.bridges[2], RecipeRelease(), "mixed release");
}

BOOST_AUTO_TEST_CASE(non_canonical_limb_inside_bridge_witness_rejected) {
  WitnessBundle out;
  {
    BridgeWitness w = RecipeLock();
    w.reg.entry.next_value = WithLimb(w.reg.entry.next_value, 0, kP - 1);
    BOOST_CHECK_MESSAGE(DecodeWitnessBundle(EncodeWitnessBundle(RecipeBundle({w})), 7, out) == BundleDecodeStatus::Ok,
                        "control: next_value limb P-1 is canonical");
    w.reg.entry.next_value = WithLimb(w.reg.entry.next_value, 0, kP);
    BOOST_CHECK_MESSAGE(DecodeWitnessBundle(EncodeWitnessBundle(RecipeBundle({w})), 7, out) ==
                            BundleDecodeStatus::NonCanonical,
                        "reg entry next_value limb 0 = P");
  }
  {
    BridgeWitness w = RecipeRelease();
    w.null_splice.low.siblings[29] = WithLimb(w.null_splice.low.siblings[29], 11, kP);
    BOOST_CHECK_MESSAGE(DecodeWitnessBundle(EncodeWitnessBundle(RecipeBundle({w})), 7, out) ==
                            BundleDecodeStatus::NonCanonical,
                        "null_splice low sibling 29 limb 11 = P");
  }
  {
    BridgeWitness w = RecipeRelease();
    w.null_splice.new_siblings[0] = WithLimb(w.null_splice.new_siblings[0], 5, 0xFFFFFFFFu);
    BOOST_CHECK_MESSAGE(DecodeWitnessBundle(EncodeWitnessBundle(RecipeBundle({w})), 7, out) ==
                            BundleDecodeStatus::NonCanonical,
                        "null_splice new sibling 0 limb 5 = 2^32-1");
  }
  {
    BridgeWitness w = RecipeRegister();
    w.reg_splice.prev.leaf = WithLimb(w.reg_splice.prev.leaf, 3, kP);
    BOOST_CHECK_MESSAGE(DecodeWitnessBundle(EncodeWitnessBundle(RecipeBundle({w})), 7, out) ==
                            BundleDecodeStatus::NonCanonical,
                        "reg_splice prev leaf limb 3 = P");
  }
  {
    // Last op of a flag-2 bundle.
    BridgeWitness w = RecipeRelease();
    w.null_splice.prev.siblings[29] = WithLimb(w.null_splice.prev.siblings[29], 11, kP);
    BOOST_CHECK_MESSAGE(DecodeWitnessBundle(EncodeWitnessBundle(RecipeBundle({RecipeLock(), RecipeRegister(), w})),
                                            7,
                                            out) == BundleDecodeStatus::NonCanonical,
                        "flag-2 third op null_splice prev sibling 29 limb 11 = P");
  }
}

BOOST_AUTO_TEST_CASE(decode_does_not_crash_on_arbitrary_bytes) {
  std::mt19937_64 rng(0xB17Du);
  WitnessBundle out;
  // Any Ok decode must re-encode to the same bytes: every input byte lands in a field.
  auto check_ok_is_canonical = [&](const std::vector<uint8_t>& w, uint8_t rd, const char* what) {
    WitnessBundle o;
    if (DecodeWitnessBundle(w, rd, o) == BundleDecodeStatus::Ok)
      BOOST_CHECK_MESSAGE(EncodeWitnessBundle(o) == w, what << ": Ok decode must re-encode byte for byte");
  };

  for (int iter = 0; iter < 4000; ++iter) {
    std::vector<uint8_t> w(rng() % 300);
    for (uint8_t& x : w)
      x = static_cast<uint8_t>(rng());
    check_ok_is_canonical(w, static_cast<uint8_t>(rng() % 9), "random bytes");
  }
  const std::vector<uint8_t> valid = EncodeWitnessBundle(Fixture());
  for (size_t i = 0; i < valid.size(); i += 7) {
    std::vector<uint8_t> w = valid;
    w[i] ^= 0xFF;
    check_ok_is_canonical(w, 7, "fixture flip");
  }

  const std::vector<uint8_t> mixed =
      EncodeWitnessBundle(RecipeBundle({RecipeLock(), RecipeRegister(), RecipeRelease()}));
  const std::vector<std::vector<uint8_t>> seeds = {LoadBridgeKat("bridge_lock"),
                                                   LoadBridgeKat("bridge_register"),
                                                   LoadBridgeKat("bridge_release"),
                                                   mixed};
  for (const auto& seed : seeds) {
    BOOST_REQUIRE(DecodeWitnessBundle(seed, 7, out) == BundleDecodeStatus::Ok);
    // Body fuzz with the 7-byte header kept valid.
    for (int iter = 0; iter < 500; ++iter) {
      std::vector<uint8_t> w = seed;
      const int flips = 1 + static_cast<int>(rng() % 8);
      for (int f = 0; f < flips; ++f)
        w[7 + rng() % (w.size() - 7)] = static_cast<uint8_t>(rng());
      check_ok_is_canonical(w, 7, "bridge body fuzz");
    }
    // A strict prefix of a valid bundle can only run out of bytes.
    size_t bad = 0;
    for (size_t len = 0; len < seed.size(); ++len) {
      const std::vector<uint8_t> w(seed.begin(), seed.begin() + static_cast<std::ptrdiff_t>(len));
      if (DecodeWitnessBundle(w, 7, out) != BundleDecodeStatus::Truncated && bad++ < 5)
        BOOST_ERROR("prefix of length " << len << " of a " << seed.size() << "-byte bundle is not Truncated");
    }
    BOOST_CHECK_EQUAL(bad, 0u);
  }
}

BOOST_AUTO_TEST_SUITE_END()
