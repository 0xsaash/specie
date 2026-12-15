// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Replays the owner_root_construction vector of conformance/xmss_signature_kats.json.
// It pins the address rule: a coin's owner is the folded XMSS tree root, not the leaf public key.
// The signature wire format is covered by xmss_signature_kat_tests; this file covers the rule
// underneath it, and catches a regression to treating the leaf public key as the owner.
// The fold is replayed through the vendored tree_node primitive, because the vector supplies a
// leaf public key directly and no signature.
#include <consensus/wots.hpp>
#include <consensus/xmss_w24.hpp>
#include <ledger/sig_scheme.h>
#include <ledger/word_codec.h>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie_core::W12;

namespace {

std::string HexW(const W12& w) {
  char buf[9];
  std::string s;
  for (uint32_t limb : w) {
    std::snprintf(buf, sizeof buf, "%08x", limb);
    s += buf;
  }
  return s;
}

W12 WordFromHex(const std::string& s) {
  BOOST_REQUIRE_EQUAL(s.size(), 96u);
  W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = static_cast<uint32_t>(std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16));
  return w;
}

specie_xmss::KpSeed KpFromHex(const std::string& s) {
  specie_xmss::KpSeed kp{};
  BOOST_REQUIRE_EQUAL(s.size(), kp.size() * 8);
  for (size_t i = 0; i < kp.size(); ++i)
    kp[i] = static_cast<uint32_t>(std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16));
  return kp;
}

UniValue LoadFullKat() {
  std::ifstream f("conformance/xmss_signature_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/xmss_signature_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse xmss_signature_kats.json");
  return j;
}

UniValue LoadKat() {
  std::ifstream f("conformance/xmss_signature_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/xmss_signature_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse xmss_signature_kats.json");
  return j["owner_root_construction"];
}

W12 FoldToRoot(const W12& leaf,
               const std::vector<W12>& auth,
               uint32_t leaf_index,
               const specie_xmss::KpSeed& kp_tree,
               size_t start_ht = 0) {
  W12 node = leaf;
  size_t i = leaf_index;
  for (size_t k = 0; k < auth.size(); ++k) {
    const uint32_t ht = static_cast<uint32_t>(start_ht + k);
    const uint32_t pidx = static_cast<uint32_t>(i >> 1);
    node = (i & 1) == 0 ? specie_xmss::tree_node(node, auth[k], kp_tree, ht, pidx)
                        : specie_xmss::tree_node(auth[k], node, kp_tree, ht, pidx);
    i >>= 1;
  }
  return node;
}

}

BOOST_AUTO_TEST_SUITE(xmss_owner_root_kat)

BOOST_AUTO_TEST_CASE(owner_root_is_the_folded_tree_root) {
  const UniValue j = LoadKat();
  BOOST_CHECK_EQUAL(j["params"]["h"].getInt<int>(), specie_xmss::H);

  const UniValue& v = j["vector"];
  const W12 leaf = WordFromHex(v["leaf_pk"].get_str());
  const uint32_t leaf_index = v["leaf_index"].getInt<uint32_t>();
  const auto kp = KpFromHex(v["kp_tree"].get_str());

  std::vector<W12> auth;
  for (size_t i = 0; i < v["auth"].size(); ++i)
    auth.push_back(WordFromHex(v["auth"][i].get_str()));
  BOOST_REQUIRE_EQUAL(auth.size(), static_cast<size_t>(specie_xmss::H));

  BOOST_CHECK_MESSAGE(HexW(FoldToRoot(leaf, auth, leaf_index, kp)) == v["owner_root"].get_str(),
                      "folding leaf_pk up the auth path must reproduce owner_root");
  BOOST_CHECK(v["is_the_on_chain_owner"].get_bool());
}

BOOST_AUTO_TEST_CASE(owner_is_not_the_leaf_pk) {
  const UniValue j = LoadKat();
  const UniValue& v = j["vector"];
  BOOST_CHECK_MESSAGE(v["leaf_pk"].get_str() != v["owner_root"].get_str(),
                      "the coin owner is the ROOT, never the leaf pk — treating the leaf as the owner is exactly the "
                      "pre-seam-2 rule, and it would make a one-time key into a reusable address");
}

BOOST_AUTO_TEST_CASE(fold_inputs_are_all_load_bearing) {
  const UniValue j = LoadKat();
  const UniValue& v = j["vector"];
  const W12 leaf = WordFromHex(v["leaf_pk"].get_str());
  const uint32_t leaf_index = v["leaf_index"].getInt<uint32_t>();
  const auto kp = KpFromHex(v["kp_tree"].get_str());
  std::vector<W12> auth;
  for (size_t i = 0; i < v["auth"].size(); ++i)
    auth.push_back(WordFromHex(v["auth"][i].get_str()));

  const std::string good = v["owner_root"].get_str();
  BOOST_REQUIRE_EQUAL(HexW(FoldToRoot(leaf, auth, leaf_index, kp)), good);

  BOOST_CHECK_MESSAGE(HexW(FoldToRoot(leaf, auth, leaf_index ^ 1u, kp)) != good,
                      "wrong leaf_index -> different root (sibling ordering AND the per-level tweak both change)");

  {
    auto a = auth;
    a[0][0] ^= 1u;
    BOOST_CHECK_MESSAGE(HexW(FoldToRoot(leaf, a, leaf_index, kp)) != good, "tampered auth sibling -> different root");
  }

  {
    auto k = kp;
    k[0] ^= 1u;
    BOOST_CHECK_MESSAGE(HexW(FoldToRoot(leaf, auth, leaf_index, k)) != good,
                        "wrong kp_tree -> different root (the per-address tweak binding fails)");
  }

  {
    // height_replay: fold the true level-1 node with auth[1] at height 0 instead of 1. Only the
    // height in the tweak differs from the honest fold, which the control below pins.
    const std::vector<W12> first(auth.begin(), auth.begin() + 1);
    const W12 level1 = FoldToRoot(leaf, first, leaf_index, kp, 0);
    const std::vector<W12> rest(auth.begin() + 1, auth.end());
    BOOST_REQUIRE_MESSAGE(HexW(FoldToRoot(level1, rest, leaf_index >> 1, kp, 1)) == good,
                          "control: the level-1 node folded from height 1 reaches the root");
    BOOST_CHECK_MESSAGE(HexW(FoldToRoot(level1, rest, leaf_index >> 1, kp, 0)) != good,
                        "the same nodes folded one height too low must not reach the root — the tweak carries ht so an "
                        "auth entry cannot be replayed at another level");
  }
}

// One full h=16 keygen (about 5 s on an 8-core build host). Signs at the top leaves with the
// production WOTS/XMSS primitives and verifies through VerifyTxSig against the KAT owner root.
BOOST_AUTO_TEST_CASE(high_leaf_index_signature_verifies_under_kat_owner_root) {
  const UniValue full = LoadFullKat();
  const UniValue& v = full["vector"];
  const W12 sk_seed = WordFromHex(v["sk_seed"].get_str());
  const auto kp = KpFromHex(v["kp_tree"].get_str());
  const W12 root = WordFromHex(v["owner_root"].get_str());
  const W12 msg = WordFromHex(v["message"].get_str());

  const auto tree = specie_xmss::keygen(specie_xmss::H, sk_seed, kp);
  BOOST_REQUIRE_MESSAGE(HexW(tree.second) == v["owner_root"].get_str(), "keygen(sk_seed, kp_tree) root == owner_root");

  uint8_t owner_bytes[48], msg_bytes[48];
  specie::ledger::WordToBytes(root.data(), owner_bytes);
  specie::ledger::WordToBytes(msg.data(), msg_bytes);
  const auto digits = specie_wots::message_digits(msg);

  for (const uint32_t leaf : {42405u, (1u << 16) - 1}) {
    specie_xmss::WireSignature sig;
    sig.wots = specie_wots::sign(
        specie_wots::keygen(specie_xmss::wots_sk(sk_seed, leaf), specie_xmss::wots_kp_for_leaf(kp, leaf)),
        digits);
    sig.auth = specie_xmss::auth_path(specie_xmss::H, tree.first, kp, leaf);
    sig.leaf_index = leaf;
    sig.kp_tree = kp;
    const std::vector<uint8_t> wire = specie_xmss::serialize(sig);
    BOOST_REQUIRE_EQUAL(wire.size(), static_cast<size_t>(specie::ledger::kSigBytes));
    BOOST_CHECK_MESSAGE(specie::ledger::VerifyTxSig(owner_bytes, msg_bytes, wire.data(), wire.size()),
                        "signature at leaf " << leaf << " verifies under the KAT owner_root");

    // Clearing the top bit of leaf_index (byte 7173, bit 7) must break the fold.
    auto low = wire;
    low.at(6404 + 768 + 1) &= 0x7F;
    BOOST_CHECK_MESSAGE(!specie::ledger::VerifyTxSig(owner_bytes, msg_bytes, low.data(), low.size()),
                        "leaf " << leaf << " with bit 15 cleared must be rejected");
  }
}

BOOST_AUTO_TEST_SUITE_END()
