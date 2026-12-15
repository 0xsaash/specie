// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Replays conformance/nullifier_kats.json against the NullifierTree.
// The nullifier set makes a bridge-in release one-shot: if a nullifier could be inserted twice, or two
// releases collided on one key, the same foreign burn would pay out more than once. The vectors cover
// the sentinel-seeded genesis root, each insert's low-leaf splice against its pre-root, the replay
// reject, and chain separation.
// The tree key is h2(chain_id, h2(nf, [DOM_NULLIFIER, 0^11])), not the bare nullifier. A bare
// key would let a burn on a foreign chain block the same value on every other chain.
// The genesis root here equals pre_nullifier_root in bridge_release_kats.json, a cross-check
// between the two independently generated files.
#include <consensus/nullifier_tree.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie_core::NullifierTree;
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

NullifierTree::Leaf LeafFromKat(const UniValue& l) {
  NullifierTree::Leaf out;
  out.v = WordFromHex(l["v"].get_str());
  out.next_index = l["next_index"].getInt<uint64_t>();
  out.next_value = WordFromHex(l["next_value"].get_str());
  return out;
}

// Checks the KAT's low leaf and its path against the tree before an insert, then the insert itself.
void CheckInsert(NullifierTree& t, const W12& chain, const UniValue& v, const std::string& label) {
  BOOST_CHECK_MESSAGE(HexW(t.root()) == v["pre_root"].get_str(), label << ": pre_root");
  const W12 nf = WordFromHex(v["nf"].get_str());
  const W12 key = NullifierTree::nf_key(chain, nf);
  BOOST_CHECK_MESSAGE(HexW(key) == v["v"].get_str(), label << ": derived key v");

  const uint64_t low_kat = v["low_leaf"]["index"].getInt<uint64_t>();
  const NullifierTree::Leaf kl = LeafFromKat(v["low_leaf"]);
  const uint64_t low = t.low_leaf(key);
  BOOST_CHECK_EQUAL(low, low_kat);
  BOOST_REQUIRE_MESSAGE(t.leaves.count(low_kat) == 1, label << ": KAT low_leaf index is occupied in the tree");
  const NullifierTree::Leaf& tl = t.leaves.at(low_kat);
  BOOST_CHECK_MESSAGE(tl.v == kl.v && tl.next_index == kl.next_index && tl.next_value == kl.next_value,
                      label << ": low leaf fields match low_leaf");

  const UniValue& jp = v["low_leaf_path"];
  BOOST_REQUIRE_EQUAL(jp.size(), static_cast<size_t>(NullifierTree::DEPTH));
  std::vector<W12> kpath;
  for (size_t i = 0; i < jp.size(); ++i)
    kpath.push_back(WordFromHex(jp[i].get_str()));
  const std::vector<W12> tpath = t.path(low_kat);
  BOOST_REQUIRE_EQUAL(tpath.size(), kpath.size());
  for (size_t i = 0; i < kpath.size(); ++i)
    BOOST_CHECK_MESSAGE(tpath[i] == kpath[i], label << ": low_leaf_path[" << i << "]");
  BOOST_CHECK_MESSAGE(HexW(NullifierTree::root_from_path(low_kat, NullifierTree::leaf_hash(kl), kpath)) ==
                          v["pre_root"].get_str(),
                      label << ": root_from_path(low_leaf, low_leaf_path) == pre_root");

  const uint64_t idx = t.insert(chain, nf);
  BOOST_REQUIRE_MESSAGE(idx != UINT64_MAX, label << ": insert must succeed");
  BOOST_CHECK_EQUAL(idx, v["new_index"].getInt<uint64_t>());
  const NullifierTree::Leaf kn = LeafFromKat(v["new_leaf"]);
  const NullifierTree::Leaf& tn = t.leaves.at(idx);
  BOOST_CHECK_MESSAGE(tn.v == kn.v && tn.next_index == kn.next_index && tn.next_value == kn.next_value,
                      label << ": new leaf fields match new_leaf");
  BOOST_CHECK_MESSAGE(HexW(t.root()) == v["post_root"].get_str(), label << ": post_root after the splice");
}

UniValue LoadKat() {
  std::ifstream f("conformance/nullifier_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/nullifier_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse nullifier_kats.json");
  return j;
}

}

BOOST_AUTO_TEST_SUITE(nullifier_kat)

BOOST_AUTO_TEST_CASE(sentinel_seeded_genesis_root) {
  const UniValue j = LoadKat();
  BOOST_CHECK_EQUAL(static_cast<int>(NullifierTree::DEPTH), j["depth"].getInt<int>());
  BOOST_CHECK_EQUAL(NullifierTree::DOM_NULLIFIER,
                    static_cast<uint32_t>(std::strtoul(j["dom_nullifier"].get_str().c_str(), nullptr, 16)));

  NullifierTree t;
  BOOST_CHECK_EQUAL(HexW(t.root()), j["genesis_root"].get_str());

  BOOST_CHECK(j["genesis_root_is_not_r_genesis"].get_bool());
  BOOST_CHECK_MESSAGE(HexW(t.root()) != j["r_genesis"].get_str(),
                      "the sentinel-seeded genesis root must NOT equal R_genesis");
}

BOOST_AUTO_TEST_CASE(key_is_chain_separated) {
  const UniValue j = LoadKat();
  const W12 chain_a = WordFromHex(j["chain_id"].get_str());
  const W12 chain_b = WordFromHex(j["chain_id_b"].get_str());
  const UniValue& cs = j["chain_separation"];
  const W12 nf = WordFromHex(cs["nf"].get_str());

  const W12 v_a = NullifierTree::nf_key(chain_a, nf);
  const W12 v_b = NullifierTree::nf_key(chain_b, nf);

  BOOST_CHECK_MESSAGE(HexW(v_b) == cs["v"].get_str(),
                      "the chain-B key must match the vector — this is the derivation, not just an inequality");
  BOOST_CHECK_MESSAGE(
      HexW(v_a) != HexW(v_b),
      "the SAME nf under two chains must give two DIFFERENT keys — bare-nf keying would let a cheap burn "
      "on one chain permanently block that nf everywhere else");

  NullifierTree t;
  BOOST_CHECK(t.insert(chain_a, nf) != UINT64_MAX);
  BOOST_CHECK_MESSAGE(t.insert(chain_b, nf) != UINT64_MAX,
                      "the same nf from a different source chain is a distinct release and must be insertable");
}

BOOST_AUTO_TEST_CASE(insert_sequence_reproduces_every_root) {
  const UniValue j = LoadKat();
  const W12 chain = WordFromHex(j["chain_id"].get_str());
  const UniValue& vecs = j["vectors"];
  BOOST_REQUIRE(vecs.isArray() && vecs.size() > 0);

  NullifierTree t;
  for (size_t i = 0; i < vecs.size(); ++i) {
    const UniValue& v = vecs[i];
    const W12 nf = WordFromHex(v["nf"].get_str());

    BOOST_CHECK_MESSAGE(
        HexW(t.root()) == v["pre_root"].get_str(),
        "vector " << i << " (" << v["name"].get_str()
                  << "): pre_root must match the tree state — if it "
                     "does not, this insert is being applied to a different history than the vector describes");
    BOOST_CHECK_MESSAGE(HexW(NullifierTree::nf_key(chain, nf)) == v["v"].get_str(),
                        "vector " << i << ": derived key v must match");

    const uint64_t idx = t.insert(chain, nf);
    BOOST_REQUIRE_MESSAGE(idx != UINT64_MAX, "vector " << i << ": insert must succeed");
    BOOST_CHECK_EQUAL(idx, v["new_index"].getInt<uint64_t>());
    BOOST_CHECK_MESSAGE(HexW(t.root()) == v["post_root"].get_str(),
                        "vector " << i << ": post_root must match after the splice");
  }
}

BOOST_AUTO_TEST_CASE(insert_low_leaf_and_path_match_every_vector) {
  const UniValue j = LoadKat();
  const W12 chain = WordFromHex(j["chain_id"].get_str());
  const UniValue& vecs = j["vectors"];
  BOOST_REQUIRE(vecs.isArray() && vecs.size() > 0);
  NullifierTree t;
  for (size_t i = 0; i < vecs.size(); ++i)
    CheckInsert(t, chain, vecs[i], "vector " + std::to_string(i) + " (" + vecs[i]["name"].get_str() + ")");
}

BOOST_AUTO_TEST_CASE(chain_separation_replays_after_the_insert_sequence) {
  const UniValue j = LoadKat();
  const W12 chain = WordFromHex(j["chain_id"].get_str());
  const UniValue& vecs = j["vectors"];
  const UniValue& cs = j["chain_separation"];
  BOOST_REQUIRE_EQUAL(cs["chain_id_b"].get_str(), j["chain_id_b"].get_str());
  NullifierTree t;
  for (size_t i = 0; i < vecs.size(); ++i)
    BOOST_REQUIRE(t.insert(chain, WordFromHex(vecs[i]["nf"].get_str())) != UINT64_MAX);
  // The chain-A key for this nf is already present; the chain-B insert must still land.
  BOOST_REQUIRE(t.contains_key(NullifierTree::nf_key(chain, WordFromHex(cs["nf"].get_str()))));
  CheckInsert(t, WordFromHex(j["chain_id_b"].get_str()), cs, "chain_separation");
}

BOOST_AUTO_TEST_CASE(replay_is_rejected_without_disturbing_the_tree) {
  const UniValue j = LoadKat();
  const W12 chain = WordFromHex(j["chain_id"].get_str());
  const W12 nf = WordFromHex(j["replay"]["nf"].get_str());

  NullifierTree t;
  BOOST_REQUIRE(t.insert(chain, nf) != UINT64_MAX);
  const std::string after_first = HexW(t.root());

  BOOST_CHECK_MESSAGE(t.insert(chain, nf) == UINT64_MAX,
                      "re-inserting the same (chain_id, nf) must fail — this is what makes a release one-shot");
  BOOST_CHECK_MESSAGE(HexW(t.root()) == after_first, "a rejected replay must leave the root unchanged");
}

BOOST_AUTO_TEST_SUITE_END()
