// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Replays conformance/registry_kats.json against the RegistryTree. The registry holds every
// bridge pool's reserve, so it is the ledger a release debits against. Wrong roots or balance
// arithmetic would let releases be paid from a pool without the funds. The cases cover
// registration, locks, anchor advance, and checkpoint/revert exactness: a revert must restore
// the same root, since release application relies on it to be atomic. The chain id derivation
// is pinned from RegParams::param_words(), including the config word.
#include <consensus/registry_tree.hpp>
#include <ledger/word_codec.h>
#include <tx/transaction.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie_core::RegistryTree;
using specie_core::W12;
using specie_core::W12ZERO;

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

UniValue LoadKat(const char* path = "conformance/registry_kats.json") {
  std::ifstream f(path);
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open " << path);
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse " << path);
  return j;
}

void ReplayRegistrations(RegistryTree& t, const UniValue& j, std::vector<W12>& ids) {
  const UniValue& regs = j["registrations"];
  for (size_t i = 0; i < regs.size(); ++i) {
    const W12 cid = WordFromHex(regs[i]["chain_id"].get_str());
    ids.push_back(cid);
    BOOST_REQUIRE(t.register_chain(cid, WordFromHex(regs[i]["anchor_genesis"].get_str())) != UINT64_MAX);
  }
}

}

BOOST_AUTO_TEST_SUITE(registry_kat)

BOOST_AUTO_TEST_CASE(sentinel_seeded_genesis_root_and_constants) {
  const UniValue j = LoadKat();
  BOOST_CHECK_EQUAL(static_cast<int>(RegistryTree::DEPTH), j["depth"].getInt<int>());
  BOOST_CHECK_EQUAL(RegistryTree::DOM_REGISTRY,
                    static_cast<uint32_t>(std::strtoul(j["dom_registry"].get_str().c_str(), nullptr, 16)));

  RegistryTree t;
  BOOST_CHECK_EQUAL(HexW(t.root()), j["genesis_root"].get_str());
  BOOST_CHECK(j["genesis_root_is_not_r_genesis"].get_bool());
  BOOST_CHECK_MESSAGE(HexW(t.root()) != j["r_genesis"].get_str(),
                      "the sentinel-seeded registry genesis root must NOT equal R_genesis");
}

BOOST_AUTO_TEST_CASE(registration_sequence_reproduces_every_root) {
  const UniValue j = LoadKat();
  const UniValue& regs = j["registrations"];
  BOOST_REQUIRE(regs.isArray() && regs.size() > 0);

  RegistryTree t;
  for (size_t i = 0; i < regs.size(); ++i) {
    const UniValue& r = regs[i];
    BOOST_CHECK_MESSAGE(HexW(t.root()) == r["pre_root"].get_str(),
                        "registration " << i << " (" << r["name"].get_str() << "): pre_root must match the tree state");

    const uint64_t idx =
        t.register_chain(WordFromHex(r["chain_id"].get_str()), WordFromHex(r["anchor_genesis"].get_str()));
    BOOST_REQUIRE_MESSAGE(idx != UINT64_MAX, "registration " << i << " must succeed");
    BOOST_CHECK_EQUAL(idx, r["new_index"].getInt<uint64_t>());
    BOOST_CHECK_MESSAGE(HexW(t.root()) == r["post_root"].get_str(),
                        "registration " << i << ": post_root must match after the two-leaf splice");
  }
}

BOOST_AUTO_TEST_CASE(duplicate_registration_rejects_without_disturbing_the_tree) {
  const UniValue j = LoadKat();
  RegistryTree t;
  std::vector<W12> ids;
  ReplayRegistrations(t, j, ids);

  const std::string before = HexW(t.root());
  const W12 dup = WordFromHex(j["duplicate"]["chain_id"].get_str());
  BOOST_CHECK_MESSAGE(
      t.register_chain(dup, W12ZERO) == UINT64_MAX,
      "re-registering an existing chain_id must fail — a second record would give one chain two reserves");
  BOOST_CHECK_MESSAGE(HexW(t.root()) == before, "a rejected duplicate must leave the root unchanged");
}

BOOST_AUTO_TEST_CASE(lock_credits_the_reserve_and_matches_roots) {
  const UniValue j = LoadKat();
  const UniValue& l = j["lock"];
  RegistryTree t;
  std::vector<W12> ids;
  ReplayRegistrations(t, j, ids);

  const W12 cid = RegistryTree::limb0(l["chain_id"].getInt<uint32_t>());
  BOOST_REQUIRE_MESSAGE(t.contains(cid), "the lock vector's chain must be one of the registered chains");
  BOOST_CHECK_EQUAL(HexW(t.root()), l["pre_root"].get_str());
  BOOST_REQUIRE(t.credit(cid, l["amount"].getInt<uint64_t>()) == RegistryTree::Err::Ok);
  BOOST_CHECK_EQUAL(t.balance(cid), l["balance_after"].getInt<uint64_t>());
  BOOST_CHECK_MESSAGE(
      HexW(t.root()) == l["post_root"].get_str(),
      "a credit is an IN-PLACE leaf rewrite, not a splice — a wrong root here means the balance is being "
      "committed differently than the reference commits it");
}

BOOST_AUTO_TEST_CASE(debit_rejects_underflow_and_drains_exactly) {
  const UniValue j = LoadKat();
  const UniValue& l = j["lock"];
  RegistryTree t;
  std::vector<W12> ids;
  ReplayRegistrations(t, j, ids);
  const W12 cid = RegistryTree::limb0(l["chain_id"].getInt<uint32_t>());
  BOOST_REQUIRE(t.credit(cid, l["amount"].getInt<uint64_t>()) == RegistryTree::Err::Ok);
  const uint64_t bal = l["balance_after"].getInt<uint64_t>();
  BOOST_REQUIRE_EQUAL(t.balance(cid), bal);
  const std::string credited = HexW(t.root());

  BOOST_CHECK_MESSAGE(t.debit(cid, bal + 1) == RegistryTree::Err::Underflow, "debit of balance+1 must underflow");
  BOOST_CHECK_EQUAL(t.balance(cid), bal);
  BOOST_CHECK_MESSAGE(HexW(t.root()) == credited, "a rejected debit must leave the root unchanged");

  BOOST_CHECK_MESSAGE(t.debit(cid, bal) == RegistryTree::Err::Ok, "debit of exactly the balance must succeed");
  BOOST_CHECK_EQUAL(t.balance(cid), 0u);
  BOOST_CHECK_MESSAGE(HexW(t.root()) == l["pre_root"].get_str(),
                      "draining the credited amount restores the pre-lock leaf, hence the pre-lock root");
}

// spec: rule:staticanchor
BOOST_AUTO_TEST_CASE(anchor_advance_is_monotone) {
  const UniValue j = LoadKat();
  const UniValue& a = j["advance"];
  RegistryTree t;
  std::vector<W12> ids;
  ReplayRegistrations(t, j, ids);

  // The KAT sequence is registrations, then the lock, then the advance.
  const UniValue& l = j["lock"];
  BOOST_REQUIRE(t.credit(RegistryTree::limb0(l["chain_id"].getInt<uint32_t>()), l["amount"].getInt<uint64_t>()) ==
                RegistryTree::Err::Ok);

  const W12 cid = RegistryTree::limb0(a["chain_id"].getInt<uint32_t>());
  BOOST_REQUIRE_MESSAGE(t.contains(cid), "the advance vector's chain must be one of the registered chains");
  const W12 anchor = WordFromHex(a["anchor_state"].get_str());
  const uint32_t mono = a["mono_after"].getInt<uint32_t>();

  if (a.exists("pre_root"))
    BOOST_CHECK_EQUAL(HexW(t.root()), a["pre_root"].get_str());
  BOOST_REQUIRE(t.advance(cid, anchor, mono) == RegistryTree::Err::Ok);
  const std::string after = HexW(t.root());
  if (a.exists("post_root"))
    BOOST_CHECK_MESSAGE(after == a["post_root"].get_str(),
                        "advance post_root must match the KAT (got=" << after << ")");

  if (a.exists("non_monotone_rejects") && a["non_monotone_rejects"].get_bool()) {
    BOOST_CHECK_MESSAGE(t.advance(cid, anchor, mono) != RegistryTree::Err::Ok,
                        "re-advancing to the SAME mono must reject — advance requires strictly increasing mono, or a "
                        "stale anchor could be re-presented as current");
    BOOST_CHECK_MESSAGE(HexW(t.root()) == after, "a rejected advance must not journal or move the root");
  }
}

BOOST_AUTO_TEST_CASE(checkpoint_revert_restores_the_root_exactly) {
  const UniValue j = LoadKat();
  RegistryTree t;
  std::vector<W12> ids;
  ReplayRegistrations(t, j, ids);

  const std::string tip = HexW(t.root());
  const size_t cp = t.checkpoint();

  BOOST_REQUIRE(t.register_chain(RegistryTree::chain_id_fold({RegistryTree::limb0(0xFEED)}), W12ZERO) != UINT64_MAX);
  BOOST_REQUIRE(t.credit(ids[0], 12345) == RegistryTree::Err::Ok);
  BOOST_REQUIRE(t.advance(ids[0], RegistryTree::limb0(0xABCD), 99) == RegistryTree::Err::Ok);
  BOOST_CHECK_MESSAGE(HexW(t.root()) != tip,
                      "the mutations must actually move the root, or the revert "
                      "below would pass vacuously");

  t.revert_to(cp);
  BOOST_CHECK_MESSAGE(HexW(t.root()) == tip,
                      "revert_to must restore the root EXACTLY — apply_releases relies on this for atomicity, and a "
                      "near-miss here is a consensus divergence rather than a test failure");

  if (j["root_trip"].exists("root_exact"))
    BOOST_CHECK(j["root_trip"]["root_exact"].get_bool());
}

BOOST_AUTO_TEST_CASE(chain_id_derivation_matches) {
  const UniValue j = LoadKat();
  const UniValue& d = j["chain_id_derivation"];
  const UniValue& pw = d["param_words"];

  BOOST_CHECK_MESSAGE(
      pw.size() == 5,
      "RegParams folds 5 words under digest program (4 descriptor — burn_contract, anchor_genesis, recovery_rule, "
      "release_vk_commit — plus the config Word packing envelope_version and staleness_window); a 7-word "
      "vector is a relic");

  std::vector<W12> words;
  for (size_t i = 0; i < pw.size(); ++i)
    words.push_back(WordFromHex(pw[i].get_str()));

  BOOST_CHECK_MESSAGE(
      HexW(RegistryTree::chain_id_fold(words)) == d["chain_id"].get_str(),
      "chain_id = fold over acc=[DOM_CHAIN_ID,0^11], acc=h2(acc,W_i) — now over the REAL enc(params), so "
      "this pins the derivation and not merely the recurrence");
  BOOST_CHECK_EQUAL(RegistryTree::DOM_CHAIN_ID,
                    static_cast<uint32_t>(std::strtoul(d["dom_chain_id"].get_str().c_str(), nullptr, 16)));

  // Production RegParamsChainId over RegParams built from the same words; cfg limb 0 is
  // envelope_version and limb 1 is staleness_window, the rest must be zero.
  BOOST_REQUIRE_EQUAL(words.size(), 5u);
  auto to_word = [](const W12& w) {
    specie::tx::Word out{};
    specie::ledger::WordToBytes(w.data(), out.data());
    return out;
  };
  for (size_t i = 2; i < 12; ++i)
    BOOST_REQUIRE_MESSAGE(words[4][i] == 0, "cfg word limb " << i << " must be zero");
  specie::tx::SpecieTransaction::RegParams rp;
  rp.burn_contract = to_word(words[0]);
  rp.anchor_genesis = to_word(words[1]);
  rp.recovery_rule = to_word(words[2]);
  rp.release_vk_commit = to_word(words[3]);
  rp.envelope_version = words[4][0];
  rp.staleness_window = words[4][1];
  const specie::tx::Word cid = specie::tx::RegParamsChainId(rp);
  W12 cid_limbs{};
  specie::ledger::WordFromBytes(cid.data(), cid_limbs.data());
  BOOST_CHECK_MESSAGE(HexW(cid_limbs) == d["chain_id"].get_str(),
                      "specie::tx::RegParamsChainId == chain_id_derivation.chain_id (got=" << HexW(cid_limbs) << ")");
}

BOOST_AUTO_TEST_CASE(bridge_lock_matches_registered_and_reserved_cases) {
  const UniValue kat = LoadKat("conformance/bridge_lock_kats.json");
  const auto word = [](const UniValue& limbs) {
    W12 result{};
    BOOST_REQUIRE_EQUAL(limbs.size(), result.size());
    for (size_t i = 0; i < result.size(); ++i)
      result[i] = limbs[i].getInt<uint32_t>();
    return result;
  };
  RegistryTree r;
  const auto registered = word(kat["registered"]["chain_id"]);
  const auto reserved = word(kat["reserved"]["chain_id"]);
  const uint64_t amount = kat["amount"].getInt<uint64_t>();
  BOOST_REQUIRE_EQUAL(r.register_chain(registered, word(kat["anchor_genesis"])),
                      kat["registered"]["slot"].getInt<uint64_t>());
  BOOST_REQUIRE_EQUAL(HexW(r.root()), kat["pre_root"].get_str());
  BOOST_REQUIRE(reserved == W12ZERO);
  BOOST_CHECK_EQUAL(kat["reserved"]["reject"].get_str(), "BridgeLockUnregisteredChain");
  BOOST_REQUIRE(r.credit(reserved, amount) == RegistryTree::Err::NotRegistered);
  BOOST_CHECK_EQUAL(HexW(r.root()), kat["reserved"]["post_root"].get_str());
  BOOST_REQUIRE(r.credit(registered, amount) == RegistryTree::Err::Ok);
  BOOST_CHECK_EQUAL(HexW(r.root()), kat["registered"]["post_root"].get_str());
}

BOOST_AUTO_TEST_CASE(sentinel_zero_chain_id_is_not_registered) {
  RegistryTree r;
  const W12 zero{};
  const W12 root0 = r.root();

  BOOST_CHECK_EQUAL(r.index_of(zero), UINT64_MAX);
  BOOST_CHECK(!r.contains(zero));
  BOOST_CHECK_EQUAL(r.register_chain(zero, zero), UINT64_MAX);
  BOOST_CHECK(r.credit(zero, 21084) == RegistryTree::Err::NotRegistered);
  BOOST_CHECK(r.debit(zero, 1) == RegistryTree::Err::NotRegistered);
  BOOST_CHECK(r.advance(zero, zero, 1) == RegistryTree::Err::NotRegistered);
  BOOST_CHECK(r.root() == root0);
}

BOOST_AUTO_TEST_SUITE_END()
