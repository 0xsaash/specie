// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Gates the bridge-in release layer against conformance/bridge_release_kats.json. Release is
// the bridge-in reserve accounting: a wrong debit or missed nullifier splice would let
// unbacked value leave a pool. Covers the registry debit, the nullifier splice and atomicity
// on reject, plus boundary cases and the ramp no-op. Scope: coin insertion, anchor acceptance,
// batch-proof binding and the net/gross fee split are separate layers and are not exercised
// here.
#include <consensus/bridge_release.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using namespace specie_core;

namespace {

// spec: rule:releaseheight
constexpr uint64_t kPostRamp = AGG_LAG + 1;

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

UniValue LoadKat() {
  std::ifstream f("conformance/bridge_release_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/bridge_release_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse bridge_release_kats.json");
  return j;
}

W12 Wof(uint32_t x) {
  return RegistryTree::limb0(x);
}

void Fund(RegistryTree& reg, W12& cid_a, W12& cid_b) {
  cid_a = RegistryTree::chain_id_fold({Wof(0xA1), Wof(0xA2)});
  cid_b = RegistryTree::chain_id_fold({Wof(0xB1), Wof(0xB2)});
  reg.register_chain(cid_a, W12ZERO);
  reg.register_chain(cid_b, W12ZERO);
  reg.credit(cid_a, 300000);
  reg.credit(cid_b, 250000);
}

}

BOOST_AUTO_TEST_SUITE(bridge_release_kat)

BOOST_AUTO_TEST_CASE(release_block_reproduces_the_conformance_post_roots) {
  const UniValue j = LoadKat();

  RegistryTree registry;
  NullifierTree nullifier;
  W12 cid_a{}, cid_b{};
  Fund(registry, cid_a, cid_b);

  BOOST_REQUIRE_EQUAL(HexW(registry.root()), j["pre_registry_root"].get_str());
  BOOST_REQUIRE_EQUAL(HexW(nullifier.root()), j["pre_nullifier_root"].get_str());

  const UniValue& blk = j["block"];
  BOOST_REQUIRE(blk.isArray() && blk.size() == 3);
  std::vector<Release> block;
  for (size_t i = 0; i < blk.size(); ++i)
    block.push_back(Release{WordFromHex(blk[i]["chain_id"].get_str()),
                            blk[i]["amount"].getInt<uint64_t>(),
                            WordFromHex(blk[i]["nf"].get_str())});

  BOOST_REQUIRE(apply_releases(registry, nullifier, block, kPostRamp) == ReleaseError::Ok);
  BOOST_CHECK_EQUAL(HexW(registry.root()), j["post_registry_root"].get_str());
  BOOST_CHECK_EQUAL(HexW(nullifier.root()), j["post_nullifier_root"].get_str());

  const UniValue& after = j["balance_after"];
  BOOST_REQUIRE(after.isArray() && after.size() == 2);
  for (size_t i = 0; i < after.size(); ++i)
    BOOST_CHECK_EQUAL(registry.balance(WordFromHex(after[i]["chain_id"].get_str())),
                      after[i]["balance"].getInt<uint64_t>());
}

BOOST_AUTO_TEST_CASE(intra_block_duplicate_nullifier_rejects_atomically) {
  RegistryTree reg;
  NullifierTree nf_tree;
  W12 a{}, b{};
  Fund(reg, a, b);
  const std::string r0 = HexW(reg.root()), n0 = HexW(nf_tree.root());

  const W12 nfx = NullifierTree::limb0(11);
  const std::vector<Release> dup = {{a, 30000, nfx}, {a, 30000, nfx}};
  BOOST_CHECK(apply_releases(reg, nf_tree, dup, kPostRamp) == ReleaseError::ReplayedNullifier);
  BOOST_CHECK_MESSAGE(HexW(reg.root()) == r0 && HexW(nf_tree.root()) == n0,
                      "a rejected release block must leave BOTH roots exactly as they were — the first release in this "
                      "block was applied before the second failed, so anything less than a full revert leaks it");
}

BOOST_AUTO_TEST_CASE(same_nullifier_on_different_chains_is_not_a_duplicate) {
  RegistryTree reg;
  NullifierTree nf_tree;
  W12 a{}, b{};
  Fund(reg, a, b);

  const W12 nfx = NullifierTree::limb0(11);
  const std::vector<Release> cross = {{a, 30000, nfx}, {b, 30000, nfx}};
  BOOST_CHECK_MESSAGE(apply_releases(reg, nf_tree, cross, kPostRamp) == ReleaseError::Ok,
                      "the same nf on DIFFERENT chains must apply — the key is (chain_id, nf)");
}

BOOST_AUTO_TEST_CASE(reserve_underflow_rejects_atomically) {
  RegistryTree reg;
  NullifierTree nf_tree;
  W12 a{}, b{};
  Fund(reg, a, b);
  const std::string r0 = HexW(reg.root()), n0 = HexW(nf_tree.root());

  const std::vector<Release> over = {{b, 130000, NullifierTree::limb0(1)}, {b, 130000, NullifierTree::limb0(2)}};
  BOOST_CHECK(apply_releases(reg, nf_tree, over, kPostRamp) == ReleaseError::ReserveUnderflow);
  BOOST_CHECK_MESSAGE(HexW(reg.root()) == r0 && HexW(nf_tree.root()) == n0,
                      "an overdrawn block must revert entirely — a half-applied one debits real reserve for a release "
                      "that was never granted");
}

BOOST_AUTO_TEST_CASE(pool_below_former_threshold_can_release) {
  RegistryTree reg;
  NullifierTree nf_tree;
  W12 a{}, b{};
  Fund(reg, a, b);

  const W12 low = RegistryTree::chain_id_fold({Wof(0xC1)});
  reg.register_chain(low, W12ZERO);
  reg.credit(low, 210000 - 1);

  const std::vector<Release> ok = {{low, 100, NullifierTree::limb0(11)}};
  BOOST_CHECK_MESSAGE(apply_releases(reg, nf_tree, ok, kPostRamp) == ReleaseError::Ok,
                      "a pool below the former MIN_INITIAL_LOCK must now release when its reserve covers the gross "
                      "debit — the pool-active floor was removed, so a positive reserve is no longer stranded");
}

BOOST_AUTO_TEST_CASE(unregistered_chain_cannot_release) {
  RegistryTree reg;
  NullifierTree nf_tree;
  W12 a{}, b{};
  Fund(reg, a, b);

  const W12 unknown = RegistryTree::chain_id_fold({Wof(0xD1), Wof(0xD2)});
  const std::vector<Release> orphan = {{unknown, 100, NullifierTree::limb0(11)}};
  BOOST_CHECK_MESSAGE(apply_releases(reg, nf_tree, orphan, kPostRamp) == ReleaseError::NotRegistered,
                      "a chain with no registry record has no reserve to debit — releasing from it would be minting");
}

BOOST_AUTO_TEST_CASE(release_boundary_battery_pins_the_vendored_authority) {
  const UniValue j = LoadKat();
  const UniValue& cases = j["boundary_cases"];
  BOOST_REQUIRE_MESSAGE(cases.isArray() && cases.size() == 8, "boundary_cases: expected 8 vectors");

  auto err_of = [](const std::string& s) -> ReleaseError {
    if (s == "Ok")
      return ReleaseError::Ok;
    if (s == "NotRegistered")
      return ReleaseError::NotRegistered;
    if (s == "InactivePool")
      return ReleaseError::InactivePool;
    if (s == "ReserveUnderflow")
      return ReleaseError::ReserveUnderflow;
    if (s == "ReplayedNullifier")
      return ReleaseError::ReplayedNullifier;
    BOOST_FAIL("unknown expect verdict: " + s);
    return ReleaseError::Ok;
  };

  for (size_t i = 0; i < cases.size(); ++i) {
    const UniValue& c = cases[i];
    const std::string name = c["name"].get_str();
    const W12 cid = WordFromHex(c["chain_id"].get_str());
    RegistryTree reg;
    NullifierTree nf_tree;
    reg.register_chain(cid, W12ZERO);
    reg.credit(cid, c["balance"].getInt<uint64_t>());

    std::vector<Release> block;
    const UniValue& rels = c["releases"];
    for (size_t k = 0; k < rels.size(); ++k)
      block.push_back(Release{cid, rels[k]["amount"].getInt<uint64_t>(), WordFromHex(rels[k]["nf"].get_str())});

    const ReleaseError got = apply_releases(reg, nf_tree, block, kPostRamp);
    BOOST_CHECK_MESSAGE(got == err_of(c["expect"].get_str()),
                        "boundary '" << name << "': verdict " << static_cast<int>(got) << " != expect "
                                     << c["expect"].get_str());
    BOOST_CHECK_MESSAGE(reg.balance(cid) == c["balance_after"].getInt<uint64_t>(),
                        "boundary '" << name << "': balance_after " << reg.balance(cid)
                                     << " != " << c["balance_after"].getInt<uint64_t>());
  }
}

// spec: rule:releaseheight
BOOST_AUTO_TEST_CASE(ramp_release_is_a_noop) {
  RegistryTree reg;
  NullifierTree nf_tree;
  W12 a{}, b{};
  Fund(reg, a, b);
  const std::string r0 = HexW(reg.root()), n0 = HexW(nf_tree.root());
  const uint64_t bal_a0 = reg.balance(a);

  const std::vector<Release> block = {{a, 30000, NullifierTree::limb0(77)}};

  for (uint64_t h = 0; h <= AGG_LAG; ++h) {
    BOOST_CHECK_MESSAGE(apply_releases(reg, nf_tree, block, h) == ReleaseError::Ok,
                        "ramp release at height " << h << " must return Ok (no-op)");
    BOOST_CHECK_MESSAGE(HexW(reg.root()) == r0 && HexW(nf_tree.root()) == n0 && reg.balance(a) == bal_a0,
                        "ramp release at height " << h << " must touch NO state (roots + balance unchanged)");
  }

  BOOST_REQUIRE(apply_releases(reg, nf_tree, block, kPostRamp) == ReleaseError::Ok);
  BOOST_CHECK_MESSAGE(reg.balance(a) < bal_a0, "post-ramp the same release must debit the reserve");
  BOOST_CHECK(HexW(nf_tree.root()) != n0);
}

BOOST_AUTO_TEST_SUITE_END()
