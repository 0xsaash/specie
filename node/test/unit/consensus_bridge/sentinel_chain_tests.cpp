// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// The bridge registry's sentinel leaf (index 0, chain_id 0^48) must never be reachable as a
// chain. A fresh registry must not report 0^48 as registered; crediting it (the v2-lock reserve
// path) must fail and leave the sentinel balance and bridge root untouched; the v2-lock consensus
// gate must reject it as unregistered before any state lookup; and apply_releases must refuse a
// release targeting it. Chain 0^48 is reserved by the sorted-indexed-tree design as the empty
// sentinel covering [0, inf) — consensus must reject it as a chain identity, on a par with the
// all-zero coin commitment (CommitmentIsEmpty).

#include <consensus/bridge_release.hpp>
#include <consensus/ledger.hpp>
#include <consensus/registry_tree.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <set>
#include <vector>

using specie_core::apply_releases;
using specie_core::FeeCtx;
using specie_core::FLOOR;
using specie_core::F_FEE;
using specie_core::NullifierTree;
using specie_core::Output;
using specie_core::Params;
using specie_core::RegistryTree;
using specie_core::Reject;
using specie_core::Release;
using specie_core::ReleaseError;
using specie_core::StateTree;
using specie_core::validate_bridge_lock;
using specie_core::W12;

namespace {

const W12 kZero{};

std::vector<Output> OneCoin(uint64_t amount, uint32_t owner_tag, uint32_t salt_tag) {
  std::vector<Output> v(1);
  v[0].amount = amount;
  v[0].owner[0] = owner_tag;
  v[0].salt[0] = salt_tag;
  return v;
}

}  // namespace

BOOST_AUTO_TEST_SUITE(sentinel_chain)

// A fresh registry holds only the sentinel; chain 0^48 is not a registered chain.
BOOST_AUTO_TEST_CASE(fresh_registry_does_not_contain_zero_chain) {
  RegistryTree reg;
  BOOST_CHECK(!reg.contains(kZero));
}

// Crediting chain 0^48 is the v2-lock reserve path; it must not mutate the sentinel leaf.
BOOST_AUTO_TEST_CASE(credit_rejects_zero_chain) {
  RegistryTree reg;
  BOOST_CHECK(reg.credit(kZero, 21084) != RegistryTree::Err::Ok);
  BOOST_CHECK_EQUAL(reg.balance(kZero), 0);
}

// The v2-lock gate must reject chain 0^48 as unregistered; with the output at or above FLOOR
// and inputs absent from the state tree, the ONLY acceptable reject is UnregisteredChain.
BOOST_AUTO_TEST_CASE(lock_gate_rejects_zero_chain) {
  RegistryTree reg;
  StateTree st(30);
  Params p{F_FEE, FLOOR};
  FeeCtx fx{2, 100};
  std::set<uint32_t> consumed, created;
  const Reject r = validate_bridge_lock(OneCoin(50000, 1, 2),
                                        OneCoin(30000, 3, 4),
                                        kZero,
                                        21084,
                                        /*mint_selector=*/0,
                                        st,
                                        reg,
                                        p,
                                        fx,
                                        /*fee_max=*/40000,
                                        consumed,
                                        created,
                                        /*block_registered=*/nullptr);
  BOOST_CHECK(r == Reject::BridgeLockUnregisteredChain);
}

// A release targeting chain 0^48 is a fake release; it must not debit the sentinel.
BOOST_AUTO_TEST_CASE(apply_releases_rejects_zero_chain) {
  RegistryTree reg;
  NullifierTree nf;
  std::vector<Release> rels(1);
  rels[0].chain_id = kZero;
  rels[0].amount = 25000;
  rels[0].nf[0] = 7;
  BOOST_CHECK(apply_releases(reg, nf, rels, /*height=*/100) == ReleaseError::NotRegistered);
}

BOOST_AUTO_TEST_SUITE_END()
