// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// csm_forkchoice_differential: differential fork-choice test.
// Drives the real ChainstateManager with random accept, invalidate and reconsider operations over a
// tree of headers with arbitrary work. After every operation the node's tip is compared with an
// independent model of the rule: the maximum-chainwork block whose whole ancestry is non-failed.
// The model is computed from the operations, so a wrong tip choice is caught directly.
// Headers get distinct difficulty bits (contextual checks skipped) so that a heavier, shorter chain
// can beat a longer one.

#include "util/csm_setup.h"

#include <chain.h>
#include <arith_uint256.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <map>
#include <random>
#include <vector>

using specie::test::CsmHarness;
using specie::test::CsmHeader;

namespace {

struct Model {
  struct B {
    uint256 parent;
    arith_uint256 work;
    bool failed{false};
  };
  std::map<uint256, B> blocks;
  uint256 genesis;

  void add(const uint256& h, const uint256& parent, const arith_uint256& work) { blocks[h] = {parent, work, false}; }

  bool unconnectable(const uint256& h) const {
    uint256 cur = h;
    for (;;) {
      auto it = blocks.find(cur);
      if (it == blocks.end())
        return true;
      if (it->second.failed)
        return true;
      if (cur == genesis)
        return false;
      cur = it->second.parent;
    }
  }
  bool is_ancestor(const uint256& anc, const uint256& h) const {
    uint256 cur = h;
    for (;;) {
      if (cur == anc)
        return true;
      auto it = blocks.find(cur);
      if (it == blocks.end() || cur == genesis)
        return false;
      cur = it->second.parent;
    }
  }
  void invalidate_subtree(const uint256& root) {
    for (auto& [h, b] : blocks)
      if (is_ancestor(root, h))
        b.failed = true;
  }
  void reconsider(const uint256& root) {
    for (auto& [h, b] : blocks)
      if (is_ancestor(root, h) || is_ancestor(h, root))
        b.failed = false;
  }
  std::vector<uint256> expected_tips() const {
    arith_uint256 best{0};
    for (const auto& [h, b] : blocks)
      if (!unconnectable(h) && b.work > best)
        best = b.work;
    std::vector<uint256> out;
    for (const auto& [h, b] : blocks)
      if (!unconnectable(h) && b.work == best)
        out.push_back(h);
    return out;
  }
};

constexpr int STEPS = 400;

void RunDifferential(uint32_t seed) {
  CsmHarness h;
  h.csm->TestSetSkipContextualChecks(true);

  Model m;
  m.genesis = h.genesis_hash;
  m.add(h.genesis_hash, uint256(), h.Lookup(h.genesis_hash)->nChainWork);

  std::vector<uint32_t> bitset;
  {
    arith_uint256 t;
    t.SetCompact(h.powbits);
    for (int k = 0; k < 4; ++k) {
      arith_uint256 tk = t;
      tk >>= k;
      bitset.push_back(tk.GetCompact());
    }
  }

  std::vector<uint256> all{h.genesis_hash};
  std::vector<uint256> invalidated;
  std::mt19937 rng(seed);
  int salt = 1;

  auto check = [&](int step) {
    h.Activate();
    const ::CBlockIndex* tip = h.Tip();
    BOOST_REQUIRE(tip);
    const auto exp = m.expected_tips();
    bool ok = false;
    for (const auto& e : exp)
      if (e == tip->GetBlockHash()) {
        ok = true;
        break;
      }
    BOOST_CHECK_MESSAGE(ok,
                        "step " << step << ": node tip " << tip->GetBlockHash().ToString().substr(0, 12) << " (work "
                                << tip->nChainWork.ToString().substr(0, 12) << ") not in the model's " << exp.size()
                                << "-element max-work set");
  };

  for (int step = 0; step < STEPS; ++step) {
    const unsigned roll = rng() % 100u;

    if (roll < 60 || all.size() < 4) {
      std::vector<uint256> parents;
      for (const auto& hsh : all)
        if (!m.unconnectable(hsh))
          parents.push_back(hsh);
      const uint256 parent = parents[rng() % parents.size()];
      const uint32_t nbits = bitset[rng() % bitset.size()];
      ::CBlockHeader hdr = CsmHeader(parent, h.base_time + static_cast<uint32_t>(salt) * 600u, salt, nbits);
      ++salt;
      ::CBlockIndex* pi = h.Accept(hdr);
      BOOST_REQUIRE_MESSAGE(pi, "step " << step << ": Accept rejected a well-formed header");
      m.add(hdr.GetHash(), parent, pi->nChainWork);
      all.push_back(hdr.GetHash());
    } else if (roll < 85) {
      std::vector<uint256> targets;
      for (const auto& hsh : all)
        if (hsh != h.genesis_hash && !m.unconnectable(hsh))
          targets.push_back(hsh);
      if (targets.empty()) {
        check(step);
        continue;
      }
      const uint256 tgt = targets[rng() % targets.size()];
      BOOST_REQUIRE(h.csm->InvalidateBlock(tgt));
      m.invalidate_subtree(tgt);
      invalidated.push_back(tgt);
    } else {
      if (invalidated.empty()) {
        check(step);
        continue;
      }
      const size_t idx = rng() % invalidated.size();
      const uint256 tgt = invalidated[idx];
      invalidated.erase(invalidated.begin() + idx);
      BOOST_REQUIRE(h.csm->ReconsiderBlock(tgt));
      m.reconsider(tgt);
    }

    check(step);
  }

  BOOST_TEST_MESSAGE("csm_forkchoice_differential seed " << seed << ": " << all.size()
                                                         << " blocks, model agreed on every op");
}

}

BOOST_AUTO_TEST_SUITE(csm_forkchoice_differential)

BOOST_AUTO_TEST_CASE(random_tree_tip_matches_independent_model) {
  for (uint32_t i = 0; i < 32; ++i)
    RunDifferential(0xC0FFEEu + i * 0x9E3779B1u);
}

BOOST_AUTO_TEST_SUITE_END()
