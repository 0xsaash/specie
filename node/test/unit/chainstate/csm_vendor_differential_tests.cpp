// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Differential test of Specie's fork choice against Bitcoin's own code.
// Random sequences of accept, invalidate and reconsider operations run through the real
// ChainstateManager. After each operation the candidate set is rebuilt from the shared block index
// with Bitcoin's verbatim code, and Bitcoin's FindMostWorkChain must select a tip of the same
// cumulative work as the one Specie activated. The oracle runs twice: once with its active chain set
// to Specie's tip, and once from genesis, so its answer does not start from Specie's choice. Every
// block on Specie's active chain must also have data and not be failed.
// Work is compared, not tip hash: equal-work siblings may legitimately be chosen either way.
// Two modes: in-order (bodies arrive with headers) and out-of-order (bodies arrive separately in
// random order), which exercises body-aware admission and the missing-data ancestry walk.

#include "util/csm_setup.h"

#include <chainstate/vendor/vendored_chainstate.hpp>
#include <chainstate/vendor/block_manager_adapter.hpp>
#include <chainstate/body_store.hpp>
#include <chain.h>
#include <arith_uint256.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <filesystem>
#include <random>
#include <vector>

using specie::test::CsmHarness;
using specie::test::CsmHeader;
using specie::chainstate::vendor::VendoredChainstate;
using specie::chainstate::vendor::VendoredChainstateManager;
using specie::chainstate::vendor::VendorBlockManager;

namespace {

struct HaveDataSink : specie::chainstate::IStateCommitSink {
  Result OnConnect(::CBlockIndex&) override { return Result::COMMITTED; }
  Result OnDisconnect(const ::CBlockIndex&) override { return Result::COMMITTED; }
  bool HasConnectableBody(const ::CBlockIndex& index) const override { return (index.nStatus & BLOCK_HAVE_DATA) != 0; }
};

void RunVendorDifferential(uint32_t seed, bool out_of_order) {
  CsmHarness h;
  HaveDataSink sink;
  h.csm->SetCommitSink(&sink);
  h.csm->TestSetSkipContextualChecks(true);

  ::CBlockIndex* g = h.csm->BlockManagerForRecovery().LookupBlockIndex(h.genesis_hash);
  BOOST_REQUIRE(g);
  g->nTx = 1;
  g->m_chain_tx_count = 1;
  g->nStatus |= BLOCK_HAVE_DATA;

  const std::filesystem::path bdir = std::filesystem::temp_directory_path() / "specie_vendor_diff_bodies";
  std::filesystem::create_directories(bdir);
  specie::chainstate::BodyStore bodies(bdir);
  VendorBlockManager vbm(h.csm->BlockManagerForRecovery(), bodies);
  VendoredChainstateManager vcm;
  VendoredChainstate vc(vbm, vcm);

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
  std::vector<uint256> pending_body;
  std::vector<uint256> invalidated;
  std::mt19937 rng(seed);
  int salt = 1;

  auto deliver_body = [&](::CBlockIndex* B) {
    B->nStatus |= BLOCK_HAVE_DATA;
    h.csm->ReceivedBlockTransactions(B, 1);
  };

  auto compare = [&](int step) {
    BOOST_REQUIRE(h.csm->ActivateBestChain(nullptr));
    const ::CBlockIndex* rTip = h.csm->GetTip();
    BOOST_REQUIRE(rTip);

    vc.m_chain.SetTip(*const_cast<::CBlockIndex*>(rTip));
    vc.setBlockIndexCandidates.clear();
    vcm.m_best_invalid = nullptr;
    vbm.m_blocks_unlinked.clear();
    for (auto& [hash, blk] : h.csm->BlockManagerForRecovery().GetMutableBlockIndex()) {
      if ((blk.nStatus & BLOCK_HAVE_DATA) && blk.HaveNumChainTxs() && !(blk.nStatus & BLOCK_FAILED_VALID))
        vc.TryAddBlockIndexCandidate(&blk);
    }
    ::CBlockIndex* vSel = vc.FindMostWorkChain();
    BOOST_REQUIRE(vSel);

    BOOST_CHECK_MESSAGE(vSel->nChainWork == rTip->nChainWork,
                        "seed " << std::hex << seed << " step " << std::dec << step << (out_of_order ? " [ooo]" : "")
                                << ": Specie tip " << rTip->GetBlockHash().ToString().substr(0, 12) << " (work "
                                << rTip->nChainWork.ToString().substr(0, 12) << ") != Bitcoin FindMostWorkChain "
                                << vSel->GetBlockHash().ToString().substr(0, 12) << " (work "
                                << vSel->nChainWork.ToString().substr(0, 12) << ")");

    vc.m_chain.SetTip(*g);
    vc.setBlockIndexCandidates.clear();
    vcm.m_best_invalid = nullptr;
    vbm.m_blocks_unlinked.clear();
    for (auto& [hash, blk] : h.csm->BlockManagerForRecovery().GetMutableBlockIndex()) {
      if ((blk.nStatus & BLOCK_HAVE_DATA) && blk.HaveNumChainTxs() && !(blk.nStatus & BLOCK_FAILED_VALID))
        vc.TryAddBlockIndexCandidate(&blk);
    }
    ::CBlockIndex* vFresh = vc.FindMostWorkChain();
    BOOST_REQUIRE(vFresh);
    BOOST_CHECK_MESSAGE(vFresh->nChainWork == rTip->nChainWork,
                        "seed " << std::hex << seed << " step " << std::dec << step << (out_of_order ? " [ooo]" : "")
                                << ": Specie tip work " << rTip->nChainWork.ToString().substr(0, 12)
                                << " != Bitcoin FindMostWorkChain from genesis, work "
                                << vFresh->nChainWork.ToString().substr(0, 12));

    for (const ::CBlockIndex* p = rTip; p; p = p->pprev)
      BOOST_CHECK_MESSAGE((p->nStatus & BLOCK_HAVE_DATA) && !(p->nStatus & BLOCK_FAILED_VALID),
                          "seed " << std::hex << seed << " step " << std::dec << step
                                  << ": the active chain holds a block at height " << p->nHeight
                                  << " that is failed or has no data");
  };

  auto pick_parent = [&]() -> uint256 {
    std::vector<uint256> parents;
    for (const auto& hsh : all) {
      const ::CBlockIndex* p = h.csm->LookupBlockIndex(hsh);
      if (p && !(p->nStatus & BLOCK_FAILED_VALID))
        parents.push_back(hsh);
    }
    return parents.empty() ? h.genesis_hash : parents[rng() % parents.size()];
  };

  for (int step = 0; step < 300; ++step) {
    const unsigned roll = rng() % 100u;
    const bool do_deliver = out_of_order && !pending_body.empty() && roll >= 40 && roll < 65;

    if (roll < 40 || all.size() < 4) {
      const uint256 parent = pick_parent();
      const uint32_t nbits = bitset[rng() % bitset.size()];
      ::CBlockHeader hdr = CsmHeader(parent, h.base_time + static_cast<uint32_t>(salt) * 600u, salt, nbits);
      ++salt;
      specie::validation::ValidationState st;
      ::CBlockIndex* B = h.csm->AcceptBlockHeader(hdr, st);
      BOOST_REQUIRE_MESSAGE(B, "step " << step << ": Accept rejected a well-formed header");
      all.push_back(hdr.GetHash());
      if (out_of_order)
        pending_body.push_back(hdr.GetHash());
      else
        deliver_body(B);
    } else if (do_deliver) {
      const size_t idx = rng() % pending_body.size();
      const uint256 hsh = pending_body[idx];
      pending_body.erase(pending_body.begin() + idx);
      ::CBlockIndex* B = h.csm->BlockManagerForRecovery().LookupBlockIndex(hsh);
      if (B && !(B->nStatus & BLOCK_FAILED_VALID))
        deliver_body(B);
    } else if (roll < 85) {
      std::vector<uint256> targets;
      for (const auto& hsh : all) {
        if (hsh == h.genesis_hash)
          continue;
        const ::CBlockIndex* b = h.csm->LookupBlockIndex(hsh);
        if (b && !(b->nStatus & BLOCK_FAILED_VALID))
          targets.push_back(hsh);
      }
      if (targets.empty()) {
        compare(step);
        continue;
      }
      const uint256 tgt = targets[rng() % targets.size()];
      BOOST_REQUIRE(h.csm->InvalidateBlock(tgt));
      invalidated.push_back(tgt);
    } else {
      if (invalidated.empty()) {
        compare(step);
        continue;
      }
      const size_t idx = rng() % invalidated.size();
      const uint256 tgt = invalidated[idx];
      invalidated.erase(invalidated.begin() + idx);
      BOOST_REQUIRE(h.csm->ReconsiderBlock(tgt));
    }

    compare(step);
  }
  BOOST_TEST_MESSAGE("csm_vendor_differential seed "
                     << std::hex << seed << std::dec << (out_of_order ? " [out-of-order bodies]" : " [in-order]")
                     << ": " << all.size() << " blocks, Specie tip matched verbatim Bitcoin every op");
}

}

BOOST_AUTO_TEST_SUITE(csm_vendor_differential)

// spec: rule:forkchoice
BOOST_AUTO_TEST_CASE(specie_selection_matches_verbatim_bitcoin_findmostworkchain) {
  for (uint32_t i = 0; i < 24; ++i)
    RunVendorDifferential(0xC0FFEEu + i * 0x9E3779B1u, false);
}

BOOST_AUTO_TEST_CASE(specie_selection_matches_bitcoin_under_out_of_order_bodies) {
  for (uint32_t i = 0; i < 24; ++i)
    RunVendorDifferential(0xB0D1E5u + i * 0x9E3779B1u, true);
}

BOOST_AUTO_TEST_SUITE_END()
