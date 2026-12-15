// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the disposition ConnectTip chooses when the commit sink reports a failed connect.
// The disposition depends only on the sink's result, not on any global fatal-error state:
//   REJECT_INVALID   condemn the block (BLOCK_FAILED_VALID) and fall back to the best valid chain
//   BODY_MISMATCH    park the block (ABORT_BODY_MISMATCH) without condemning it
//   ENGINE_POISONED  halt with a fatal error (ActivateBestChain returns false)
// The innocent parent of the scripted block must stay eligible and become the tip in every case.

#include "util/csm_setup.h"

#include <boost/test/unit_test.hpp>

using specie::test::CsmHarness;
using specie::chainstate::IStateCommitSink;

namespace {

struct ScriptedResultSink : IStateCommitSink {
  const ::CBlockIndex* at = nullptr;
  IStateCommitSink::Result on_hit = IStateCommitSink::Result::COMMITTED;
  IStateCommitSink::Result OnConnect(::CBlockIndex& idx) override {
    return (&idx == at) ? on_hit : IStateCommitSink::Result::COMMITTED;
  }
  IStateCommitSink::Result OnDisconnect(const ::CBlockIndex&) override { return IStateCommitSink::Result::COMMITTED; }
};

struct Obs {
  bool activate_ok;
  bool leaf_failed;
  bool prefix_failed;
  int tip_height;
};

Obs RunLeaf(IStateCommitSink::Result on_hit) {
  ScriptedResultSink sink;
  CsmHarness h;
  h.csm->SetCommitSink(&sink);

  ::CBlockIndex* b2 = h.BuildBranch(h.genesis_hash, h.base_time, 2, 10);
  ::CBlockIndex* b1 = b2->pprev;
  sink.at = b2;
  sink.on_hit = on_hit;

  const bool ok = h.csm->ActivateBestChain();
  return Obs{ok,
             (b2->nStatus & BLOCK_FAILED_VALID) != 0,
             (b1->nStatus & BLOCK_FAILED_VALID) != 0,
             h.Tip() ? static_cast<int>(h.Tip()->nHeight) : -1};
}

}

BOOST_AUTO_TEST_SUITE(connect_tip_disposition)

BOOST_AUTO_TEST_CASE(reject_invalid_condemns_and_falls_back) {
  const Obs o = RunLeaf(IStateCommitSink::Result::REJECT_INVALID);
  BOOST_CHECK_MESSAGE(o.activate_ok, "a genuinely-invalid block condemns + falls back, it does not halt");
  BOOST_CHECK_MESSAGE(o.leaf_failed, "the FAILING candidate (b2) must be marked BLOCK_FAILED_VALID (condemned)");
  BOOST_CHECK_MESSAGE(!o.prefix_failed,
                      "the INNOCENT prefix (b1, b2's parent) must NOT be condemned — a "
                      "candidate's failure is not attributed to another block");
  BOOST_CHECK_EQUAL(o.tip_height, 1);
}

BOOST_AUTO_TEST_CASE(body_mismatch_parks_not_condemns) {
  const Obs o = RunLeaf(IStateCommitSink::Result::BODY_MISMATCH);
  BOOST_CHECK_MESSAGE(o.activate_ok, "a body-mismatch parks (recoverable), it does not halt");
  BOOST_CHECK_MESSAGE(!o.leaf_failed, "a body-mismatch leaf must NOT be condemned — it is unattributed, park it");
  BOOST_CHECK_MESSAGE(!o.prefix_failed, "the innocent parent of a parked block is not condemned");
  BOOST_CHECK_EQUAL(o.tip_height, 1);
}

BOOST_AUTO_TEST_CASE(engine_poisoned_halts_without_condemning) {
  const Obs o = RunLeaf(IStateCommitSink::Result::ENGINE_POISONED);
  BOOST_CHECK_MESSAGE(!o.activate_ok, "ENGINE_POISONED (our local fault) must HALT the activation");
  BOOST_CHECK_MESSAGE(!o.leaf_failed, "a local fault never condemns the block (never BLOCK_FAILED_VALID)");
  BOOST_CHECK_MESSAGE(!o.prefix_failed, "a local fault never condemns the innocent parent either");
  BOOST_CHECK_EQUAL(o.tip_height, 1);
}

BOOST_AUTO_TEST_SUITE_END()
