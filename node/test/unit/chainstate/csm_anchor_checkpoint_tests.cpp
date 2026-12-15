// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that the weak-subjectivity checkpoint condemns a wrong chain at the anchor height H0.
// The Bitcoin-anchoring finality floor (spec section 7) is height-only: reorgs below H0 are refused,
// but nothing checks which chain sits at H0. A fresh node could follow a heavier isolated chain across
// H0 and then refuse to leave it. The defense is R0 = root_at(H0) (anchorFloorRoot): a block at H0
// must commit it. The node installs this as an anchor-checkpoint gate on the chain state manager
// (CSM). ConnectTip consults the gate before committing state; on a mismatch it returns
// ConnectStatus::INVALID, so the wrong chain is condemned (not merely withheld, as with coverage).
// A mismatch is deterministic and permanent, so condemning is correct.
// These cases use a gate keyed on height to stand in for the root comparison, and cover the matching
// and unset-gate cases as controls.

#include "util/csm_setup.h"

#include <boost/test/unit_test.hpp>

using specie::test::CsmHarness;
using specie::test::CsmHeader;

BOOST_AUTO_TEST_SUITE(csm_anchor_checkpoint)

BOOST_AUTO_TEST_CASE(wrong_root_at_checkpoint_height_is_condemned) {
  CsmHarness h;

  constexpr int kH0 = 2;
  h.csm->SetAnchorCheckpointGate([](const ::CBlockIndex& b) { return b.nHeight != kH0; });

  ::CBlockIndex* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  BOOST_REQUIRE(b1 && b1->nHeight == 1);
  ::CBlockIndex* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  BOOST_REQUIRE(b2 && b2->nHeight == kH0);
  ::CBlockIndex* b3 = h.Accept(CsmHeader(b2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  BOOST_REQUIRE(b3 && b3->nHeight == 3);

  h.Activate();

  BOOST_CHECK_MESSAGE(h.Tip() == b1,
                      "the tip stalls at the last block BELOW H0 — the checkpoint refuses to cross onto a "
                      "chain that does not commit R0, instead of pinning it via the height-only floor");
  BOOST_CHECK_MESSAGE(b2->nStatus & BLOCK_FAILED_VALID,
                      "a checkpoint mismatch is a deterministic, permanent verdict — the H0 block is "
                      "CONDEMNED (InvalidBlockFound), not merely withheld like an uncovered block");
  BOOST_CHECK_MESSAGE(b3->nStatus & BLOCK_FAILED_VALID,
                      "the whole subtree above the condemned checkpoint block is condemned with it");
}

BOOST_AUTO_TEST_CASE(matching_root_at_checkpoint_connects_through) {
  CsmHarness h;

  h.csm->SetAnchorCheckpointGate([](const ::CBlockIndex&) { return true; });

  ::CBlockIndex* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  ::CBlockIndex* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  ::CBlockIndex* b3 = h.Accept(CsmHeader(b2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  BOOST_REQUIRE(b1 && b2 && b3);

  h.Activate();

  BOOST_CHECK_MESSAGE(h.Tip() == b3, "an honest chain whose H0 block commits R0 connects through the checkpoint");
  BOOST_CHECK_MESSAGE(!(b2->nStatus & BLOCK_FAILED_VALID), "the passing checkpoint block is not condemned");
}

BOOST_AUTO_TEST_CASE(unset_gate_is_a_noop) {
  CsmHarness h;
  ::CBlockIndex* b1 = h.Accept(CsmHeader(h.genesis_hash, h.base_time + 600, 1, h.powbits));
  ::CBlockIndex* b2 = h.Accept(CsmHeader(b1->GetBlockHash(), h.base_time + 1200, 2, h.powbits));
  ::CBlockIndex* b3 = h.Accept(CsmHeader(b2->GetBlockHash(), h.base_time + 1800, 3, h.powbits));
  BOOST_REQUIRE(b1 && b2 && b3);
  h.Activate();
  BOOST_CHECK_MESSAGE(h.Tip() == b3, "with no checkpoint gate the chain connects normally (pure most-work)");
}

BOOST_AUTO_TEST_SUITE_END()
