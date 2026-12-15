// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// submit_outcome_disposition_tests: the block-submit outcome to peer-punishment matrix.
// SubmitBlock's outcome decides whether the net layer bans, penalizes or relays. DispositionOf maps
// each outcome with a switch that has no default, and this warnings-enabled file compiles it so an
// unclassified new outcome breaks the build (-Werror=switch). The static_asserts and the test pin
// each outcome's polarity: only invalid, orphan and cached-invalid may punish, and a local fault
// (for example a disk write failure) must never punish the peer.

#include <chainstate/block_submit_outcome.h>

#include <boost/test/unit_test.hpp>

using specie::chainstate::BlockSubmitOutcome;
using specie::chainstate::SubmitDisposition;
using specie::chainstate::DispositionOf;

static_assert(DispositionOf(BlockSubmitOutcome::CONNECTED) == SubmitDisposition::VALID,
              "connected = valid, relay, no punish");
static_assert(DispositionOf(BlockSubmitOutcome::ALREADY_HAVE) == SubmitDisposition::VALID,
              "re-delivery = valid, no punish");
static_assert(DispositionOf(BlockSubmitOutcome::SYSTEM_ERROR) == SubmitDisposition::OUR_FAULT,
              "our fault = NO BlockChecked, no punish");
static_assert(DispositionOf(BlockSubmitOutcome::INVALID) == SubmitDisposition::CONSENSUS_INVALID,
              "consensus-invalid = ban all");
static_assert(DispositionOf(BlockSubmitOutcome::ORPHAN) == SubmitDisposition::MISSING_PREV,
              "unknown-parent unsolicited = Misbehaving");
static_assert(DispositionOf(BlockSubmitOutcome::TIME_FUTURE) == SubmitDisposition::TIME_FUTURE,
              "clock skew = no punish");
static_assert(DispositionOf(BlockSubmitOutcome::AGG_PENDING) == SubmitDisposition::COVERAGE_PENDING,
              "no coverage yet = no punish (may become valid)");
static_assert(DispositionOf(BlockSubmitOutcome::STORED) == SubmitDisposition::DEFERRED,
              "parent-body-deferred = no punish, no announce (may become valid)");
static_assert(DispositionOf(BlockSubmitOutcome::CACHED_INVALID) == SubmitDisposition::CACHED_INVALID,
              "re-announced known-invalid = outbound-only punish");
static_assert(DispositionOf(BlockSubmitOutcome::LOW_WORK) == SubmitDisposition::LOW_WORK,
              "unsynced-work fork = no punish");

BOOST_AUTO_TEST_SUITE(submit_outcome_disposition)

BOOST_AUTO_TEST_CASE(only_three_dispositions_may_punish) {
  auto may_punish = [](SubmitDisposition d) {
    return d == SubmitDisposition::CONSENSUS_INVALID || d == SubmitDisposition::MISSING_PREV ||
           d == SubmitDisposition::CACHED_INVALID;
  };
  BOOST_CHECK(may_punish(DispositionOf(BlockSubmitOutcome::INVALID)));
  BOOST_CHECK(may_punish(DispositionOf(BlockSubmitOutcome::ORPHAN)));
  BOOST_CHECK(may_punish(DispositionOf(BlockSubmitOutcome::CACHED_INVALID)));
  for (auto o : {BlockSubmitOutcome::CONNECTED,
                 BlockSubmitOutcome::ALREADY_HAVE,
                 BlockSubmitOutcome::SYSTEM_ERROR,
                 BlockSubmitOutcome::TIME_FUTURE,
                 BlockSubmitOutcome::AGG_PENDING,
                 BlockSubmitOutcome::LOW_WORK,
                 BlockSubmitOutcome::STORED}) {
    BOOST_CHECK_MESSAGE(
        !may_punish(DispositionOf(o)),
        "a non-peer-fault / may-become-valid outcome must NEVER punish (the self-eclipse polarity trap)");
  }
  BOOST_CHECK(DispositionOf(BlockSubmitOutcome::SYSTEM_ERROR) == SubmitDisposition::OUR_FAULT);
}

BOOST_AUTO_TEST_SUITE_END()
