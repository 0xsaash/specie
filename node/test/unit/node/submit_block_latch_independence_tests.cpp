// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that SubmitBlock classifies a block from its own activation, not a global fatal latch.
// An earlier, unrelated fatal error must not change the outcome of a later submit: a valid block
// still reports CONNECTED and a connect-invalid block still reports INVALID. A fault in the
// current one, such as a durable-write failure, reports SYSTEM_ERROR. A block rejected earlier
// must not block a later valid submission.
// Attribution across competing candidates within one activation is covered at the connect-disposition
// and chain-reconstruction layers, not here, because the test API assembles blocks only on the tip.

#include <node/node_context.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/block.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/chainparams.hpp>
#include <storage/block_db.hpp>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <filesystem>
#include <memory>
#include <vector>

namespace {
namespace sfs = std::filesystem;
using O = specie::chainstate::BlockSubmitOutcome;

void Grind(std::vector<uint8_t>& blk) {
  auto p = specie::chainstate::ChainParams::CreateRegTest();
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
  bool found = false;
  uint256 s;
  for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
    h.nNonce = static_cast<uint32_t>(n);
    if (specie::consensus::CheckProofOfWork(h, h.nBits, *p, specie::crypto::POWVerifyMode::MINING, &s)) {
      found = true;
      break;
    }
  }
  BOOST_REQUIRE(found);
  const auto ser = h.Serialize();
  std::copy(ser.begin(), ser.end(), blk.begin());
}

void MakeStateRootWrong(std::vector<uint8_t>& blk) {
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
  h.stateRoot.begin()[0] ^= 0xFF;
  const auto ser = h.Serialize();
  std::copy(ser.begin(), ser.end(), blk.begin());
  Grind(blk);
}

std::unique_ptr<specie::node::NodeContext> NodeAtHeight2(const sfs::path& dir, specie::tx::Word owner) {
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  node->SetMiningOwner(owner);
  BOOST_REQUIRE(node->MineTo(2) && node->Height() == 2);
  return node;
}
}

BOOST_AUTO_TEST_SUITE(submit_block_latch_independence)

BOOST_AUTO_TEST_CASE(a_prior_fatal_does_not_relabel_a_valid_blocks_submit) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-submit-latch-valid";
  sfs::remove_all(dir);
  specie::tx::Word owner{};
  owner[0] = 0x11;
  auto node = NodeAtHeight2(dir, owner);

  auto tmpl = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  std::vector<uint8_t> good = *tmpl;
  Grind(good);

  node->SetFatalForTest(true);
  const O outcome = node->SubmitBlock(good);
  node->SetFatalForTest(false);
  BOOST_CHECK_MESSAGE(
      outcome == O::CONNECTED,
      "a valid block must be CONNECTED even with a prior unrelated fatal latched (got a different outcome)");
  BOOST_CHECK_EQUAL(node->Height(), 3);

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_prior_fatal_does_not_suppress_condemning_a_connect_invalid_block) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-submit-latch-invalid";
  sfs::remove_all(dir);
  specie::tx::Word owner{};
  owner[0] = 0x11;
  auto node = NodeAtHeight2(dir, owner);

  auto tmpl = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  std::vector<uint8_t> bad = *tmpl;
  MakeStateRootWrong(bad);

  node->SetFatalForTest(true);
  const O outcome = node->SubmitBlock(bad);
  node->SetFatalForTest(false);
  BOOST_CHECK_MESSAGE(
      outcome == O::INVALID,
      "a connect-invalid block must be INVALID (punish) even with a prior unrelated fatal latched — the "
      "classification keys on THIS operation's status, not the global HadFatalError latch (got a different outcome)");
  BOOST_CHECK_MESSAGE(
      outcome != O::SYSTEM_ERROR,
      "a prior fatal must NOT re-label a genuinely-invalid block as our-fault SYSTEM_ERROR (suppressing punishment)");
  BOOST_CHECK_EQUAL(node->Height(), 2);
  BOOST_CHECK_MESSAGE(node->SubmitBlock(bad) == O::CACHED_INVALID, "the condemned block is remembered as invalid");

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_current_operation_durable_write_failure_is_system_error) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-submit-writefail";
  sfs::remove_all(dir);
  specie::tx::Word owner{};
  owner[0] = 0x11;
  auto node = NodeAtHeight2(dir, owner);

  auto tmpl = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  std::vector<uint8_t> good = *tmpl;
  Grind(good);

  node->Db().TestSetFailWrites(true);
  const O outcome = node->SubmitBlock(good);
  node->Db().TestSetFailWrites(false);
  BOOST_CHECK_MESSAGE(
      outcome == O::SYSTEM_ERROR,
      "a durable-write failure during THIS submit's activation is OUR fault → SYSTEM_ERROR, never punish "
      "(got a different outcome)");
  BOOST_CHECK_EQUAL(node->Height(), 2);

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_previously_rejected_block_does_not_block_a_later_valid_submission) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-submit-sibling";
  sfs::remove_all(dir);
  specie::tx::Word owner{};
  owner[0] = 0x11;
  auto node = NodeAtHeight2(dir, owner);

  auto t1 = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(t1);
  std::vector<uint8_t> bad = *t1;
  MakeStateRootWrong(bad);
  BOOST_REQUIRE_MESSAGE(node->SubmitBlock(bad) == O::INVALID, "the sibling Y is condemned");
  BOOST_REQUIRE_EQUAL(node->Height(), 2);

  auto t2 = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(t2);
  std::vector<uint8_t> good = *t2;
  Grind(good);
  const O outcome = node->SubmitBlock(good);
  BOOST_CHECK_MESSAGE(
      outcome == O::CONNECTED,
      "a valid block must be CONNECTED even though a sibling candidate was just condemned — another candidate's "
      "invalidity is never attributed to the submitted block (got a different outcome)");
  BOOST_CHECK_EQUAL(node->Height(), 3);

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
