// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// End-to-end tests of a release-bearing block through the real SubmitBlock path.
// Each part of the node's bridge-in release path is covered elsewhere on its own; these tests join
// them: the coin the op-stream commits must be the coin the effects batch inserts, the registry
// debits the gross amount while the coin commits the net, and the header roots must match what the
// node recomputes. Coinbase of a release template pays emission plus release_fee(height, gross).
// A block of coinbase plus release needs no signatures. Also covers the native accept screen,
// staged-release drop on a condemned mint, and VerifyReleaseBundle.
// This checks the node against roots it computes itself; it does not check a differential against
// prover-computed roots.
#include <node/node_context.hpp>
#include <chainstate/block_transition.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <consensus/exec_root.hpp>
#include <chainstate/block.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/validation.hpp>
#include <chainstate/chain.h>
#include <kernel/cs_main.h>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/bridge_op_ceiling.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/mock_aggregate.hpp>
#include <consensus/fold/mock_release.hpp>
#include <tx/release_batch.hpp>
#include <tx/transaction.hpp>
#include <ledger/ledger_abi.h>
#include <storage/block_db.hpp>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <filesystem>
#include <memory>
#include <string>
#include <vector>

using specie::tx::Word;
using O = specie::chainstate::BlockSubmitOutcome;
namespace sfs = std::filesystem;

namespace {

Word W(uint8_t seed) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

void GrindTemplate(std::vector<uint8_t>& blk) {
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

specie::tx::ReleaseWitness Witness() {
  specie::tx::ReleaseWitness w;
  w.proof = std::vector<uint8_t>(256, 0xAB);
  w.vk = std::vector<uint8_t>(64, 0xCD);
  for (size_t i = 0; i < specie::tx::pw::COUNT; ++i)
    w.params[i] = W(static_cast<uint8_t>(0x51 + i));
  return w;
}

struct Fixture {
  std::unique_ptr<specie::node::NodeContext> node;
  Word chain_id{W(0x33)};

  Fixture() = default;
  Fixture(Fixture&&) = default;
  // spec: rule:aggproof
};

Fixture MakeFundedNode(const char* tag, uint64_t balance) {
  const sfs::path dir = sfs::temp_directory_path() / (std::string("specie-bridge-in-e2e-") + tag);
  sfs::remove_all(dir);
  Fixture f;
  f.node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(f.node->Startup());
  BOOST_REQUIRE(f.node->EnableMockProof());
  f.node->SetAggproofEnforce(true);
  Word owner{};
  owner[0] = 0x11;
  f.node->SetMiningOwner(owner);
  BOOST_REQUIRE_MESSAGE(f.node->MineTo(static_cast<int>(specie::consensus::AGG_LAG) + 1),
                        "mine through the aggproof gate with the mock producer present");
  f.node->SeedBridgeForTest(f.chain_id, W(0x90), balance);
  BOOST_REQUIRE_MESSAGE(f.node->MineTo(static_cast<int>(specie::consensus::AGG_LAG) + 2),
                        "commit the seeded bridgeRoot in the parent header");
  return f;
}

}

BOOST_AUTO_TEST_SUITE(bridge_in_e2e)

BOOST_AUTO_TEST_CASE(a_release_bearing_block_connects_and_mints_the_coin) {
  const uint64_t start = 500'000, gross = 100'000;
  Fixture f = MakeFundedNode("connect", start);
  const Word bridge_before = f.node->BridgeRoot();

  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = gross;
  r.dest = W(0xD0);
  r.nf = W(0x44);

  Word owner{};
  owner[0] = 0x11;
  auto bytes = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE_MESSAGE(bytes.has_value(), "the node must assemble a release-bearing template");
  GrindTemplate(*bytes);

  const O out = f.node->SubmitBlock(*bytes);
  BOOST_REQUIRE_MESSAGE(out == O::CONNECTED,
                        "a well-formed release-bearing block must CONNECT (outcome " << static_cast<int>(out) << ")");
  BOOST_CHECK_EQUAL(f.node->Height(), static_cast<int>(specie::consensus::AGG_LAG) + 3);

  BOOST_CHECK_MESSAGE(f.node->BridgeBalanceForTest(f.chain_id) == start - gross, "the reserve falls by gross");

  BOOST_CHECK_MESSAGE(
      f.node->BridgeRoot() != bridge_before,
      "the release advanced the bridge state; a header carrying the ENTERING root would have been refused");

  specie::consensus::ReleaseEffect eff{};
  BOOST_REQUIRE(specie::consensus::CheckRelease(r, static_cast<uint64_t>(f.node->Height()), eff) ==
                specie::consensus::ReleaseGateError::Ok);
  BOOST_CHECK_MESSAGE(f.node->CoinIsLive(eff.coin.data()) == 1, "the released coin is LIVE in the coin state");
}

BOOST_AUTO_TEST_CASE(membership_refuses_state_the_chain_does_not_contain) {
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("membership", start);

  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x44);
  Word owner{};
  owner[0] = 0x11;
  auto bytes = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE(bytes.has_value());
  GrindTemplate(*bytes);
  BOOST_REQUIRE(f.node->SubmitBlock(*bytes) == O::CONNECTED);

  const auto m = f.node->GetBridgeMembership(f.node->BestBlockHashHex());
  BOOST_CHECK_MESSAGE(m.found, "the block itself is known");
  BOOST_CHECK_MESSAGE(
      !m.serveable,
      "the node must NOT serve membership when the bridge state was seeded out of band — the replay cannot "
      "reproduce the header, and a triple a destination cannot re-derive is worse than no answer");
  BOOST_CHECK_MESSAGE(m.reason.find("replay") != std::string::npos,
                      "and it must say WHY, not just decline: got '" << m.reason << "'");

  const auto early = f.node->BlockHashAtHeightHex(1);
  if (early) {
    const auto e = f.node->GetBridgeMembership(*early);
    BOOST_CHECK_MESSAGE(e.found && e.serveable,
                        "a block whose bridge state IS derivable from the chain must serve: " << e.reason);
    BOOST_CHECK_MESSAGE(e.leaves.empty(), "and a non-bridge block reveals no leaves");
  }
}

BOOST_AUTO_TEST_CASE(a_replayed_release_is_refused_end_to_end) {
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("replay", start);

  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x44);
  Word owner{};
  owner[0] = 0x11;
  auto first = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE(first.has_value());
  GrindTemplate(*first);
  BOOST_REQUIRE(f.node->SubmitBlock(*first) == O::CONNECTED);
  const uint64_t after_first = f.node->BridgeBalanceForTest(f.chain_id);

  auto second = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_CHECK_MESSAGE(
      !second.has_value(),
      "the node must REFUSE TO ASSEMBLE a block whose release replays a spent nullifier — the projection "
      "reports the block's own bridge ops as invalid, so mining never produces one");
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(f.chain_id), after_first);
  BOOST_CHECK_EQUAL(f.node->Height(), static_cast<int>(specie::consensus::AGG_LAG) + 3);
}

BOOST_AUTO_TEST_CASE(an_unbacked_release_never_assembles) {
  const uint64_t start = 400'000;
  Fixture f = MakeFundedNode("unbacked", start);

  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = start + 1;
  r.dest = W(0xD0);
  r.nf = W(0x55);
  Word owner{};
  owner[0] = 0x11;
  BOOST_CHECK_MESSAGE(!f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()}).has_value(),
                      "releasing more than the reserve must not assemble");
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(f.chain_id), start);
}

BOOST_AUTO_TEST_CASE(a_post_ramp_release_is_not_withheld_by_coverage_when_the_verifier_is_absent) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-in-e2e-noenforce";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  Word owner{};
  owner[0] = 0x11;
  node->SetMiningOwner(owner);
  node->SetAggproofEnforce(false);
  const int target = static_cast<int>(specie::consensus::AGG_LAG) + 2;
  BOOST_REQUIRE_MESSAGE(node->MineTo(target),
                        "CONTROL: with enforcement off, ordinary blocks mine past AGG_LAG holding no aggregate at all");
  BOOST_REQUIRE_EQUAL(node->Height(), target);

  node->SeedBridgeForTest(W(0x33), W(0x90), 500'000);
  specie::tx::BlockRelease r;
  r.chain_id = W(0x33);
  r.gross = 100'000;
  r.dest = W(0xD0);
  r.nf = W(0x66);
  auto bytes = node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE_MESSAGE(bytes.has_value(), "the block is well-formed");
  GrindTemplate(*bytes);

  const O out = node->SubmitBlock(*bytes);
  BOOST_CHECK_MESSAGE(out == O::CONNECTED,
                      "post-6, a release-bearing block with no aggregate and no verifier CONNECTS (outcome "
                          << static_cast<int>(out)
                          << ") — the coverage-gate release role is gone; safety is the connect-time "
                             "native verify (absent here) + the fold's AGG_LAG-deep in-circuit check");
  BOOST_CHECK_MESSAGE(node->Height() == target + 1, "the release-bearing block became the tip");
  BOOST_CHECK_MESSAGE(node->BridgeBalanceForTest(W(0x33)) == 500'000 - 100'000,
                      "and the release applied — the reserve was debited by gross, got "
                          << node->BridgeBalanceForTest(W(0x33)));
}

BOOST_AUTO_TEST_CASE(a_ramp_release_is_rejected) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-in-e2e-ramp";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  Word owner{};
  owner[0] = 0x11;
  node->SetMiningOwner(owner);
  node->SetAggproofEnforce(false);
  const int target = static_cast<int>(specie::consensus::AGG_LAG) - 2;
  BOOST_REQUIRE(node->MineTo(target));
  BOOST_REQUIRE_EQUAL(node->Height(), target);
  BOOST_REQUIRE(target + 1 <= static_cast<int>(specie::consensus::AGG_LAG));

  node->SeedBridgeForTest(W(0x33), W(0x90), 500'000);
  specie::tx::BlockRelease r;
  r.chain_id = W(0x33);
  r.gross = 100'000;
  r.dest = W(0xD0);
  r.nf = W(0x66);
  auto bytes = node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()}, true);
  BOOST_REQUIRE_MESSAGE(bytes.has_value(),
                        "assembling the banned ramp block requires the test override — the honest path refuses it");
  GrindTemplate(*bytes);

  const int h_before = node->Height();
  const O out = node->SubmitBlock(*bytes);
  BOOST_CHECK_MESSAGE(out == O::INVALID,
                      "a block carrying an op-4 release at height <= AGG_LAG is REJECTED (ReleaseAtRampHeight, outcome "
                          << static_cast<int>(out) << "), not connected as a no-op");
  BOOST_CHECK_MESSAGE(node->Height() == h_before, "the rejected ramp-release block did NOT become the tip");
  BOOST_CHECK_MESSAGE(node->BridgeBalanceForTest(W(0x33)) == 500'000,
                      "the rejected block applied nothing — reserve untouched");
  const Word released = specie::consensus::DeriveReleasedCoin(r.gross, r.dest, r.nf);
  BOOST_CHECK_MESSAGE(
      node->CoinIsLive(released.data()) == 0,
      "a ramp release is a no-op — the coin it would have released must NOT be live (nothing was minted)");
}

BOOST_AUTO_TEST_CASE(a_ramp_release_header_is_condemned_when_its_body_is_refused) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-in-e2e-ramp-n22";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  Word owner{};
  owner[0] = 0x11;
  node->SetMiningOwner(owner);
  node->SetAggproofEnforce(false);
  const int target = static_cast<int>(specie::consensus::AGG_LAG) - 2;
  BOOST_REQUIRE(node->MineTo(target));
  BOOST_REQUIRE(target + 1 <= static_cast<int>(specie::consensus::AGG_LAG));

  node->SeedBridgeForTest(W(0x33), W(0x90), 500'000);
  specie::tx::BlockRelease r;
  r.chain_id = W(0x33);
  r.gross = 100'000;
  r.dest = W(0xD0);
  r.nf = W(0x66);
  auto bytes = node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()}, true);
  BOOST_REQUIRE(bytes.has_value());
  GrindTemplate(*bytes);

  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(bytes->data(), CBlockHeader::HEADER_SIZE));
  const uint256 hh = hdr.GetHash();
  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    const ::CBlockIndex* pi = node->Chainstate().AcceptBlockHeader(hdr, st);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the ramp-release header is a valid header and indexes");
    BOOST_REQUIRE_MESSAGE(!(pi->nStatus & BLOCK_FAILED_VALID),
                          "header-first it enters UN-FAILED — nothing yet knows it carries a ramp release");
  }

  const O out = node->SubmitBlock(*bytes);
  BOOST_CHECK_MESSAGE(out == O::INVALID, "the ramp-release body is refused (outcome " << static_cast<int>(out) << ")");
  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node->Chainstate().LookupBlockIndex(hh);
    BOOST_REQUIRE(pi != nullptr);
    BOOST_CHECK_MESSAGE((pi->nStatus & BLOCK_FAILED_VALID) != 0,
                        "refusing the body CONDEMNS the already-indexed header so the branch dies — without the "
                        "companion the header stays un-failed and descendants park in m_blocks_unlinked forever");
  }
}

BOOST_AUTO_TEST_CASE(a_ramp_release_header_on_a_losing_fork_is_condemned_at_receipt) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-in-e2e-ramp-fork";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  Word owner{};
  owner[0] = 0x11;
  node->SetMiningOwner(owner);
  node->SetAggproofEnforce(false);
  BOOST_REQUIRE_EQUAL(node->Height(), 0);

  node->SeedBridgeForTest(W(0x33), W(0x90), 500'000);
  specie::tx::BlockRelease r;
  r.chain_id = W(0x33);
  r.gross = 100'000;
  r.dest = W(0xD0);
  r.nf = W(0x66);
  auto bytes = node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()}, true);
  BOOST_REQUIRE(bytes.has_value());
  GrindTemplate(*bytes);
  CBlockHeader rhdr;
  BOOST_REQUIRE(rhdr.Deserialize(bytes->data(), CBlockHeader::HEADER_SIZE));
  const uint256 rh = rhdr.GetHash();

  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    const ::CBlockIndex* pi = node->Chainstate().AcceptBlockHeader(rhdr, st);
    BOOST_REQUIRE_MESSAGE(pi != nullptr && !(pi->nStatus & BLOCK_FAILED_VALID),
                          "the ramp-release header indexes un-failed");
  }

  BOOST_REQUIRE(node->MineTo(3));
  BOOST_REQUIRE_EQUAL(node->Height(), 3);
  {
    LOCK(::cs_main);
    const ::CBlockIndex* rr = node->Chainstate().LookupBlockIndex(rh);
    BOOST_REQUIRE_MESSAGE(
        rr && !(rr->nStatus & BLOCK_FAILED_VALID),
        "R is still a live, UN-failed losing fork (height 1 < tip 3) — the connect reject has not touched it");
  }

  const O out = node->SubmitBlock(*bytes);
  BOOST_CHECK_MESSAGE(out == O::INVALID,
                      "the ramp-release body is refused at receipt (outcome " << static_cast<int>(out) << ")");
  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node->Chainstate().LookupBlockIndex(rh);
    BOOST_REQUIRE(pi != nullptr);
    BOOST_CHECK_MESSAGE((pi->nStatus & BLOCK_FAILED_VALID) != 0,
                        "the header is condemned at RECEIPT — it never connects, so nothing else can. "
                        "Without the receipt-time machinery it stays un-failed and descendants park forever");
  }
}

BOOST_AUTO_TEST_CASE(a_negative_verdict_is_invalid_not_a_halt) {
  const uint64_t start = 500'000, gross = 100'000;
  Word owner{};
  owner[0] = 0x11;

  for (int32_t local_rc : {-2, -3}) {
    specie::consensus::fold::MockReleaseVerifier mock;
    const std::string tag = "negverdict-" + std::to_string(-local_rc);
    Fixture f = MakeFundedNode(tag.c_str(), start);
    f.node->SeedRegWordsForTest(f.chain_id, W(0xC0), W(0xB0));
    f.node->SetReleaseVerifier(&mock);
    mock.code = local_rc;
    specie::tx::BlockRelease r;
    r.chain_id = f.chain_id;
    r.gross = gross;
    r.dest = W(0xD0);
    r.nf = W(static_cast<uint8_t>(0x47 - local_rc));
    auto bytes = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
    BOOST_REQUIRE(bytes.has_value());
    GrindTemplate(*bytes);
    const int h_before = f.node->Height();
    const O out = f.node->SubmitBlock(*bytes);
    BOOST_CHECK_MESSAGE(out == O::SYSTEM_ERROR,
                        "rc=" << local_rc << " (verifier/local fault) must return SYSTEM_ERROR without condemning (got "
                              << static_cast<int>(out) << ")");
    BOOST_CHECK_MESSAGE(f.node->Height() == h_before, "tip unchanged");
    f.node->SetReleaseVerifier(nullptr);
  }

  {
    specie::consensus::fold::MockReleaseVerifier mock;
    Fixture f = MakeFundedNode("negverdict-invalid", start);
    f.node->SeedRegWordsForTest(f.chain_id, W(0xC0), W(0xB0));
    f.node->SetReleaseVerifier(&mock);
    mock.code = 1;
    specie::tx::BlockRelease r;
    r.chain_id = f.chain_id;
    r.gross = gross;
    r.dest = W(0xD0);
    r.nf = W(0x4F);
    auto bytes = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
    BOOST_REQUIRE(bytes.has_value());
    GrindTemplate(*bytes);
    const O out = f.node->SubmitBlock(*bytes);
    BOOST_CHECK_MESSAGE(out == O::INVALID,
                        "rc=1 (submitter fault) must return INVALID (got " << static_cast<int>(out) << ")");
    f.node->SetReleaseVerifier(nullptr);
  }
}

BOOST_AUTO_TEST_CASE(condemning_a_ramp_release_header_kills_its_descendant_subtree) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-in-e2e-ramp-subtree";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  Word owner{};
  owner[0] = 0x11;
  node->SetMiningOwner(owner);
  node->SetAggproofEnforce(false);
  const int target = static_cast<int>(specie::consensus::AGG_LAG) - 2;
  BOOST_REQUIRE(node->MineTo(target));

  node->SeedBridgeForTest(W(0x33), W(0x90), 500'000);
  specie::tx::BlockRelease r;
  r.chain_id = W(0x33);
  r.gross = 100'000;
  r.dest = W(0xD0);
  r.nf = W(0x66);
  auto bytes = node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()}, true);
  BOOST_REQUIRE(bytes.has_value());
  GrindTemplate(*bytes);
  CBlockHeader R;
  BOOST_REQUIRE(R.Deserialize(bytes->data(), CBlockHeader::HEADER_SIZE));
  const uint256 rh = R.GetHash();

  auto make_child = [&](const uint256& prev, uint32_t bump) {
    std::vector<uint8_t> childbytes = *bytes;
    CBlockHeader c = R;
    c.hashPrevBlock = prev;
    c.nTime = R.nTime + bump;
    const auto ser = c.Serialize();
    std::copy(ser.begin(), ser.end(), childbytes.begin());
    GrindTemplate(childbytes);
    CBlockHeader out;
    BOOST_REQUIRE(out.Deserialize(childbytes.data(), CBlockHeader::HEADER_SIZE));
    return out;
  };

  uint256 dh;
  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    BOOST_REQUIRE(node->Chainstate().AcceptBlockHeader(R, st) != nullptr);
    const CBlockHeader D = make_child(rh, 1);
    dh = D.GetHash();
    specie::validation::ValidationState st2;
    const ::CBlockIndex* dpi = node->Chainstate().AcceptBlockHeader(D, st2);
    BOOST_REQUIRE_MESSAGE(dpi != nullptr && !(dpi->nStatus & BLOCK_FAILED_VALID),
                          "a child of the UN-failed ramp header is admitted (the park vector this rule closes)");
  }

  BOOST_CHECK(node->SubmitBlock(*bytes) == O::INVALID);
  {
    LOCK(::cs_main);
    const ::CBlockIndex* rpi = node->Chainstate().LookupBlockIndex(rh);
    const ::CBlockIndex* dpi = node->Chainstate().LookupBlockIndex(dh);
    BOOST_REQUIRE(rpi && dpi);
    BOOST_CHECK_MESSAGE((rpi->nStatus & BLOCK_FAILED_VALID) != 0, "the ramp header itself is condemned");
    BOOST_CHECK_MESSAGE((dpi->nStatus & BLOCK_FAILED_VALID) != 0,
                        "SUBTREE DEATH: the descendant is condemned too, so fork choice abandons the whole branch");
    specie::validation::ValidationState st3;
    const CBlockHeader D2 = make_child(rh, 2);
    BOOST_CHECK_MESSAGE(node->Chainstate().AcceptBlockHeader(D2, st3) == nullptr,
                        "no new child can be built on the condemned header — the branch is dead");
  }
}

BOOST_AUTO_TEST_CASE(a_null_verifier_reporting_unavailable_fails_closed_when_required) {
  specie::consensus::fold::NullReleaseVerifier nullver;
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("nullunavail", start);
  f.node->SeedRegWordsForTest(f.chain_id, W(0xC0), W(0xB0));
  f.node->SetReleaseVerifier(&nullver);
  f.node->SetRequireReleaseVerifyForTest(true);
  Word owner{};
  owner[0] = 0x11;
  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x48);
  auto bytes = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE(bytes.has_value());
  GrindTemplate(*bytes);
  const int h_before = f.node->Height();
  const O out = f.node->SubmitBlock(*bytes);
  BOOST_CHECK_MESSAGE(out == O::SYSTEM_ERROR,
                      "a verifier reporting UNAVAILABLE(−100) on a value-bearing net fails CLOSED (halt, outcome "
                          << static_cast<int>(out) << ")");
  BOOST_CHECK_MESSAGE(f.node->HadFatalError(), "the halt latches a fatal error (ENGINE_POISONED)");
  BOOST_CHECK_MESSAGE(f.node->Height() == h_before, "tip unchanged");
  f.node->SetReleaseVerifier(nullptr);
}

BOOST_AUTO_TEST_CASE(the_assembler_refuses_a_ramp_release) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-in-e2e-asm-refuse";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  Word owner{};
  owner[0] = 0x11;
  node->SetMiningOwner(owner);
  node->SetAggproofEnforce(false);
  BOOST_REQUIRE(node->MineTo(static_cast<int>(specie::consensus::AGG_LAG) - 2));
  node->SeedBridgeForTest(W(0x33), W(0x90), 500'000);
  specie::tx::BlockRelease r;
  r.chain_id = W(0x33);
  r.gross = 100'000;
  r.dest = W(0xD0);
  r.nf = W(0x66);
  BOOST_CHECK_MESSAGE(!node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()}).has_value(),
                      "the honest assembler REFUSES a ramp release — a miner cannot emit the banned block");
  BOOST_REQUIRE(node->MineTo(static_cast<int>(specie::consensus::AGG_LAG)));
  BOOST_CHECK_MESSAGE(node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()}).has_value(),
                      "post-ramp the same release assembles — the refusal was the ramp height, nothing else");
}

BOOST_AUTO_TEST_CASE(a_condemned_losing_fork_ramp_header_stays_failed_across_restart) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-in-e2e-ramp-restart";
  sfs::remove_all(dir);
  uint256 rh;
  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());
    Word owner{};
    owner[0] = 0x11;
    node->SetMiningOwner(owner);
    node->SetAggproofEnforce(false);
    specie::chainstate::BridgeState::RegParams reg_p{};
    reg_p.burn_contract = W(0x33);
    reg_p.anchor_genesis = W(0x90);
    reg_p.release_vk_commit = W(0x53);
    const Word cid = node->SeedBridgeParamsForTest(reg_p, 500'000);
    specie::tx::BlockRelease r;
    r.chain_id = cid;
    r.gross = 100'000;
    r.dest = W(0xD0);
    r.nf = W(0x66);
    auto bytes = node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()}, true);
    BOOST_REQUIRE(bytes.has_value());
    GrindTemplate(*bytes);
    CBlockHeader R;
    BOOST_REQUIRE(R.Deserialize(bytes->data(), CBlockHeader::HEADER_SIZE));
    rh = R.GetHash();
    {
      LOCK(::cs_main);
      specie::validation::ValidationState st;
      BOOST_REQUIRE(node->Chainstate().AcceptBlockHeader(R, st) != nullptr);
    }
    BOOST_REQUIRE(node->MineTo(3));
    BOOST_CHECK(node->SubmitBlock(*bytes) == O::INVALID);
    {
      LOCK(::cs_main);
      const ::CBlockIndex* pi = node->Chainstate().LookupBlockIndex(rh);
      BOOST_REQUIRE(pi && (pi->nStatus & BLOCK_FAILED_VALID));
    }
  }

  auto node2 = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node2->Startup());
  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node2->Chainstate().LookupBlockIndex(rh);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the condemned off-chain header survives reload");
    BOOST_CHECK_MESSAGE(
        (pi->nStatus & BLOCK_FAILED_VALID) != 0,
        "durability: the FAILED mark persists across restart — a reload must not resurrect the dead branch");
  }
}

BOOST_AUTO_TEST_CASE(invalidating_a_release_reverses_every_effect_and_re_announce_is_cached_invalid) {
  const uint64_t start = 500'000, gross = 100'000;
  Fixture f = MakeFundedNode("undo", start);
  const int parent_h = static_cast<int>(specie::consensus::AGG_LAG) + 2;
  const Word bridge_before = f.node->BridgeRoot();

  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = gross;
  r.dest = W(0xD0);
  r.nf = W(0x44);
  specie::consensus::ReleaseEffect eff{};
  BOOST_REQUIRE(specie::consensus::CheckRelease(r, static_cast<uint64_t>(parent_h + 1), eff) ==
                specie::consensus::ReleaseGateError::Ok);
  const Word coin = eff.coin;
  BOOST_REQUIRE_MESSAGE(f.node->CoinIsLive(coin.data()) == 0, "the coin is absent before the release");

  Word owner{};
  owner[0] = 0x11;
  auto bytes = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE(bytes.has_value());
  GrindTemplate(*bytes);
  BOOST_REQUIRE(f.node->SubmitBlock(*bytes) == O::CONNECTED);
  const std::string release_hex = f.node->BestBlockHashHex();

  BOOST_REQUIRE_EQUAL(f.node->Height(), parent_h + 1);
  BOOST_REQUIRE(f.node->CoinIsLive(coin.data()) == 1);
  BOOST_REQUIRE_EQUAL(f.node->BridgeBalanceForTest(f.chain_id), start - gross);
  BOOST_REQUIRE(f.node->BridgeRoot() != bridge_before);

  const auto release_hash = uint256::FromHex(release_hex);
  BOOST_REQUIRE(release_hash.has_value());
  BOOST_REQUIRE_MESSAGE(f.node->InvalidateBlock(*release_hash), "the release block invalidates");
  BOOST_CHECK_MESSAGE(!f.node->HadFatalError(), "disconnecting a release must not fault the engine");
  BOOST_CHECK_MESSAGE(f.node->Height() == parent_h,
                      "the tip returns to the release's parent, got " << f.node->Height());
  BOOST_CHECK_MESSAGE(f.node->CoinIsLive(coin.data()) == 0,
                      "the minted coin is GONE with its branch — a disconnect that left it live is silent inflation");
  BOOST_CHECK_MESSAGE(f.node->BridgeBalanceForTest(f.chain_id) == start,
                      "the GROSS debit is fully reversed to "
                          << start << ", got " << f.node->BridgeBalanceForTest(f.chain_id)
                          << " — a debit that survived its branch is silent theft from the pool");
  BOOST_CHECK_MESSAGE(f.node->BridgeRoot() == bridge_before,
                      "the bridge root returns to its pre-release value — the registry op reversed with the reserve");

  auto reassemble = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_CHECK_MESSAGE(
      reassemble.has_value(),
      "the nf un-spliced — the block's own release is no longer reported as a replay of a spent nullifier");

  BOOST_CHECK_MESSAGE(
      f.node->SubmitBlock(*bytes) == O::CACHED_INVALID,
      "re-announcing the disconnected release's own bytes hits its FAILED index entry -> CACHED_INVALID, "
      "NOT a second CONNECT off its own reversed shell (the release analog of the lock re-mine class)");
  BOOST_CHECK_MESSAGE(f.node->CoinIsLive(coin.data()) == 0, "the re-announce minted nothing");
  BOOST_CHECK_MESSAGE(f.node->BridgeBalanceForTest(f.chain_id) == start, "and debited nothing");

  BOOST_REQUIRE_MESSAGE(f.node->ReconsiderBlock(*release_hash), "the release block reconsiders back onto the tip");
  BOOST_CHECK_MESSAGE(f.node->Height() == parent_h + 1, "the release is the tip again");
  BOOST_CHECK_MESSAGE(f.node->CoinIsLive(coin.data()) == 1, "the coin is live again after reconnect");
  BOOST_CHECK_MESSAGE(f.node->BridgeBalanceForTest(f.chain_id) == start - gross,
                      "the reserve is debited EXACTLY ONCE (" << (start - gross)
                                                              << "), not doubly by the undo+redo, got "
                                                              << f.node->BridgeBalanceForTest(f.chain_id));
  BOOST_CHECK_MESSAGE(f.node->BridgeRoot() != bridge_before, "the bridge advanced past the pre-release root again");
}

BOOST_AUTO_TEST_CASE(a_post_ramp_release_is_screened_at_the_tip) {
  specie::consensus::fold::MockReleaseVerifier mock;
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("tipscreen", start);
  const Word reg_vk = W(0xC0), reg_burn = W(0xB0);
  f.node->SeedRegWordsForTest(f.chain_id, reg_vk, reg_burn);
  mock.code = 0;
  f.node->SetReleaseVerifier(&mock);

  Word owner{};
  owner[0] = 0x11;
  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x44);
  auto bytes = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE(bytes.has_value());
  GrindTemplate(*bytes);
  BOOST_REQUIRE_MESSAGE(f.node->SubmitBlock(*bytes) == O::CONNECTED,
                        "a release the verifier ACCEPTS (code 0) connects");

  BOOST_REQUIRE_EQUAL(mock.calls.size(), 1u);
  const auto& c = mock.calls[0];
  BOOST_CHECK_EQUAL(c.gross, net);
  BOOST_CHECK_EQUAL(c.b_cnt, 1u);
  BOOST_CHECK_MESSAGE(std::equal(reg_vk.begin(), reg_vk.end(), c.reg_vk_commit.begin()),
                      "the node passed the REGISTERED vk_commit (not the witness's param5)");
  BOOST_CHECK_MESSAGE(std::equal(reg_burn.begin(), reg_burn.end(), c.reg_burn_contract.begin()),
                      "and the registered burn_contract");
  const Word a90 = W(0x90);
  BOOST_CHECK_MESSAGE(std::equal(a90.begin(), a90.end(), c.reg_anchor.begin()),
                      "and the LIVE registry anchor (the seed W(0x90))");

  mock.code = 4;
  const int h_before = f.node->Height();
  const uint64_t reserve_before = f.node->BridgeBalanceForTest(f.chain_id);
  specie::tx::BlockRelease r2;
  r2.chain_id = f.chain_id;
  r2.gross = net;
  r2.dest = W(0xD1);
  r2.nf = W(0x45);
  auto bytes2 = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r2}, {Witness()});
  BOOST_REQUIRE(bytes2.has_value());
  GrindTemplate(*bytes2);
  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(*bytes2) == O::INVALID,
                      "a release the verifier REJECTS (code 4) fails the block at connect");
  BOOST_CHECK_MESSAGE(f.node->Height() == h_before, "the rejected block did not become the tip");
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(f.chain_id), reserve_before);

  f.node->SetReleaseVerifier(nullptr);
}

BOOST_AUTO_TEST_CASE(the_node_forwards_the_exact_release_proof_vk_and_fields_to_the_verifier) {
  specie::consensus::fold::MockReleaseVerifier mock;
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("inputbind", start);
  f.node->SeedRegWordsForTest(f.chain_id, W(0xC0), W(0xB0));
  mock.code = 0;
  f.node->SetReleaseVerifier(&mock);

  specie::tx::ReleaseWitness w = Witness();
  for (size_t i = 0; i < w.proof.size(); ++i)
    w.proof[i] = uint8_t(i * 31 + 7);
  for (size_t i = 0; i < w.vk.size(); ++i)
    w.vk[i] = uint8_t(i * 17 + 3);

  Word owner{};
  owner[0] = 0x11;
  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD7);
  r.nf = W(0x71);
  auto bytes = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {w});
  BOOST_REQUIRE(bytes.has_value());
  GrindTemplate(*bytes);
  BOOST_REQUIRE_MESSAGE(f.node->SubmitBlock(*bytes) == O::CONNECTED, "the input-binding release block connects");

  BOOST_REQUIRE_EQUAL(mock.calls.size(), 1u);
  const std::vector<uint8_t> first_proof = mock.calls[0].proof;
  {
    const auto& c = mock.calls[0];
    BOOST_CHECK_MESSAGE(c.proof == w.proof,
                        "the node forwarded the EXACT proof bytes from the block (not just a same-length buffer)");
    BOOST_CHECK_MESSAGE(c.vk == w.vk, "the node forwarded the EXACT vk bytes from the block");
    BOOST_CHECK_MESSAGE(std::equal(r.dest.begin(), r.dest.end(), c.dest.begin()),
                        "the release's OWN dest reached the verifier");
    BOOST_CHECK_MESSAGE(std::equal(r.nf.begin(), r.nf.end(), c.nf.begin()),
                        "the release's OWN nullifier reached the verifier");
    BOOST_CHECK_MESSAGE(std::equal(f.chain_id.begin(), f.chain_id.end(), c.chain_id.begin()),
                        "and the release's chain_id");
  }

  specie::tx::ReleaseWitness w2 = w;
  w2.proof[100] ^= 0xFF;
  specie::tx::BlockRelease r2 = r;
  r2.dest = W(0xD8);
  r2.nf = W(0x72);
  auto bytes2 = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r2}, {w2});
  BOOST_REQUIRE(bytes2.has_value());
  GrindTemplate(*bytes2);
  BOOST_REQUIRE_MESSAGE(f.node->SubmitBlock(*bytes2) == O::CONNECTED,
                        "the second (mutated-proof) release block connects");
  BOOST_REQUIRE_EQUAL(mock.calls.size(), 2u);
  BOOST_CHECK_MESSAGE(mock.calls[1].proof == w2.proof,
                      "the second block's MUTATED proof reached the verifier (node re-reads per block)");
  BOOST_CHECK_MESSAGE(mock.calls[1].proof != first_proof,
                      "and it differs from the first block's proof by the one flipped byte (the change was not lost)");

  f.node->SetReleaseVerifier(nullptr);
}

// A block of K releases in M batches of unequal size, each batch with its own proof and vk, goes
// through the real assemble-and-submit path. Connect must call the verifier once per batch, in
// block order, each time with exactly that batch's records (the slice its b_cnt covers, starting
// where the previous batch ended) and that batch's proof and vk. The coinbase pays emission plus
// every release fee, and the reserve falls by the total gross.
BOOST_AUTO_TEST_CASE(each_of_m_batches_reaches_the_verifier_with_its_own_records_and_proof) {
  const size_t K = static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  BOOST_REQUIRE_EQUAL(K, 32u);
  const std::vector<uint32_t> b_cnts{5, 11, 9, 7};
  BOOST_REQUIRE_EQUAL(b_cnts.size(), static_cast<size_t>(specie::consensus::MAX_RELEASE_BATCHES));
  const uint64_t start = 5'000'000;

  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 0;
  Fixture f = MakeFundedNode("k_batches", start);
  f.node->SeedRegWordsForTest(f.chain_id, W(0xC0), W(0xB0));
  f.node->SetReleaseVerifier(&mock);

  std::vector<specie::tx::BlockRelease> rels;
  uint64_t total_gross = 0;
  for (size_t i = 0; i < K; ++i) {
    specie::tx::BlockRelease r;
    r.chain_id = f.chain_id;
    r.gross = 100'000 + i;
    r.dest = W(static_cast<uint8_t>(0x40 + i));
    r.nf = W(static_cast<uint8_t>(0x80 + i));
    total_gross += r.gross;
    rels.push_back(r);
  }
  std::vector<specie::tx::ReleaseWitness> ws;
  for (size_t b = 0; b < b_cnts.size(); ++b) {
    specie::tx::ReleaseWitness w = Witness();
    w.b_cnt = b_cnts[b];
    for (size_t i = 0; i < w.proof.size(); ++i)
      w.proof[i] = static_cast<uint8_t>(i * 7 + b * 61 + 1);
    for (size_t i = 0; i < w.vk.size(); ++i)
      w.vk[i] = static_cast<uint8_t>(i * 13 + b * 29 + 5);
    ws.push_back(w);
  }

  Word owner{};
  owner[0] = 0x11;
  auto bytes = f.node->AssembleTemplateBlockBytesWithReleases(owner, rels, ws);
  BOOST_REQUIRE_MESSAGE(bytes.has_value(), "K releases in M batches must assemble");
  specie::tx::BlockBody bb;
  BOOST_REQUIRE(specie::tx::DeserializeBlockBody(
      std::span<const uint8_t>(bytes->data() + CBlockHeader::HEADER_SIZE, bytes->size() - CBlockHeader::HEADER_SIZE),
      bb));
  BOOST_REQUIRE_EQUAL(bb.releases.size(), K);
  BOOST_REQUIRE_EQUAL(bb.witnesses.size(), b_cnts.size());
  GrindTemplate(*bytes);
  BOOST_REQUIRE_MESSAGE(f.node->SubmitBlock(*bytes) == O::CONNECTED, "the K-release, M-batch block connects");

  BOOST_REQUIRE_EQUAL(mock.calls.size(), b_cnts.size());
  size_t cursor = 0;
  for (size_t b = 0; b < b_cnts.size(); ++b) {
    const auto& c = mock.calls[b];
    BOOST_CHECK_EQUAL(c.b_cnt, b_cnts[b]);
    BOOST_CHECK_MESSAGE(c.proof == ws[b].proof, "batch " << b << " reached the verifier with its own proof");
    BOOST_CHECK_MESSAGE(c.vk == ws[b].vk, "batch " << b << " reached the verifier with its own vk");
    const auto slice = std::span<const specie::tx::BlockRelease>(bb.releases).subspan(cursor, b_cnts[b]);
    BOOST_CHECK_MESSAGE(c.releases_bytes == specie::tx::EncodePlacedAbiReleases(slice),
                        "batch " << b << " was verified against records " << cursor << ".." << cursor + b_cnts[b] - 1);
    BOOST_REQUIRE_EQUAL(c.releases_bytes.size(), 4u + 156u * b_cnts[b]);
    for (size_t j = 0; j < b_cnts[b]; ++j) {
      const uint8_t* rec = c.releases_bytes.data() + 4 + 156 * j;
      uint64_t gross = 0;
      for (int k = 0; k < 8; ++k)
        gross |= static_cast<uint64_t>(rec[48 + k]) << (8 * k);
      BOOST_CHECK_EQUAL(gross, bb.releases[cursor + j].gross);
      BOOST_CHECK(std::equal(rec + 104, rec + 152, bb.releases[cursor + j].nf.begin()));
    }
    cursor += b_cnts[b];
  }
  BOOST_CHECK_EQUAL(cursor, K);

  const uint64_t h = static_cast<uint64_t>(f.node->Height());
  uint64_t fees = 0;
  for (const auto& r : bb.releases) {
    specie::consensus::ReleaseEffect eff{};
    BOOST_REQUIRE(specie::consensus::CheckRelease(r, h, eff) == specie::consensus::ReleaseGateError::Ok);
    BOOST_CHECK_MESSAGE(f.node->CoinIsLive(eff.coin.data()) == 1, "every released coin is live");
    fees += eff.fee;
  }
  BOOST_CHECK_GT(fees, 0u);
  uint64_t cb_sum = 0;
  for (const auto& co : bb.coinbase)
    cb_sum += co.amount;
  BOOST_CHECK_EQUAL(cb_sum, specie::tx::Emission(h) + fees);
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(f.chain_id), start - total_gross);

  f.node->SetReleaseVerifier(nullptr);
}

// The assembler refuses K+1 releases and M+1 batches, each with every other shape rule met, and
// accepts exactly K releases and exactly M batches.
BOOST_AUTO_TEST_CASE(the_assembler_refuses_k_plus_one_releases_and_m_plus_one_batches) {
  const uint32_t K = static_cast<uint32_t>(specie::consensus::MAX_BRIDGE_PROOFS);
  const uint32_t M = static_cast<uint32_t>(specie::consensus::MAX_RELEASE_BATCHES);
  Fixture f = MakeFundedNode("asm_k_m", 10'000'000);
  Word owner{};
  owner[0] = 0x11;

  auto releases = [&](uint32_t n) {
    std::vector<specie::tx::BlockRelease> rels;
    for (uint32_t i = 0; i < n; ++i) {
      specie::tx::BlockRelease r;
      r.chain_id = f.chain_id;
      r.gross = 100'000;
      r.dest = W(static_cast<uint8_t>(0x20 + i));
      r.nf = W(static_cast<uint8_t>(0x60 + i));
      rels.push_back(r);
    }
    return rels;
  };
  auto batches = [&](const std::vector<uint32_t>& b_cnts) {
    std::vector<specie::tx::ReleaseWitness> ws;
    for (uint32_t c : b_cnts) {
      specie::tx::ReleaseWitness w = Witness();
      w.b_cnt = c;
      ws.push_back(w);
    }
    return ws;
  };

  BOOST_CHECK_MESSAGE(!f.node->AssembleTemplateBlockBytesWithReleases(owner, releases(K + 1), batches({K, 1})),
                      "K+1 releases in two in-range batches must not assemble");
  BOOST_CHECK_MESSAGE(f.node->AssembleTemplateBlockBytesWithReleases(owner, releases(K), batches({K - 1, 1})),
                      "exactly K releases assemble");

  std::vector<uint32_t> m_plus_one(M + 1, 1u);
  BOOST_CHECK_MESSAGE(!f.node->AssembleTemplateBlockBytesWithReleases(owner, releases(M + 1), batches(m_plus_one)),
                      "M+1 batches must not assemble");
  std::vector<uint32_t> m_exact(M, 1u);
  m_exact.back() = 2;
  BOOST_CHECK_MESSAGE(f.node->AssembleTemplateBlockBytesWithReleases(owner, releases(M + 1), batches(m_exact)),
                      "the same M+1 releases in exactly M batches assemble");

  BOOST_CHECK_MESSAGE(!f.node->AssembleTemplateBlockBytesWithReleases(owner, releases(3), batches({2})),
                      "batches covering fewer releases than the block carries must not assemble");
  BOOST_CHECK_MESSAGE(!f.node->AssembleTemplateBlockBytesWithReleases(owner, releases(2), batches({2, 0})),
                      "a zero-count batch must not assemble");
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(f.chain_id), 10'000'000ULL);
}

BOOST_AUTO_TEST_CASE(a_post_ramp_release_fails_closed_when_required_but_no_verifier) {
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("failclosed", start);
  f.node->SeedRegWordsForTest(f.chain_id, W(0xC0), W(0xB0));
  f.node->SetRequireReleaseVerifyForTest(true);
  Word owner{};
  owner[0] = 0x11;
  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x44);
  auto bytes = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE(bytes.has_value());
  GrindTemplate(*bytes);
  const int h_before = f.node->Height();
  const uint64_t reserve_before = f.node->BridgeBalanceForTest(f.chain_id);
  const O out = f.node->SubmitBlock(*bytes);
  BOOST_CHECK_MESSAGE(out == O::SYSTEM_ERROR,
                      "a release that MUST be verified but has NO verifier fails CLOSED (halt, outcome "
                          << static_cast<int>(out)
                          << ") — it must NOT connect an unbacked mint, and must NOT be INVALID (ban)");
  BOOST_CHECK_MESSAGE(out != O::CONNECTED, "the unbacked release must never connect");
  BOOST_CHECK_MESSAGE(f.node->HadFatalError(),
                      "the halt must LATCH a fatal error (ENGINE_POISONED), not just report SYSTEM_ERROR");
  BOOST_CHECK_MESSAGE(f.node->Height() == h_before, "the tip did not move");
  BOOST_CHECK_EQUAL(f.node->BridgeBalanceForTest(f.chain_id), reserve_before);
}

BOOST_AUTO_TEST_CASE(prune_unappliable_bridge_txs_makes_progress_past_a_repeated_junk_prefix) {
  Fixture f = MakeFundedNode("prune-progress", 500'000);
  const uint64_t base_fee = specie::consensus::BASE_FEE_GENESIS;
  const uint64_t lh = static_cast<uint64_t>(f.node->Height() + 1);

  auto Junk = [](uint8_t tag) {
    specie::tx::SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.chain_id = W(static_cast<uint8_t>(tag + 1));
    t.a_lock = 300'000;
    t.mint_selector = 7;
    t.dest = W(static_cast<uint8_t>(tag + 40));
    t.nonce = W(static_cast<uint8_t>(tag + 80));
    t.inputs.push_back({90'000'000ull, W(static_cast<uint8_t>(tag + 120)), W(static_cast<uint8_t>(tag + 160)), {}});
    return t;
  };
  specie::tx::SpecieTransaction good;
  good.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  good.expiry_height = 4'000'000'000ull;
  good.chain_id = f.chain_id;
  good.a_lock = 300'000;
  good.mint_selector = 6;
  good.dest = W(0x60);
  good.nonce = W(0x61);
  {
    const uint64_t sin = 90'000'000ull;
    const uint64_t realized = specie_realized_fee(base_fee, good.version, 1, 1);
    const uint64_t sec = specie_sec_fee(lh, sin);
    good.fee_max = realized * 1000 + 1000;
    good.inputs.push_back({sin, W(0xA0), W(0xB0), {}});
    good.outputs.push_back({sin - good.a_lock - realized - sec, W(0x50), W(0x51)});
  }
  specie::tx::Word good_id{};
  BOOST_REQUIRE(specie::tx::Txid(good, 3u, 0, good_id));

  auto build_body = [&]() {
    specie::tx::BlockBody bb;
    for (uint8_t i = 0; i < 32; ++i)
      bb.txs.push_back(Junk(i));
    bb.txs.push_back(good);
    return bb;
  };
  auto good_included = [&](const specie::tx::BlockBody& bb) {
    for (const auto& t : bb.txs) {
      specie::tx::Word id{};
      specie::tx::Txid(t, 3u, 0, id);
      if (id == good_id)
        return true;
    }
    return false;
  };

  LOCK(::cs_main);
  specie::tx::BlockBody bb1 = build_body();
  BOOST_REQUIRE_MESSAGE(f.node->PruneUnappliableBridgeTxs(bb1, base_fee, lh), "template 1 prunes the junk");
  BOOST_CHECK_MESSAGE(!good_included(bb1), "template 1: valid lock still unexamined behind the 32-junk prefix");

  specie::tx::BlockBody bb2 = build_body();
  BOOST_REQUIRE_MESSAGE(f.node->PruneUnappliableBridgeTxs(bb2, base_fee, lh), "template 2 prunes the junk");
  BOOST_CHECK_MESSAGE(
      good_included(bb2),
      "template 2: the valid lock is included — cached junk let the budget advance past the repeated prefix");
  size_t n_bridge = 0;
  for (const auto& t : bb2.txs)
    if (specie::consensus::BridgeOpsInTx(t) != 0)
      ++n_bridge;
  BOOST_CHECK_MESSAGE(n_bridge == 1, "exactly the one valid lock survives among bridge txs; found " << n_bridge);
}

BOOST_AUTO_TEST_CASE(prune_unappliable_bridge_txs_makes_progress_when_the_tip_advances_between_templates) {
  Fixture f = MakeFundedNode("prune-progress-tips", 500'000);
  const uint64_t base_fee = specie::consensus::BASE_FEE_GENESIS;

  auto Junk = [](uint8_t tag) {
    specie::tx::SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.chain_id = W(static_cast<uint8_t>(tag + 1));
    t.a_lock = 300'000;
    t.mint_selector = 7;
    t.dest = W(static_cast<uint8_t>(tag + 40));
    t.nonce = W(static_cast<uint8_t>(tag + 80));
    t.inputs.push_back({90'000'000ull, W(static_cast<uint8_t>(tag + 120)), W(static_cast<uint8_t>(tag + 160)), {}});
    return t;
  };
  specie::tx::SpecieTransaction good;
  good.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
  good.expiry_height = 4'000'000'000ull;
  good.chain_id = f.chain_id;
  good.a_lock = 300'000;
  good.mint_selector = 6;
  good.dest = W(0x60);
  good.nonce = W(0x61);
  {
    const uint64_t sin = 90'000'000ull;
    const uint64_t realized = specie_realized_fee(base_fee, good.version, 1, 1);
    good.fee_max = realized * 1000 + 1000;
    good.inputs.push_back({sin, W(0xA0), W(0xB0), {}});
    good.outputs.push_back({sin - good.a_lock - realized, W(0x50), W(0x51)});
  }
  specie::tx::Word good_id{};
  BOOST_REQUIRE(specie::tx::Txid(good, 3u, 0, good_id));
  auto good_included = [&](const specie::tx::BlockBody& bb) {
    for (const auto& t : bb.txs) {
      specie::tx::Word id{};
      specie::tx::Txid(t, 3u, 0, id);
      if (id == good_id)
        return true;
    }
    return false;
  };

  bool ever_included = false;
  int included_round = -1;
  for (int round = 0; round < 5 && !ever_included; ++round) {
    const uint64_t lh = static_cast<uint64_t>(f.node->Height() + 1);
    specie::tx::BlockBody bb;
    for (uint8_t i = 0; i < 32; ++i)
      bb.txs.push_back(Junk(i));
    bb.txs.push_back(good);
    {
      LOCK(::cs_main);
      f.node->PruneUnappliableBridgeTxs(bb, base_fee, lh);
    }
    if (good_included(bb)) {
      ever_included = true;
      included_round = round;
    }
    BOOST_REQUIRE_MESSAGE(f.node->MineTo(f.node->Height() + 1), "advance the tip between templates");
  }
  BOOST_CHECK_MESSAGE(
      ever_included,
      "the valid lock is examined+included within a few tip advances — the memo preserves progress across "
      "blocks (a wholesale clear on tip change would re-starve it every block)");
  BOOST_TEST_MESSAGE("valid lock first included at round " << included_round);
}

BOOST_AUTO_TEST_CASE(assembled_release_template_coinbase_pays_the_release_fee) {
  Fixture f = MakeFundedNode("b7-assembly", 500'000);
  Word owner{};
  owner[0] = 0x11;
  const uint64_t height = static_cast<uint64_t>(f.node->Height()) + 1;

  auto coinbase_sum = [](const std::vector<uint8_t>& blk) -> uint64_t {
    std::vector<uint8_t> body(blk.begin() + CBlockHeader::HEADER_SIZE, blk.end());
    specie::tx::BlockBody bb;
    BOOST_REQUIRE(specie::tx::DeserializeBlockBody(body, bb));
    uint64_t sum = 0;
    for (const auto& c : bb.coinbase)
      sum += c.amount;
    return sum;
  };

  auto none = f.node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE_MESSAGE(none.has_value(), "the node must assemble a no-release template");
  const uint64_t cb_none = coinbase_sum(*none);

  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = 100'000;
  r.dest = W(0xD0);
  r.nf = W(0x4C);
  auto one = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE_MESSAGE(one.has_value(), "the node must assemble a post-ramp release template");
  const uint64_t cb_one = coinbase_sum(*one);

  const uint64_t rel_fee = specie_release_fee(height, r.gross);
  BOOST_CHECK_EQUAL(rel_fee, 80u);
  BOOST_CHECK_MESSAGE(cb_none == specie::tx::Emission(height),
                      "no-release coinbase == emission(height) (Σsec == 0 with no txs) — got "
                          << cb_none << " want " << specie::tx::Emission(height));
  BOOST_CHECK_MESSAGE(cb_one == cb_none + rel_fee,
                      "assembled release template coinbase pays emission + release_fee(height, gross) — got "
                          << cb_one << " want " << (cb_none + rel_fee));
}

BOOST_AUTO_TEST_CASE(a_condemned_staged_release_is_dropped_so_the_miner_is_not_wedged) {
  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 4;
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("wedgedrop", start);
  f.node->SeedRegWordsForTest(f.chain_id, W(0xC0), W(0xB0));
  f.node->SetReleaseVerifier(&mock);
  f.node->SetRequireReleaseVerifyForTest(true);

  Word owner{};
  owner[0] = 0x11;
  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x49);
  BOOST_REQUIRE_MESSAGE(
      f.node->StageRelease(owner, {r}, {Witness()}),
      "the release ASSEMBLES (reserve funded, post-ramp) so it can be staged — the reject is at connect, not assembly");
  BOOST_REQUIRE_EQUAL(f.node->StagedReleaseCount(), 1u);

  const int target = f.node->Height() + 1;
  BOOST_CHECK_MESSAGE(f.node->MineTo(target),
                      "ONE MineTo must recover: drop the poison AND re-template to the target in the same call");
  BOOST_CHECK_EQUAL(f.node->Height(), target);
  BOOST_CHECK_MESSAGE(
      f.node->StagedReleaseCount() == 0u,
      "the condemned release was DROPPED — without the fix it stays staged and wedges the miner forever");
  BOOST_CHECK_MESSAGE(f.node->BridgeBalanceForTest(f.chain_id) == start,
                      "the condemned release applied NOTHING — the reserve is untouched");
}

BOOST_AUTO_TEST_CASE(a_condemned_release_mint_reports_a_retryable_outcome) {
  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 4;
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("wedgeretry", start);
  f.node->SeedRegWordsForTest(f.chain_id, W(0xC0), W(0xB0));
  f.node->SetReleaseVerifier(&mock);
  f.node->SetRequireReleaseVerifyForTest(true);

  Word owner{};
  owner[0] = 0x11;
  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x51);
  BOOST_REQUIRE(f.node->StageRelease(owner, {r}, {Witness()}));

  const int h0 = f.node->Height();
  std::string hash;
  const auto o = f.node->GenerateBlock(owner, {}, hash);
  BOOST_CHECK_MESSAGE(
      o == specie::node::NodeContext::MintOutcome::StaleTip,
      "a condemned release mint is RETRYABLE (StaleTip), not terminal: MineTo must re-template, not stop");
  BOOST_CHECK_EQUAL(f.node->Height(), h0);
  BOOST_CHECK_EQUAL(f.node->StagedReleaseCount(), 0u);
}

BOOST_AUTO_TEST_CASE(a_condemned_release_mint_reconciles_a_queued_candidate_that_wins) {
  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 4;
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("queuedwin", start);
  f.node->SeedRegWordsForTest(f.chain_id, W(0xC0), W(0xB0));
  f.node->SetReleaseVerifier(&mock);
  f.node->SetRequireReleaseVerifyForTest(true);

  Word owner{};
  owner[0] = 0x11;
  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x54);
  BOOST_REQUIRE(f.node->StageRelease(owner, {r}, {Witness()}));

  auto ob = f.node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE(ob.has_value());
  GrindTemplate(*ob);
  f.node->SetSuppressActivationForTest(true);
  f.node->SubmitBlock(*ob);
  Word rival{};
  rival[0] = 0x22;
  auto rb = f.node->AssembleTemplateBlockBytes(rival);
  BOOST_REQUIRE(rb.has_value());
  GrindTemplate(*rb);
  f.node->SubmitBlock(*rb);
  f.node->SetSuppressActivationForTest(false);

  const int h0 = f.node->Height();
  const std::size_t idx0 = f.node->IndexedBlockCount();
  BOOST_REQUIRE_MESSAGE(h0 == static_cast<int>(specie::consensus::AGG_LAG) + 2,
                        "both are QUEUED, neither connected — the tip is unmoved at " << h0);

  std::string hash;
  const auto o = f.node->GenerateBlock(owner, {}, hash);
  BOOST_CHECK_MESSAGE(o == specie::node::NodeContext::MintOutcome::StaleTip, "still the retryable outcome");
  BOOST_REQUIRE_MESSAGE(f.node->StagedReleaseCount() == 0u,
                        "our block was the condemned one (the drop ran), which is what puts the early return in play");
  BOOST_REQUIRE_MESSAGE(f.node->Height() == h0 + 1,
                        "the queued rival WON the activation that condemned ours: " << h0 << " -> "
                                                                                    << f.node->Height());
  BOOST_CHECK_MESSAGE(
      f.node->IndexedBlockCount() == idx0 + 1,
      "the adopted block is INDEXED — the retry exit reconciled the branch change instead of skipping it: "
          << idx0 << " -> " << f.node->IndexedBlockCount());
}

BOOST_AUTO_TEST_CASE(a_condemned_candidate_does_not_delete_a_stage_replaced_mid_grind) {
  specie::consensus::fold::MockReleaseVerifier mock;
  mock.code = 4;
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("stageswap", start);
  f.node->SeedRegWordsForTest(f.chain_id, W(0xC0), W(0xB0));
  f.node->SetReleaseVerifier(&mock);
  f.node->SetRequireReleaseVerifyForTest(true);

  Word owner{};
  owner[0] = 0x11;
  specie::tx::BlockRelease a;
  a.chain_id = f.chain_id;
  a.gross = net;
  a.dest = W(0xD0);
  a.nf = W(0x52);
  BOOST_REQUIRE(f.node->StageRelease(owner, {a}, {Witness()}));

  specie::tx::BlockRelease b = a;
  b.nf = W(0x53);
  int swaps = 0;
  f.node->SetMineRefreshProbeForTest([&]() -> bool {
    if (swaps++ == 0)
      BOOST_REQUIRE(f.node->StageRelease(owner, {b}, {Witness()}));
    return false;
  });

  std::string hash;
  const auto o = f.node->GenerateBlock(owner, {}, hash);
  f.node->SetMineRefreshProbeForTest(nullptr);
  BOOST_REQUIRE_MESSAGE(swaps >= 1, "the grind probe fired, so the stage really was replaced mid-grind");
  BOOST_CHECK_MESSAGE(o == specie::node::NodeContext::MintOutcome::StaleTip, "still retryable");
  BOOST_CHECK_MESSAGE(f.node->StagedReleaseCount() == 1u,
                      "B SURVIVES: the verdict condemned A, the release B carries has never been judged — held "
                          << f.node->StagedReleaseCount());
}

BOOST_AUTO_TEST_CASE(clear_staged_releases_drops_a_held_stage) {
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("clearstage", start);
  Word owner{};
  owner[0] = 0x11;
  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x4A);
  BOOST_REQUIRE(f.node->StageRelease(owner, {r}, {Witness()}));
  BOOST_REQUIRE_EQUAL(f.node->StagedReleaseCount(), 1u);
  BOOST_CHECK_EQUAL(f.node->ClearStagedReleases(), 1u);
  BOOST_CHECK_EQUAL(f.node->StagedReleaseCount(), 0u);
  BOOST_CHECK_EQUAL(f.node->ClearStagedReleases(), 0u);
}

BOOST_AUTO_TEST_CASE(verify_release_bundle_reports_the_verdict_and_unregistered) {
  specie::consensus::fold::MockReleaseVerifier mock;
  const uint64_t start = 500'000, net = 100'000;
  Fixture f = MakeFundedNode("verifybundle", start);
  const Word reg_vk = W(0xC0), reg_burn = W(0xB0);
  f.node->SeedRegWordsForTest(f.chain_id, reg_vk, reg_burn);
  f.node->SetReleaseVerifier(&mock);

  specie::tx::BlockRelease r;
  r.chain_id = f.chain_id;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x4B);
  specie::tx::ReleaseWitness w = Witness();

  mock.code = 3;
  std::string reason;
  BOOST_CHECK_EQUAL(f.node->VerifyReleaseBundle(r, w, reason), 3);
  BOOST_CHECK_MESSAGE(reason.find("ParamMismatch") != std::string::npos,
                      "the code is decoded to a human reason, got '" << reason << "'");
  BOOST_REQUIRE_EQUAL(mock.calls.size(), 1u);
  BOOST_CHECK_MESSAGE(std::equal(reg_vk.begin(), reg_vk.end(), mock.calls[0].reg_vk_commit.begin()),
                      "the dry verify forwarded the REGISTERED vk_commit — the same root-of-trust connect uses");

  mock.code = 0;
  BOOST_CHECK_EQUAL(f.node->VerifyReleaseBundle(r, w, reason), 0);
  BOOST_CHECK_MESSAGE(reason.find("ACCEPT") != std::string::npos,
                      "an accept decodes to ACCEPT, got '" << reason << "'");

  specie::tx::BlockRelease u = r;
  u.chain_id = W(0x77);
  const size_t calls_before = mock.calls.size();
  BOOST_CHECK_EQUAL(f.node->VerifyReleaseBundle(u, w, reason), specie::node::NodeContext::RELEASE_CHAIN_UNREGISTERED);
  BOOST_CHECK_MESSAGE(reason.find("UNREGISTERED") != std::string::npos,
                      "an unregistered chain says so, got '" << reason << "'");
  BOOST_CHECK_MESSAGE(mock.calls.size() == calls_before, "an unregistered chain short-circuits before the verifier");
  f.node->SetReleaseVerifier(nullptr);
}

BOOST_AUTO_TEST_CASE(get_bridge_registration_reads_the_live_root_of_trust) {
  const uint64_t start = 500'000;
  Fixture f = MakeFundedNode("regreadback", start);
  const Word reg_vk = W(0xC0), reg_burn = W(0xB0);
  f.node->SeedRegWordsForTest(f.chain_id, reg_vk, reg_burn);
  Word vk{}, bc{}, an{};
  BOOST_REQUIRE_MESSAGE(f.node->GetBridgeRegistration(f.chain_id, vk, bc, an),
                        "a registered chain reports its root-of-trust");
  BOOST_CHECK_MESSAGE(std::equal(reg_vk.begin(), reg_vk.end(), vk.begin()), "vk_commit matches the registration");
  BOOST_CHECK_MESSAGE(std::equal(reg_burn.begin(), reg_burn.end(), bc.begin()), "burn_contract matches");
  Word v2{}, b2{}, a2{};
  BOOST_CHECK_MESSAGE(!f.node->GetBridgeRegistration(W(0x77), v2, b2, a2),
                      "an unregistered chain reports false (not a zero-filled answer)");
}

BOOST_AUTO_TEST_CASE(failed_disconnect_preserves_bridge_and_refuses_subsequent_blocks) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-in-e2e-disc-fail-latch";
  const sfs::path dir_fork = sfs::temp_directory_path() / "specie-bridge-in-e2e-disc-fail-fork";
  sfs::remove_all(dir);
  sfs::remove_all(dir_fork);

  const uint64_t start = 500'000;
  const uint64_t gross = 100'000;
  specie::chainstate::BridgeState::RegParams reg_p{};
  reg_p.burn_contract = W(0x33);
  reg_p.anchor_genesis = W(0x90);
  reg_p.release_vk_commit = W(0x53);
  Word chain_id{};
  Word owner_main{};
  owner_main[0] = 0x11;
  Word owner_fork{};
  owner_fork[0] = 0x22;
  const int parent_h = static_cast<int>(specie::consensus::AGG_LAG) + 2;

  {
    auto setup = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(setup->Startup());
    setup->SetAggproofEnforce(false);
    setup->SetMiningOwner(owner_main);
    BOOST_REQUIRE(setup->MineTo(parent_h - 1) && setup->Height() == parent_h - 1);
    chain_id = setup->SeedBridgeParamsForTest(reg_p, start);
    BOOST_REQUIRE(setup->MineTo(parent_h) && setup->Height() == parent_h);
  }
  sfs::copy(dir, dir_fork, sfs::copy_options::recursive);

  std::vector<uint8_t> a1_bytes;
  std::vector<uint8_t> a2_bytes;
  {
    auto fork = specie::node::NodeContext::Create("regtest", dir_fork);
    BOOST_REQUIRE(fork->Startup());
    fork->SetAggproofEnforce(false);

    auto a1 = fork->AssembleTemplateBlockBytes(owner_fork);
    BOOST_REQUIRE(a1.has_value());
    GrindTemplate(*a1);
    BOOST_REQUIRE(fork->SubmitBlock(*a1) == O::CONNECTED);
    a1_bytes = std::move(*a1);

    auto a2 = fork->AssembleTemplateBlockBytes(owner_fork);
    BOOST_REQUIRE(a2.has_value());
    GrindTemplate(*a2);
    BOOST_REQUIRE(fork->SubmitBlock(*a2) == O::CONNECTED);
    a2_bytes = std::move(*a2);
  }
  sfs::remove_all(dir_fork);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  node->SetAggproofEnforce(false);
  const Word bridge_before = node->BridgeRoot();

  specie::tx::BlockRelease r1;
  r1.chain_id = chain_id;
  r1.gross = gross;
  r1.dest = W(0xD0);
  r1.nf = W(0x44);
  specie::consensus::ReleaseEffect eff1{};
  BOOST_REQUIRE(specie::consensus::CheckRelease(r1, static_cast<uint64_t>(parent_h + 1), eff1) ==
                specie::consensus::ReleaseGateError::Ok);

  auto b_bytes = node->AssembleTemplateBlockBytesWithReleases(owner_main, {r1}, {Witness()});
  BOOST_REQUIRE(b_bytes.has_value());
  GrindTemplate(*b_bytes);
  BOOST_REQUIRE(node->SubmitBlock(*b_bytes) == O::CONNECTED);
  const std::string b_hex = node->BestBlockHashHex();
  const auto b_hash = uint256::FromHex(b_hex);
  BOOST_REQUIRE(b_hash.has_value());
  const Word bridge_at_b = node->BridgeRoot();
  BOOST_REQUIRE(bridge_at_b != bridge_before);
  BOOST_REQUIRE_EQUAL(node->BridgeBalanceForTest(chain_id), start - gross);
  BOOST_REQUIRE_EQUAL(node->CoinIsLive(eff1.coin.data()), 1);

  specie::tx::BlockRelease r2;
  r2.chain_id = chain_id;
  r2.gross = gross;
  r2.dest = W(0xD1);
  r2.nf = W(0x45);
  auto c_honest = node->AssembleTemplateBlockBytesWithReleases(owner_main, {r2}, {Witness()});
  BOOST_REQUIRE(c_honest.has_value());
  GrindTemplate(*c_honest);
  CBlockHeader c_hdr;
  BOOST_REQUIRE(c_hdr.Deserialize(c_honest->data(), CBlockHeader::HEADER_SIZE));
  const uint256 c_hash = c_hdr.GetHash();

  BOOST_REQUIRE(node->SubmitBlock(a1_bytes) == O::CONNECTED);
  BOOST_REQUIRE_EQUAL(node->BestBlockHashHex(), b_hex);

  node->Db().TestSetFailJournalReads(true);
  const O reorg_out = node->SubmitBlock(a2_bytes);
  node->Db().TestSetFailJournalReads(false);

  BOOST_CHECK_MESSAGE(reorg_out == O::SYSTEM_ERROR,
                      "a failed disconnect during reorg must report SYSTEM_ERROR, got " << static_cast<int>(reorg_out));
  BOOST_CHECK(node->HadFatalError());
  BOOST_CHECK(node->Chainstate().HadFatalError());
  BOOST_CHECK_EQUAL(node->Height(), parent_h + 1);
  BOOST_CHECK_EQUAL(node->BestBlockHashHex(), b_hex);
  BOOST_CHECK_MESSAGE(node->BridgeRoot() == bridge_at_b,
                      "m_bridge must roll back to tip B when disconnect fails, not stay rewound at parent");
  BOOST_CHECK_EQUAL(node->BridgeBalanceForTest(chain_id), start - gross);
  const auto elig = node->GetBridgeEligibility(chain_id, {r1.nf});
  BOOST_REQUIRE_EQUAL(elig.nullifiers_spent.size(), 1u);
  BOOST_CHECK_MESSAGE(elig.nullifiers_spent[0], "B's spent nullifier must remain spent while tip stays at B");
  BOOST_CHECK_EQUAL(node->CoinIsLive(eff1.coin.data()), 1);

  const O child_out = node->SubmitBlock(*c_honest);
  BOOST_CHECK_MESSAGE(child_out == O::SYSTEM_ERROR,
                      "after a latched fatal error, a child submission must return SYSTEM_ERROR, got "
                          << static_cast<int>(child_out));
  BOOST_CHECK_EQUAL(node->Height(), parent_h + 1);
  BOOST_CHECK_EQUAL(node->BestBlockHashHex(), b_hex);
  BOOST_CHECK(node->BridgeRoot() == bridge_at_b);
  {
    LOCK(::cs_main);
    const ::CBlockIndex* ci = node->Chainstate().LookupBlockIndex(c_hash);
    BOOST_CHECK_MESSAGE(!ci || !(ci->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)),
                        "an honest child submitted after a fatal error must never be marked FAILED");
  }
  BOOST_CHECK(!node->InvalidateBlock(*b_hash));
  BOOST_CHECK(!node->ReconsiderBlock(*b_hash));
  BOOST_CHECK(!WITH_LOCK(::cs_main, return node->Chainstate().ActivateBestChain(nullptr)));

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(failed_fallback_bridge_rebuild_preserves_bridge_and_latches_fatal) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bridge-in-e2e-fallback-rebuild-fatal";
  sfs::remove_all(dir);
  Word owner{};
  owner[0] = 0x11;

  std::string b_hex;
  uint256 b_hash;
  Word bridge_at_b{};
  std::vector<uint8_t> c_honest;
  uint256 c_hash;
  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());
    node->SetAggproofEnforce(false);
    node->SetMiningOwner(owner);
    BOOST_REQUIRE(node->MineTo(4) && node->Height() == 4);
    b_hex = node->BestBlockHashHex();
    const auto parsed = uint256::FromHex(b_hex);
    BOOST_REQUIRE(parsed.has_value());
    b_hash = *parsed;
    bridge_at_b = node->BridgeRoot();

    auto tmpl = node->AssembleTemplateBlockBytes(owner);
    BOOST_REQUIRE(tmpl.has_value());
    GrindTemplate(*tmpl);
    CBlockHeader ch;
    BOOST_REQUIRE(ch.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
    c_hash = ch.GetHash();
    c_honest = std::move(*tmpl);
  }

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  node->SetAggproofEnforce(false);
  BOOST_REQUIRE_EQUAL(node->Height(), 4);
  BOOST_REQUIRE_EQUAL(node->BestBlockHashHex(), b_hex);
  const Word empty_bridge = node->BridgeRoot();
  const Word chain_id = W(0x33);
  const uint64_t seeded_balance = 500'000;
  node->SeedBridgeForTest(chain_id, W(0x90), seeded_balance);
  bridge_at_b = node->BridgeRoot();
  BOOST_REQUIRE(bridge_at_b != empty_bridge);
  BOOST_REQUIRE_EQUAL(node->BridgeBalanceForTest(chain_id), seeded_balance);

  // After restart the in-memory snapshot ring is empty, so disconnect uses fallback rebuild.
  node->SetBodyReadFailForTest(true);
  BOOST_CHECK(!node->InvalidateBlock(b_hash));
  node->SetBodyReadFailForTest(false);

  BOOST_CHECK_GE(node->BridgeRebuildCountForTest(), 1u);
  BOOST_CHECK(node->HadFatalError());
  BOOST_CHECK(node->Chainstate().HadFatalError());
  BOOST_CHECK_EQUAL(node->Height(), 4);
  BOOST_CHECK_EQUAL(node->BestBlockHashHex(), b_hex);
  BOOST_CHECK_MESSAGE(node->BridgeRoot() == bridge_at_b,
                      "a failed fallback rebuild must restore the pre-disconnect bridge state");
  BOOST_CHECK_EQUAL(node->BridgeBalanceForTest(chain_id), seeded_balance);

  const O child_out = node->SubmitBlock(c_honest);
  BOOST_CHECK_MESSAGE(child_out == O::SYSTEM_ERROR,
                      "after a fallback-rebuild fatal error, child submission must return SYSTEM_ERROR, got "
                          << static_cast<int>(child_out));
  BOOST_CHECK_EQUAL(node->Height(), 4);
  BOOST_CHECK_EQUAL(node->BestBlockHashHex(), b_hex);
  {
    LOCK(::cs_main);
    const ::CBlockIndex* ci = node->Chainstate().LookupBlockIndex(c_hash);
    BOOST_CHECK_MESSAGE(!ci || !(ci->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)),
                        "a child submitted after fallback-rebuild fatal must not be marked FAILED");
  }

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
