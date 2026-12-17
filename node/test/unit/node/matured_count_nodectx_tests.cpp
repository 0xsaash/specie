// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the matured-count check at the real chainstate layer, through NodeContext::SubmitBlock.
// The commit-seam tests drive BlockCommit::Connect with substitute payload sources. These cases
// instead exercise the production re-derivation path: a submitted block is re-derived, the coin state
// is applied, and the in-memory tip and block-index FAILED mark actually change.
//
// The vulnerable window is regtest heights 7 and 8: past the aggproof ramp, so the enforce gate is
// live, but no coinbase has matured yet (AGG_LAG = 6, coinbase maturity = 8), so the derived matured
// set is empty. The body grammar rule requires the recorded matured count to equal the popped count,
// so a block with a padded release slot there must be rejected, indexed and condemned. A padded slot
// alongside a nonzero matured count must be refused by the pairing guard.

#include <node/node_context.hpp>
#include <chainstate/block.hpp>
#include <chainstate/block_transition.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/validation.hpp>
#include <chainstate/chain.h>
#include <chainstate/pow.hpp>
#include <chainstate/block_submit_outcome.h>
#include <consensus/consensus_constants.h>
#include <ledger/coin_state.hpp>
#include <ledger/payload_root.hpp>
#include <tx/transaction.hpp>
#include <kernel/cs_main.h>
#include <sync.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <cstring>
#include <filesystem>
#include <memory>
#include <vector>

using O = specie::chainstate::BlockSubmitOutcome;
namespace sfs = std::filesystem;

namespace {

specie::tx::Word W(uint8_t seed) {
  specie::tx::Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

uint384 U384(const specie::tx::Word& b) {
  uint384 w;
  std::memcpy(w.begin(), b.data(), 48);
  return w;
}

specie::tx::ReleaseWitness Witness() {
  specie::tx::ReleaseWitness w;
  w.proof = std::vector<uint8_t>(256, 0xAB);
  w.vk = std::vector<uint8_t>(64, 0xCD);
  for (size_t i = 0; i < specie::tx::pw::COUNT; ++i)
    w.params[i] = W(static_cast<uint8_t>(0x51 + i));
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

specie::ledger::Word ScratchRoot(const sfs::path& dir,
                                 const std::vector<specie::tx::Word>& matured_cb,
                                 const specie::tx::BlockBody& bb,
                                 uint64_t height) {
  sfs::remove_all(dir);
  sfs::create_directories(dir);
  specie::ledger::Word root{};
  {
    specie::ledger::CoinState probe(dir);
    std::vector<specie::chainstate::TransitionOp> ops;
    BOOST_REQUIRE(specie::chainstate::BuildBlockOps(matured_cb, bb, height, ops));
    specie::ledger::PlacedBlock pblk;
    BOOST_REQUIRE(specie::chainstate::BuildPlacedBlock(ops, pblk));
    std::vector<uint8_t> rec;
    BOOST_REQUIRE(probe.ApplyPlaced(pblk, root, rec) == specie::ledger::CoinStateStatus::OK);
  }
  sfs::remove_all(dir);
  return root;
}

std::vector<uint8_t> Reassemble(const std::vector<uint8_t>& honest_block,
                                const specie::tx::BlockBody& bb,
                                const specie::tx::Word& root) {
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(honest_block.data(), CBlockHeader::HEADER_SIZE));
  h.stateRoot = U384(root);
  const auto pr = specie::ledger::ComputePayloadRoot(bb);
  std::memcpy(h.payloadRoot.begin(), pr.data(), 32);
  const auto hdr = h.Serialize();
  std::vector<uint8_t> blk(hdr.begin(), hdr.end());
  const auto body = specie::tx::SerializeBlockBody(bb);
  blk.insert(blk.end(), body.begin(), body.end());
  return blk;
}

}

BOOST_AUTO_TEST_SUITE(matured_count_nodectx)

BOOST_AUTO_TEST_CASE(a_padded_slot_release_in_the_zero_matured_window_is_rejected_by_the_count_check) {
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const uint64_t N = static_cast<uint64_t>(LAG) + 1;
  const sfs::path dir = sfs::temp_directory_path() / "specie-matured-nodectx-window";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  BOOST_REQUIRE(node->EnableMockProof());
  node->SetAggproofEnforce(true);
  specie::tx::Word owner{};
  owner[0] = 0x11;
  node->SetMiningOwner(owner);

  BOOST_REQUIRE_MESSAGE(node->MineTo(LAG), "mine the ramp; the tip is at AGG_LAG, S still empty (maturity 8)");
  node->WaitForProducerIdle();
  BOOST_REQUIRE_MESSAGE(node->CoverageHeight() >= static_cast<int64_t>(N) - LAG,
                        "verified ancestor coverage reaches N - AGG_LAG (" << (static_cast<int64_t>(N) - LAG)
                                                                           << "); got " << node->CoverageHeight());

  const specie::tx::Word cid = W(0x33);
  const uint64_t start = 500'000, net = 100'000;
  node->SeedBridgeForTest(cid, W(0x90), start);

  specie::tx::BlockRelease r;
  r.chain_id = cid;
  r.gross = net;
  r.dest = W(0xD0);
  r.nf = W(0x44);
  auto honest = node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {Witness()});
  BOOST_REQUIRE_MESSAGE(honest.has_value(), "assemble the honest release block at height N");

  specie::tx::BlockBody bb;
  BOOST_REQUIRE(specie::tx::DeserializeBlockBody(
      std::span<const uint8_t>(honest->data() + CBlockHeader::HEADER_SIZE, honest->size() - CBlockHeader::HEADER_SIZE),
      bb));
  BOOST_REQUIRE_MESSAGE(bb.matured_slots.empty(),
                        "height N is in the zero-matured window (nothing matured before maturity 8) — got "
                            << bb.matured_slots.size() << " matured slots");

  const specie::ledger::Word r_single = ScratchRoot(dir / "probe-single", {}, bb, N);
  specie::tx::Word r_single_w{};
  std::memcpy(r_single_w.data(), r_single.data(), 48);
  {
    CBlockHeader hh;
    BOOST_REQUIRE(hh.Deserialize(honest->data(), CBlockHeader::HEADER_SIZE));
    BOOST_REQUIRE_MESSAGE(std::memcmp(hh.stateRoot.begin(), r_single.data(), 48) == 0,
                          "the scratch single-release root reproduces the node's honest header root");
  }

  specie::tx::BlockBody bb_pad = bb;
  bb_pad.matured_slots.push_back(1000u);
  std::vector<uint8_t> padded = Reassemble(*honest, bb_pad, r_single_w);
  GrindTemplate(padded);
  CBlockHeader padded_hdr;
  BOOST_REQUIRE(padded_hdr.Deserialize(padded.data(), CBlockHeader::HEADER_SIZE));
  const uint64_t writes0 = node->BodyWriteCount();
  const O out_b = node->SubmitBlock(padded);
  BOOST_CHECK_MESSAGE(
      out_b == O::INVALID,
      "a padded matured-slot section (recorded 1 != derived 0) is refused in pre-persist derivation -> INVALID "
      "— got "
          << static_cast<int>(out_b));
  BOOST_CHECK_EQUAL(node->Height(), LAG);
  BOOST_CHECK_MESSAGE(node->BodyWriteCount() == writes0,
                      "the zero-matured count check refuses the block before its body is persisted");
  {
    LOCK(::cs_main);
    specie::validation::ValidationState vs;
    BOOST_CHECK_MESSAGE(node->Chainstate().AcceptBlockHeader(padded_hdr, vs) == nullptr,
                        "the refused padded header is remembered as invalid and cannot be re-indexed");
  }

  // Pre-indexed path: a second padded block with its own header, indexed before its body arrives.
  std::vector<uint8_t> padded_pre = padded;
  {
    CBlockHeader h;
    BOOST_REQUIRE(h.Deserialize(padded_pre.data(), CBlockHeader::HEADER_SIZE));
    h.nTime += 1;
    const auto ser = h.Serialize();
    std::copy(ser.begin(), ser.end(), padded_pre.begin());
  }
  GrindTemplate(padded_pre);
  CBlockHeader pre_hdr;
  BOOST_REQUIRE(pre_hdr.Deserialize(padded_pre.data(), CBlockHeader::HEADER_SIZE));
  const uint256 pre_id = pre_hdr.GetHash();
  {
    LOCK(::cs_main);
    specie::validation::ValidationState vs;
    BOOST_REQUIRE(node->Chainstate().AcceptBlockHeader(pre_hdr, vs) != nullptr);
  }
  BOOST_CHECK_MESSAGE(node->SubmitBlock(padded_pre) == O::INVALID,
                      "the padded body against a pre-indexed header must return INVALID");
  BOOST_CHECK_MESSAGE(node->BodyWriteCount() == writes0, "neither padded body is persisted");
  {
    LOCK(::cs_main);
    const ::CBlockIndex* bi = node->Chainstate().LookupBlockIndex(pre_id);
    BOOST_REQUIRE_MESSAGE(bi != nullptr, "the pre-indexed padded header remains in the block index");
    BOOST_CHECK_MESSAGE(
        bi->nStatus & BLOCK_FAILED_VALID,
        "a pre-indexed header whose body fails the zero-matured count check is marked BLOCK_FAILED_VALID");
  }

  std::vector<uint8_t> accepted = *honest;
  GrindTemplate(accepted);
  const O out_a = node->SubmitBlock(accepted);
  BOOST_CHECK_MESSAGE(out_a == O::CONNECTED,
                      "the clean release block (no padded slot) connects — got " << static_cast<int>(out_a));
  BOOST_CHECK_EQUAL(node->Height(), static_cast<int>(N));
  BOOST_CHECK_MESSAGE(node->BridgeBalanceForTest(cid) == start - net, "the pool took the release's single gross debit");

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(a_padded_slot_with_a_nonzero_matured_count_is_refused_by_pairing) {
  const int LAG = static_cast<int>(specie::consensus::AGG_LAG);
  const sfs::path dir = sfs::temp_directory_path() / "specie-matured-nodectx-nonzero";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  BOOST_REQUIRE(node->EnableMockProof());
  node->SetAggproofEnforce(true);
  specie::tx::Word owner{};
  owner[0] = 0x11;
  node->SetMiningOwner(owner);

  const int tip = 9;
  // Height H matures the coinbase of height H - 8. Genesis has no coinbase, so the first matured
  // slot appears at height 9.
  const int maturity = specie::chainstate::ChainParams::CreateRegTest()->GetConsensus().nCoinbaseMaturity;
  BOOST_REQUIRE_EQUAL(maturity, 8);
  for (int next = LAG + 1; next <= tip; ++next) {
    BOOST_REQUIRE(node->MineTo(next - 1));
    node->WaitForProducerIdle();
    auto t = node->AssembleTemplateBlockBytes(owner);
    BOOST_REQUIRE(t.has_value());
    specie::tx::BlockBody tb;
    BOOST_REQUIRE(specie::tx::DeserializeBlockBody(
        std::span<const uint8_t>(t->data() + CBlockHeader::HEADER_SIZE, t->size() - CBlockHeader::HEADER_SIZE),
        tb));
    const size_t want = next > maturity ? 1u : 0u;
    BOOST_CHECK_MESSAGE(tb.matured_slots.size() == want,
                        "template at height " << next << " matures " << tb.matured_slots.size() << " coinbases, want "
                                              << want);
  }
  BOOST_REQUIRE(node->MineTo(tip));
  node->WaitForProducerIdle();

  auto honest = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(honest.has_value());
  specie::tx::BlockBody bb;
  BOOST_REQUIRE(specie::tx::DeserializeBlockBody(
      std::span<const uint8_t>(honest->data() + CBlockHeader::HEADER_SIZE, honest->size() - CBlockHeader::HEADER_SIZE),
      bb));
  BOOST_REQUIRE_MESSAGE(bb.matured_slots.size() == 1,
                        "past maturity, the block matures exactly one coinbase — got " << bb.matured_slots.size());

  GrindTemplate(*honest);
  BOOST_REQUIRE(node->SubmitBlock(*honest) == O::CONNECTED);
  BOOST_CHECK_EQUAL(node->Height(), tip + 1);

  auto padded = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(padded.has_value());
  GrindTemplate(*padded);
  {
    const size_t hdr = CBlockHeader::HEADER_SIZE;
    specie::tx::BlockBody pb;
    BOOST_REQUIRE(
        specie::tx::DeserializeBlockBody(std::span<const uint8_t>(padded->data() + hdr, padded->size() - hdr), pb));
    pb.matured_slots.push_back(3u);
    CBlockHeader ph;
    BOOST_REQUIRE(ph.Deserialize(padded->data(), hdr));
    const auto pr = specie::ledger::ComputePayloadRoot(pb);
    std::memcpy(ph.payloadRoot.begin(), pr.data(), 32);
    const auto phs = ph.Serialize();
    const std::vector<uint8_t> nb = specie::tx::SerializeBlockBody(pb);
    padded->assign(phs.begin(), phs.end());
    padded->insert(padded->end(), nb.begin(), nb.end());
  }
  GrindTemplate(*padded);
  // The payloadRoot commits to the padded body, so the block gets past the payload check and is
  // refused by the matured pairing guard in the pre-persist re-derivation: nothing is written.
  const uint64_t writes0 = node->BodyWriteCount();
  const O out = node->SubmitBlock(*padded);
  BOOST_CHECK_MESSAGE(out == O::INVALID,
                      "a padded matured count (2 != derived 1) is refused by the pairing guard — got "
                          << static_cast<int>(out));
  BOOST_CHECK_EQUAL(node->Height(), tip + 1);
  BOOST_CHECK_MESSAGE(node->BodyWriteCount() == writes0,
                      "the pairing guard refuses the block before its body is persisted");

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(submit_block_rejects_over_maxcb_coinbase_before_persist) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-matured-nodectx-maxcb";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  const specie::tx::Word owner = W(0x11);
  node->SetMiningOwner(owner);

  auto tmpl = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl.has_value());

  specie::tx::BlockBody bb;
  const size_t hdr = CBlockHeader::HEADER_SIZE;
  BOOST_REQUIRE(specie::tx::DeserializeBlockBody(std::span<const uint8_t>(tmpl->data() + hdr, tmpl->size() - hdr), bb));
  const uint64_t total = bb.coinbase[0].amount;
  bb.coinbase.clear();
  bb.coinbase.push_back({total - 2, W(0x11)});
  bb.coinbase.push_back({1, W(0x22)});
  bb.coinbase.push_back({1, W(0x33)});

  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(tmpl->data(), hdr));
  const auto pr = specie::ledger::ComputePayloadRoot(bb);
  std::memcpy(h.payloadRoot.begin(), pr.data(), 32);
  const auto hs = h.Serialize();
  std::vector<uint8_t> blk(hs.begin(), hs.end());
  const auto body = specie::tx::SerializeBlockBody(bb);
  blk.insert(blk.end(), body.begin(), body.end());
  GrindTemplate(blk);

  const uint64_t writes0 = node->BodyWriteCount();
  BOOST_CHECK_MESSAGE(node->SubmitBlock(blk) == O::INVALID,
                      "a body with > MAXCB coinbase outputs must be rejected at parse before reaching ring derivation");
  BOOST_CHECK_EQUAL(node->BodyWriteCount(), writes0);
  BOOST_CHECK_EQUAL(node->Height(), 0);

  node.reset();
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()
