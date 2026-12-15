// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that a release stapled onto an already-built block is refused at receipt.
// The header's payloadRoot commits to every release leaf, so splicing a release into a template body
// leaves a header whose payloadRoot no longer matches the body, and the block is refused on that check.
// The stapled block keeps the honest block's header and hash, so two independent nodes are used: the
// release-free control connects on one, the stapled block is refused on the other. The refusal must
// not mark the shared header failed: with the header already indexed (header-first arrival), the
// honest body for the same header still connects afterwards.
#include <node/node_context.hpp>
#include <chainstate/block.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/chain.h>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/validation.hpp>
#include <kernel/cs_main.h>
#include <ledger/ledger_abi.h>
#include <ledger/payload_root.hpp>
#include <tx/transaction.hpp>

#include <boost/test/unit_test.hpp>

#include <filesystem>
#include <algorithm>
#include <vector>

using specie::tx::Word;
using O = specie::chainstate::BlockSubmitOutcome;
namespace sfs = std::filesystem;

namespace {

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

Word W(uint8_t seed) {
  Word w{};
  for (size_t i = 0; i < 12; ++i)
    w[i * 4] = static_cast<uint8_t>(seed + i);
  return w;
}

}

BOOST_AUTO_TEST_SUITE(bridge_in_failclosed)

BOOST_AUTO_TEST_CASE(a_release_stapled_onto_a_valid_block_is_refused_at_connect) {
  const sfs::path dir_a = sfs::temp_directory_path() / "specie-bridge-in-failclosed-a";
  const sfs::path dir_b = sfs::temp_directory_path() / "specie-bridge-in-failclosed-b";
  sfs::remove_all(dir_a);
  sfs::remove_all(dir_b);

  Word owner{};
  owner[0] = 0x11;
  auto build = [&](const sfs::path& d) {
    auto n = specie::node::NodeContext::Create("regtest", d);
    BOOST_REQUIRE(n->Startup());
    BOOST_REQUIRE(n->ConnectCoinbaseBlock({{specie_emission(1), owner}}) && n->Height() == 1);
    BOOST_REQUIRE(n->ConnectCoinbaseBlock({{specie_emission(2), owner}}) && n->Height() == 2);
    return n;
  };
  auto node_a = build(dir_a);
  auto node_b = build(dir_b);

  auto tmpl_a = node_a->AssembleTemplateBlockBytes(owner);
  auto tmpl_b = node_b->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl_a && tmpl_a->size() > CBlockHeader::HEADER_SIZE);
  BOOST_REQUIRE(tmpl_b && tmpl_b->size() > CBlockHeader::HEADER_SIZE);

  std::vector<uint8_t> honest = *tmpl_a;
  GrindTemplate(honest);
  BOOST_CHECK_MESSAGE(node_a->SubmitBlock(honest) == O::CONNECTED,
                      "the release-FREE template must still connect — this is what makes the negative meaningful");

  const auto& tmpl = tmpl_b;
  const std::vector<uint8_t> body(tmpl->begin() + CBlockHeader::HEADER_SIZE, tmpl->end());
  specie::tx::BlockBody bb;
  BOOST_REQUIRE(specie::tx::DeserializeBlockBody(body, bb));
  BOOST_REQUIRE(bb.releases.empty());

  specie::tx::BlockRelease rel;
  rel.chain_id = W(0x21);
  rel.gross = 40000;
  rel.dest = W(0x31);
  rel.nf = W(0x41);
  bb.releases.push_back(rel);

  // spec: def:relayedextra
  specie::tx::ReleaseWitness wit;
  bb.witnesses.push_back(wit);

  const auto rel_body = specie::tx::SerializeBlockBody(bb);
  std::vector<uint8_t> with_release(tmpl->begin(), tmpl->begin() + CBlockHeader::HEADER_SIZE);
  with_release.insert(with_release.end(), rel_body.begin(), rel_body.end());
  GrindTemplate(with_release);

  CBlockHeader stapled_hdr;
  BOOST_REQUIRE(stapled_hdr.Deserialize(with_release.data(), CBlockHeader::HEADER_SIZE));
  const auto stapled_pr = specie::ledger::ComputePayloadRoot(bb);
  BOOST_REQUIRE_MESSAGE(!std::equal(stapled_pr.begin(), stapled_pr.end(), stapled_hdr.payloadRoot.begin()),
                        "the release changes the body's payloadRoot, so the header no longer commits to the body");

  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    const ::CBlockIndex* pi = node_b->Chainstate().AcceptBlockHeader(stapled_hdr, st);
    BOOST_REQUIRE_MESSAGE(pi != nullptr && !(pi->nStatus & BLOCK_FAILED_VALID),
                          "the shared header is indexed before any body arrives");
  }

  const O got = node_b->SubmitBlock(with_release);
  BOOST_CHECK_MESSAGE(got == O::INVALID,
                      "a block whose body carries a release its header does not commit to must be INVALID (got outcome "
                          << static_cast<int>(got) << ")");
  BOOST_CHECK_EQUAL(node_b->Height(), 2);
  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node_b->Chainstate().LookupBlockIndex(stapled_hdr.GetHash());
    BOOST_REQUIRE(pi != nullptr);
    BOOST_CHECK_MESSAGE(!(pi->nStatus & BLOCK_FAILED_VALID),
                        "a body that does not match its header's payloadRoot must not condemn the header");
  }

  std::vector<uint8_t> b_clean = *tmpl_b;
  GrindTemplate(b_clean);
  BOOST_CHECK_MESSAGE(
      std::equal(b_clean.begin(), b_clean.begin() + CBlockHeader::HEADER_SIZE, with_release.begin()),
      "the stapled block must share the honest block's header — splicing a release into an already-built "
      "body recomputes nothing, so the two grind to the same nonce and the same hash. This is why the "
      "suite uses two nodes: on one node the second submission would short-circuit as a known block.");

  const O honest_b = node_b->SubmitBlock(b_clean);
  BOOST_CHECK_MESSAGE(honest_b == O::CONNECTED,
                      "the honest body for the same header must still connect after the stapled copy was refused; "
                      "a payload mismatch must not mark the header failed (got outcome "
                          << static_cast<int>(honest_b) << ")");
  BOOST_CHECK_EQUAL(node_b->Height(), 3);
}

BOOST_AUTO_TEST_SUITE_END()
