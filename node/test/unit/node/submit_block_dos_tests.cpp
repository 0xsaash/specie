// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests that NodeContext::SubmitBlock does not let a remote peer force expensive work under cs_main.
// SubmitBlock does costly work per block: an O(chain-height) MMR rebuild, a parent body read and up to
// nCoinbaseMaturity ancestor body reads, all under the global lock. Cheap checks run first:
// proof-of-work and difficulty on the header alone, a duplicate short-circuit, the anti-DoS work gate,
// and signature verification before the body is persisted.
// The tests use deterministic counters (body reads, body writes, staged payloads) instead of timing,
// and also check that a getblock-style framed block submits like the raw form.

#include <node/node_context.hpp>
#include <rpc/node_rpc.hpp>
#include <rpc/request.h>
#include <rpc/server.h>
#include <util/strencodings.h>
#include <univalue.h>
#include <chainstate/block.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/block_submit_outcome.h>
#include <consensus/consensus_constants.h>
#include <tx/transaction.hpp>
#include <uint256.h>
#include <arith_uint256.h>
#include <ledger/payload_root.hpp>
#include <mempool/mempool.hpp>
#include "util/mempool_fixture.hpp"
#include <sync.h>
#include <kernel/cs_main.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <vector>

using namespace specie::tx;
using O = specie::chainstate::BlockSubmitOutcome;
namespace sfs = std::filesystem;

namespace {

bool LoadSigFixture(Word& owner, std::vector<std::vector<uint8_t>>& sigs) {
  std::ifstream f("node/test/fixtures/mempool_keys.bin", std::ios::binary);
  if (!f)
    return false;
  f.read(reinterpret_cast<char*>(owner.data()), 48);
  if (f.gcount() != 48)
    return false;
  for (int i = 0; i < specie::testfix::FIXTURE_NSIGS; ++i) {
    uint8_t lb[4];
    f.read(reinterpret_cast<char*>(lb), 4);
    if (f.gcount() != 4)
      return false;
    const uint32_t len = lb[0] | (lb[1] << 8) | (lb[2] << 16) | (uint32_t(lb[3]) << 24);
    std::vector<uint8_t> s(len);
    f.read(reinterpret_cast<char*>(s.data()), len);
    if ((uint32_t)f.gcount() != len)
      return false;
    sigs.push_back(std::move(s));
  }
  return true;
}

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

void MakePowInvalid(std::vector<uint8_t>& blk) {
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
  h.nBits = 0x03000001;
  const auto ser = h.Serialize();
  std::copy(ser.begin(), ser.end(), blk.begin());
}

void MakeWrongButValidBits(std::vector<uint8_t>& blk) {
  auto p = specie::chainstate::ChainParams::CreateRegTest();
  const arith_uint256 wrong = UintToArith256(p->GetConsensus().powLimit) >> 1;
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
  h.nBits = wrong.GetCompact();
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

struct Fixture {
  sfs::path dir;
  std::unique_ptr<specie::node::NodeContext> node;
  Word owner{};
  std::vector<uint8_t> tmpl;

  explicit Fixture(const char* name) : dir(sfs::temp_directory_path() / name) {
    sfs::remove_all(dir);
    node = specie::node::NodeContext::Create("regtest", dir);
    BOOST_REQUIRE(node->Startup());
    owner[0] = 0x11;
    BOOST_REQUIRE(node->ConnectCoinbaseBlock({{Emission(1), owner}}) && node->Height() == 1);
    BOOST_REQUIRE(node->ConnectCoinbaseBlock({{Emission(2), owner}}) && node->Height() == 2);
    auto b = node->AssembleTemplateBlockBytes(owner);
    BOOST_REQUIRE(b && b->size() > CBlockHeader::HEADER_SIZE);
    tmpl = *b;
  }
  ~Fixture() {
    node.reset();
    sfs::remove_all(dir);
  }
};

}

BOOST_AUTO_TEST_SUITE(submit_block_dos)

BOOST_AUTO_TEST_CASE(bad_pow_block_does_no_body_work) {
  Fixture f("specie-sbdos-badpow");

  std::vector<uint8_t> bad = f.tmpl;
  MakePowInvalid(bad);

  const uint64_t reads_before = f.node->BodyReadCount();
  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(bad) == O::INVALID, "a bad-PoW block is consensus-invalid");
  BOOST_CHECK_MESSAGE(f.node->BodyReadCount() == reads_before,
                      "a bad-PoW block must cause ZERO body reads — the ancestor-body work must sit "
                      "BEHIND the PoW gate, not in front of it");
  BOOST_CHECK_MESSAGE(f.node->Height() == 2, "bad-PoW block did not connect");

  std::vector<uint8_t> good = f.tmpl;
  Grind(good);
  const uint64_t reads_mid = f.node->BodyReadCount();
  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(good) == O::CONNECTED, "the grinded template connects");
  BOOST_CHECK_MESSAGE(f.node->BodyReadCount() > reads_mid,
                      "the VALID path does read bodies — so 'zero reads' above is a real skip, not a "
                      "counter that never moves");
}

BOOST_AUTO_TEST_CASE(wrong_difficulty_block_does_no_body_work) {
  Fixture f("specie-sbdos-wrongbits");

  std::vector<uint8_t> bad = f.tmpl;
  MakeWrongButValidBits(bad);

  const uint64_t reads_before = f.node->BodyReadCount();
  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(bad) == O::INVALID,
                      "a wrong-nBits block is consensus-invalid (bad-diffbits)");
  BOOST_CHECK_MESSAGE(f.node->BodyReadCount() == reads_before,
                      "a wrong-difficulty block must cause ZERO body reads — the ASERT nBits check must "
                      "sit BEFORE the MMR rebuild + ancestor reads, not inside AcceptBlockHeader after them");
  BOOST_CHECK_MESSAGE(f.node->Height() == 2, "wrong-nBits block did not connect");

  std::vector<uint8_t> good = f.tmpl;
  Grind(good);
  const uint64_t reads_mid = f.node->BodyReadCount();
  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(good) == O::CONNECTED, "the correct-nBits template connects");
  BOOST_CHECK_MESSAGE(f.node->BodyReadCount() > reads_mid,
                      "the VALID path does read bodies — so the wrong-nBits 'zero reads' is a real skip");
}

BOOST_AUTO_TEST_CASE(duplicate_block_is_short_circuited) {
  Fixture f("specie-sbdos-dup");

  std::vector<uint8_t> blk = f.tmpl;
  Grind(blk);
  BOOST_REQUIRE(f.node->SubmitBlock(blk) == O::CONNECTED);
  BOOST_REQUIRE(f.node->Height() == 3);

  const uint64_t reads_before = f.node->BodyReadCount();
  const std::size_t pending_before = f.node->PendingPayloadCount();

  for (int i = 0; i < 5; ++i) {
    BOOST_CHECK_MESSAGE(
        f.node->SubmitBlock(blk) == O::ALREADY_HAVE,
        "replaying a held block returns ALREADY_HAVE (valid+present but NOT new) — CONNECTED "
        "here would drive new_block=true and refresh m_last_block_time (payload-root-register variant)");
  }

  BOOST_CHECK_MESSAGE(f.node->BodyReadCount() == reads_before,
                      "replaying a held block must do ZERO body work (no MMR rebuild, no ancestor reads)");
  BOOST_CHECK_MESSAGE(f.node->PendingPayloadCount() == pending_before,
                      "a replayed block must not stage a payload that nothing will ever consume");
  BOOST_CHECK_MESSAGE(f.node->Height() == 3, "replays did not disturb the tip");
}

static std::string HashHexOf(const std::vector<uint8_t>& blk) {
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
  return h.GetHash().ToString();
}

BOOST_AUTO_TEST_CASE(unrequested_low_work_block_is_declined_before_any_body_work) {
  Fixture f("specie-sbdos-lowwork");

  std::vector<uint8_t> blk = f.tmpl;
  Grind(blk);
  const std::string hash = HashHexOf(blk);

  const uint64_t reads_before = f.node->BodyReadCount();

  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(blk, false, false) == O::LOW_WORK,
                      "an unrequested, below-threshold block is declined as LOW_WORK");
  BOOST_CHECK_MESSAGE(f.node->BodyReadCount() == reads_before,
                      "the decline must do ZERO body work — the gate sits ahead of the MMR rebuild and "
                      "ancestor reads, not behind them");
  BOOST_CHECK_MESSAGE(f.node->Height() == 2, "a declined block must not connect");

  {
    specie::tx::BlockBody body;
    int bh = 0;
    BOOST_CHECK_MESSAGE(!f.node->GetBlockBody(hash, body, bh),
                        "the up-to-33.5 MB body must NOT be on disk after a LOW_WORK decline");
  }

  const uint64_t reads_mid = f.node->BodyReadCount();
  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(blk) == O::CONNECTED, "the identical block connects when requested");
  BOOST_CHECK_MESSAGE(f.node->Height() == 3, "and advances the tip");
  BOOST_CHECK_MESSAGE(f.node->BodyReadCount() > reads_mid,
                      "the stored path genuinely does body work — so 'zero reads' above is a real skip");
  {
    specie::tx::BlockBody body;
    int bh = 0;
    BOOST_CHECK_MESSAGE(f.node->GetBlockBody(hash, body, bh), "and the body IS on disk once the block is accepted");
  }
}

BOOST_AUTO_TEST_CASE(a_requested_or_high_work_block_bypasses_the_gate) {
  {
    Fixture f("specie-sbdos-lowwork-forced");
    std::vector<uint8_t> blk = f.tmpl;
    Grind(blk);
    BOOST_CHECK_MESSAGE(f.node->SubmitBlock(blk, false, true) == O::CONNECTED,
                        "a REQUESTED block is stored even when min_pow_checked is false — we asked for it");
    BOOST_CHECK(f.node->Height() == 3);
  }
  {
    Fixture f("specie-sbdos-highwork-unreq");
    std::vector<uint8_t> blk = f.tmpl;
    Grind(blk);
    BOOST_CHECK_MESSAGE(f.node->SubmitBlock(blk, true, false) == O::CONNECTED,
                        "an unrequested but sufficient-work block is stored — the honest new-tip path");
    BOOST_CHECK(f.node->Height() == 3);
  }
}

BOOST_AUTO_TEST_CASE(bad_signature_block_writes_no_body) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-sbdos-badsig";
  sfs::remove_all(dir);
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  BOOST_REQUIRE_MESSAGE(LoadSigFixture(owner, sigs) && (int)sigs.size() == specie::testfix::FIXTURE_NSIGS,
                        "load node/test/fixtures/mempool_keys.bin (run gen_mempool_fixture)");
  specie::testfix::MechanicsTxs m = specie::testfix::BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];

  BOOST_REQUIRE(node->ConnectCoinbaseBlock({{specie::testfix::COIN1_AMOUNT, owner}}) && node->Height() == 1);
  for (int hh = 2; hh <= 1 + 8; ++hh)
    BOOST_REQUIRE(node->ConnectCoinbaseBlock({{Emission((uint64_t)hh), owner}}));
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(node->Mempool().Accept(m.t1) == specie::mempool::AcceptResult::ACCEPTED);
  }

  auto tmpl = node->AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);

  std::vector<uint8_t> body(tmpl->begin() + CBlockHeader::HEADER_SIZE, tmpl->end());
  BlockBody bb;
  BOOST_REQUIRE(DeserializeBlockBody(body, bb));
  BOOST_REQUIRE(!bb.txs.empty() && !bb.txs[0].inputs.empty() && !bb.txs[0].inputs[0].sig.empty());
  auto& sig = bb.txs[0].inputs[0].sig;
  sig[sig.size() / 2] ^= 0xff;
  const auto newbody = SerializeBlockBody(bb);
  const auto pr = specie::ledger::ComputePayloadRoot(bb);
  CBlockHeader h;
  BOOST_REQUIRE(h.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
  std::memcpy(h.payloadRoot.begin(), pr.data(), 32);
  const auto hdr = h.Serialize();
  std::vector<uint8_t> tampered(hdr.begin(), hdr.end());
  tampered.insert(tampered.end(), newbody.begin(), newbody.end());
  Grind(tampered);

  const uint64_t writes_before = node->BodyWriteCount();
  const int h_before = node->Height();
  BOOST_CHECK_MESSAGE(node->SubmitBlock(tampered) == O::INVALID, "a bad-signature block is consensus-invalid");
  BOOST_CHECK_MESSAGE(
      node->BodyWriteCount() == writes_before,
      "authenticate-before-persist: a block that fails the stateless signature check must cause ZERO body "
      "writes — without the gate its body is fsync'd to blk*.dat at receipt and only condemned at connect, "
      "with no reclamation (a permanent disk leak)");
  BOOST_CHECK_MESSAGE(node->Height() == h_before, "the bad-signature block did not connect");

  auto good = *tmpl;
  Grind(good);
  const uint64_t writes_mid = node->BodyWriteCount();
  BOOST_CHECK_MESSAGE(node->SubmitBlock(good) == O::CONNECTED, "the untampered signed-spend template connects");
  BOOST_CHECK_MESSAGE(
      node->BodyWriteCount() > writes_mid,
      "the VALID path DOES write a body — proving 'zero writes' for the bad-sig block is a real skip, not a "
      "counter that never moves");
}

BOOST_AUTO_TEST_CASE(submitblock_enforces_single_canonical_framing_and_rpc_minimal_prefix_only) {
  Fixture f("specie-sbdos-f3-framing");
  std::vector<uint8_t> raw = f.tmpl;
  Grind(raw);

  const size_t H = CBlockHeader::HEADER_SIZE;
  const uint64_t body_len = raw.size() - H;

  // Non-minimal 0xFF 8-byte CompactSize prefix must be rejected by both NodeContext::SubmitBlock
  // and the submitblock RPC handler.
  std::vector<uint8_t> nonminimal(raw.begin(), raw.begin() + H);
  nonminimal.push_back(0xFF);
  for (int i = 0; i < 8; ++i)
    nonminimal.push_back(static_cast<uint8_t>((body_len >> (8 * i)) & 0xff));
  nonminimal.insert(nonminimal.end(), raw.begin() + H, raw.end());
  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(nonminimal) == O::INVALID,
                      "NodeContext::SubmitBlock must reject non-minimal inner CompactSize framing");

  // Minimal getblock-verbosity-0 CompactSize framing is rejected by NodeContext::SubmitBlock
  // (P2P BLOCK carries header || raw_body with no inner prefix) but accepted by RPC submitblock.
  std::vector<uint8_t> cs;
  if (body_len < 0xFD)
    cs = {static_cast<uint8_t>(body_len)};
  else if (body_len <= 0xFFFF)
    cs = {0xFD, static_cast<uint8_t>(body_len & 0xff), static_cast<uint8_t>((body_len >> 8) & 0xff)};
  else {
    cs = {0xFE};
    for (int i = 0; i < 4; ++i)
      cs.push_back(static_cast<uint8_t>((body_len >> (8 * i)) & 0xff));
  }
  std::vector<uint8_t> framed(raw.begin(), raw.begin() + H);
  framed.insert(framed.end(), cs.begin(), cs.end());
  framed.insert(framed.end(), raw.begin() + H, raw.end());

  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(framed) == O::INVALID,
                      "NodeContext::SubmitBlock has one canonical grammar (header || body) with no inner prefix");
  BOOST_CHECK_EQUAL(f.node->Height(), 2);

  CRPCTable table;
  specie::rpc::RegisterNodeRpc(table);
  if (RPCIsInWarmup(nullptr))
    SetRPCWarmupFinished();
  auto rpc_submit = [&](const std::vector<uint8_t>& bytes) -> UniValue {
    JSONRPCRequest req;
    req.context = f.node.get();
    req.strMethod = "submitblock";
    req.params = UniValue(UniValue::VARR);
    req.params.push_back(HexStr(bytes));
    return table.execute(req);
  };
  BOOST_CHECK_MESSAGE(!rpc_submit(nonminimal).isNull(), "RPC submitblock must reject non-minimal 0xFF prefix");
  BOOST_CHECK_EQUAL(f.node->Height(), 2);
  BOOST_CHECK_MESSAGE(rpc_submit(framed).isNull(),
                      "RPC submitblock accepts minimal getblock-verbosity-0 CompactSize framing");
  BOOST_CHECK_EQUAL(f.node->Height(), 3);
}

BOOST_AUTO_TEST_CASE(body_size_cap_is_enforced_at_exactly_the_cap_before_any_other_check) {
  Fixture f("specie-sbdos-bodycap");
  std::vector<uint8_t> blk = f.tmpl;
  Grind(blk);
  BOOST_REQUIRE(f.node->SubmitBlock(blk) == O::CONNECTED);
  BOOST_REQUIRE_EQUAL(f.node->Height(), 3);

  const size_t H = CBlockHeader::HEADER_SIZE;
  const size_t cap = static_cast<size_t>(specie::consensus::MAX_PAYLOAD_BYTES);
  BOOST_REQUIRE_EQUAL(cap, 33488896u);
  BOOST_REQUIRE(blk[H] == 0 || blk[H] == 1);

  const uint64_t reads_before = f.node->BodyReadCount();
  const uint64_t writes_before = f.node->BodyWriteCount();

  // A held block's header with a body of exactly the cap passes the size check and reaches the
  // duplicate short-circuit; one byte more is refused by the size check first.
  std::vector<uint8_t> at_cap = blk;
  at_cap.resize(H + cap, 0);
  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(at_cap) == O::ALREADY_HAVE,
                      "a body of exactly MAX_PAYLOAD_BYTES is within the cap");
  at_cap.push_back(0);
  BOOST_CHECK_MESSAGE(f.node->SubmitBlock(at_cap) == O::INVALID, "a body of MAX_PAYLOAD_BYTES + 1 is over the cap");
  at_cap.clear();
  at_cap.shrink_to_fit();

  // An unknown-parent header with a body over the cap is INVALID, not ORPHAN: the size check runs first.
  std::vector<uint8_t> orphan = f.tmpl;
  for (int i = 0; i < 32; ++i)
    orphan[4 + i] = 0xEE;
  Grind(orphan);
  std::vector<uint8_t> orphan_cap = orphan;
  orphan_cap.resize(H + cap, 0);
  BOOST_CHECK(f.node->SubmitBlock(orphan_cap) == O::ORPHAN);
  orphan_cap.push_back(0);
  BOOST_CHECK(f.node->SubmitBlock(orphan_cap) == O::INVALID);

  BOOST_CHECK_EQUAL(f.node->BodyReadCount(), reads_before);
  BOOST_CHECK_EQUAL(f.node->BodyWriteCount(), writes_before);
  BOOST_CHECK_EQUAL(f.node->Height(), 3);
}

BOOST_AUTO_TEST_CASE(a_header_only_submission_is_invalid_and_a_short_one_too) {
  Fixture f("specie-sbdos-short");
  std::vector<uint8_t> blk = f.tmpl;
  Grind(blk);
  const size_t H = CBlockHeader::HEADER_SIZE;
  BOOST_CHECK(f.node->SubmitBlock(std::vector<uint8_t>(blk.begin(), blk.begin() + H - 1)) == O::INVALID);
  BOOST_CHECK(f.node->SubmitBlock(std::vector<uint8_t>(blk.begin(), blk.begin() + H)) == O::INVALID);
  BOOST_CHECK(f.node->SubmitBlock({}) == O::INVALID);
  BOOST_CHECK_EQUAL(f.node->Height(), 2);
  BOOST_CHECK(f.node->SubmitBlock(blk) == O::CONNECTED);
}

BOOST_AUTO_TEST_SUITE_END()
