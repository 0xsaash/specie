// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the external-miner round trip (getblocktemplate, grind, submitblock) with real Blake3 PoW.
// PoW is enforced on every network including regtest, and the connect path verifies it.
// From one honest template it checks both outcomes: the unground block (nNonce=0) is rejected as
// invalid and the tip stays put, while the same header with a valid nonce connects.
// The two blocks differ only in nNonce, so their ids differ and they are distinct index entries.
// Also covers submit-path rejections (wrong base fee, oversize payload, bad signature, wrong ring
// root) and header-first bodies that condemn the already-indexed header, and lost-race siblings.

#include <consensus/bridge_op_ceiling.hpp>
#include <node/node_context.hpp>
#include <chainstate/block.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/pow.hpp>
#include <tx/transaction.hpp>
#include <chainstate/block_submit_outcome.h>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/body_store.hpp>
#include <chainstate/validation.hpp>
#include <chainstate/chain.h>
#include <ledger/payload_root.hpp>
#include <consensus/consensus_constants.h>
#include <sync.h>
#include <kernel/cs_main.h>
#include <cstring>

#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <filesystem>

namespace sfs = std::filesystem;
using Outcome = specie::chainstate::BlockSubmitOutcome;

namespace {
bool GrindRealPoW(CBlockHeader& hdr, const specie::chainstate::ChainParams& params, uint256& solved) {
  for (uint32_t n = 0; n < 200000; ++n) {
    hdr.nNonce = n;
    if (specie::consensus::CheckProofOfWork(hdr, hdr.nBits, params, specie::crypto::POWVerifyMode::MINING, &solved))
      return true;
  }
  return false;
}
}

BOOST_AUTO_TEST_SUITE(gbt_submit_realpow)

BOOST_AUTO_TEST_CASE(template_grind_submit_connects_under_real_pow) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-gbt-submit-realpow";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
  BOOST_REQUIRE_EQUAL(node.Height(), 0);

  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE_MESSAGE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE, "template assembled");

  {
    auto stamped = *tmpl;
    CBlockHeader bad;
    BOOST_REQUIRE(bad.Deserialize(stamped.data(), CBlockHeader::HEADER_SIZE));
    uint256 out;
    for (uint32_t n = 0;; ++n) {
      bad.nNonce = n;
      if (!specie::consensus::CheckProofOfWork(bad, bad.nBits, *params, specie::crypto::POWVerifyMode::MINING, &out))
        break;
    }
    const auto ser = bad.Serialize();
    std::copy(ser.begin(), ser.end(), stamped.begin());
    const Outcome r = node.SubmitBlock(stamped);
    BOOST_CHECK_MESSAGE(r == Outcome::INVALID,
                        "a no-PoW block must be REJECTED at submitblock when real PoW is enforced");
    BOOST_CHECK_EQUAL(node.Height(), 0);
  }

  auto solved_block = *tmpl;
  {
    CBlockHeader hdr;
    BOOST_REQUIRE(hdr.Deserialize(solved_block.data(), CBlockHeader::HEADER_SIZE));
    BOOST_REQUIRE_MESSAGE(hdr.nNonce == 0, "the assembled template is un-mined (no PoW yet)");
    uint256 solved;
    BOOST_REQUIRE_MESSAGE(GrindRealPoW(hdr, *params, solved), "grind a valid regtest Blake3 PoW nonce");
    const auto ser = hdr.Serialize();
    std::copy(ser.begin(), ser.end(), solved_block.begin());
  }
  const Outcome r = node.SubmitBlock(solved_block);
  BOOST_CHECK_MESSAGE(r == Outcome::CONNECTED,
                      "an honestly-grinded block must CONNECT through the real-PoW submitblock path");
  BOOST_CHECK_EQUAL(node.Height(), 1);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(submitblock_rejects_wrong_base_fee) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-wrong-basefee";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;

  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");

  auto grind = [&](std::vector<uint8_t>& blk) {
    CBlockHeader h;
    BOOST_REQUIRE(h.Deserialize(blk.data(), CBlockHeader::HEADER_SIZE));
    uint256 s;
    BOOST_REQUIRE(GrindRealPoW(h, *params, s));
    const auto ser = h.Serialize();
    std::copy(ser.begin(), ser.end(), blk.begin());
  };

  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl);
  auto bad = *tmpl;
  bad[specie::consensus::OFF_BASE_FEE] ^= 0x01;
  grind(bad);
  BOOST_CHECK_MESSAGE(node.SubmitBlock(bad) == Outcome::INVALID,
                      "a well-proved block with the wrong baseFee must be rejected (rule:basefee)");
  BOOST_CHECK_EQUAL(node.Height(), 0);

  auto good = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(good);
  grind(*good);
  BOOST_CHECK(node.SubmitBlock(*good) == Outcome::CONNECTED);
  BOOST_CHECK_EQUAL(node.Height(), 1);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(submitblock_rejects_oversize_payload) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-oversize-payload";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
  BOOST_REQUIRE_EQUAL(node.Height(), 0);

  std::vector<uint8_t> oversize(CBlockHeader::HEADER_SIZE + specie::consensus::MAX_PAYLOAD_BYTES + 1, 0);
  BOOST_CHECK_MESSAGE(node.SubmitBlock(oversize) == Outcome::INVALID,
                      "a block whose payload exceeds MAX_PAYLOAD must be rejected (consensus cap)");
  BOOST_CHECK_EQUAL(node.Height(), 0);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(payload_size_cap_runs_before_the_known_block_lookup) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-payload-cap-edge";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");

  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
  uint256 solved;
  BOOST_REQUIRE(GrindRealPoW(hdr, *params, solved));
  const auto hs = hdr.Serialize();
  std::copy(hs.begin(), hs.end(), tmpl->begin());
  BOOST_REQUIRE(node.SubmitBlock(*tmpl) == Outcome::CONNECTED);
  BOOST_REQUIRE_EQUAL(node.Height(), 1);

  std::vector<uint8_t> at_cap(hs.begin(), hs.end());
  at_cap.resize(CBlockHeader::HEADER_SIZE + specie::consensus::MAX_PAYLOAD_BYTES, 0);
  BOOST_CHECK_MESSAGE(node.SubmitBlock(at_cap) == Outcome::ALREADY_HAVE,
                      "a payload of exactly MAX_PAYLOAD passes the size cap and reaches the known-block lookup");

  at_cap.push_back(0);
  BOOST_CHECK_MESSAGE(node.SubmitBlock(at_cap) == Outcome::INVALID,
                      "one byte over MAX_PAYLOAD is refused by the size cap before any lookup");
  BOOST_CHECK_EQUAL(node.Height(), 1);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(header_first_then_over_capacity_body_condemns_the_indexed_header) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-headerfirst-capacity";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
  BOOST_REQUIRE_EQUAL(node.Height(), 0);

  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({0, owner});
  for (int i = 0; i < 4096; ++i) {
    specie::tx::SpecieTransaction tx;
    tx.outputs.push_back({0, owner, {}});
    tx.outputs.push_back({0, owner, {}});
    bb.txs.push_back(std::move(tx));
  }
  const auto body = specie::tx::SerializeBlockBody(bb);

  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
  const auto pr = specie::ledger::ComputePayloadRoot(bb);
  std::memcpy(hdr.payloadRoot.begin(), pr.data(), 32);
  const uint256 self = hdr.GetHash();

  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    ::CBlockIndex* pi = node.Chainstate().AcceptBlockHeader(hdr, st);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the header is accepted + indexed (headers-first)");
    BOOST_REQUIRE_MESSAGE(!(pi->nStatus & BLOCK_FAILED_VALID), "only the header is in — not condemned yet");
  }

  const auto hs = hdr.Serialize();
  std::vector<uint8_t> block_bytes(hs.begin(), hs.end());
  block_bytes.insert(block_bytes.end(), body.begin(), body.end());
  BOOST_CHECK_MESSAGE(node.SubmitBlock(block_bytes) == Outcome::INVALID,
                      "an over-capacity body is rejected at the capacity gate");
  BOOST_CHECK_EQUAL(node.Height(), 0);

  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node.Chainstate().LookupBlockIndex(self);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the indexed header is still present");
    BOOST_CHECK_MESSAGE(
        (pi->nStatus & BLOCK_FAILED_VALID) != 0,
        "the previously-indexed header is marked BLOCK_FAILED_VALID by the header-first structural reject — "
        "MarkHeaderFailedOnStructuralReject's non-no-op branch");
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(header_first_wrong_payloadroot_body_does_not_condemn_the_header) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-headerfirst-payloadroot";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
  BOOST_REQUIRE_EQUAL(node.Height(), 0);
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({0, owner});
  for (int i = 0; i < 4096; ++i) {
    specie::tx::SpecieTransaction tx;
    tx.outputs.push_back({0, owner, {}});
    tx.outputs.push_back({0, owner, {}});
    bb.txs.push_back(std::move(tx));
  }
  const auto garbage_body = specie::tx::SerializeBlockBody(bb);

  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
  BOOST_REQUIRE_MESSAGE(std::memcmp(specie::ledger::ComputePayloadRoot(bb).data(), hdr.payloadRoot.begin(), 32) != 0,
                        "the garbage body's payloadRoot must differ from the header's (else the test is vacuous)");
  const uint256 self = hdr.GetHash();

  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    ::CBlockIndex* pi = node.Chainstate().AcceptBlockHeader(hdr, st);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the header is accepted + indexed (headers-first)");
    BOOST_REQUIRE_MESSAGE(!(pi->nStatus & BLOCK_FAILED_VALID), "only the header is in — not condemned yet");
  }

  const auto hs = hdr.Serialize();
  std::vector<uint8_t> bad_block(hs.begin(), hs.end());
  bad_block.insert(bad_block.end(), garbage_body.begin(), garbage_body.end());
  BOOST_CHECK_MESSAGE(node.SubmitBlock(bad_block) == Outcome::INVALID,
                      "a body whose payloadRoot does not match the header is rejected");
  BOOST_CHECK_EQUAL(node.Height(), 0);

  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node.Chainstate().LookupBlockIndex(self);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the indexed header is still present");
    BOOST_CHECK_MESSAGE(
        !(pi->nStatus & BLOCK_FAILED_VALID),
        "a wrong-payloadRoot body must NOT condemn the header — it is rejected non-condemning, before the "
        "capacity/ceiling/execRoot gates, so a garbage body cannot kill a valid header-first-indexed header");
  }

  BOOST_CHECK_MESSAGE(node.SubmitBlock(*tmpl) == Outcome::CONNECTED,
                      "the same header still accepts its real body and connects (height 1) — it was never condemned");
  BOOST_CHECK_EQUAL(node.Height(), 1);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(header_first_then_over_ceiling_body_condemns_the_indexed_header) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-headerfirst-ceiling";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
  BOOST_REQUIRE_EQUAL(node.Height(), 0);
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({0, owner});
  const size_t over_k = static_cast<size_t>(specie::consensus::MAX_BRIDGE_PROOFS) + 1;
  for (size_t i = 0; i < over_k; ++i) {
    specie::tx::SpecieTransaction tx;
    tx.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    tx.inputs.push_back({0, owner, {}, {}});
    tx.outputs.push_back({0, owner, {}});
    bb.txs.push_back(std::move(tx));
  }
  BOOST_REQUIRE_MESSAGE(!specie::consensus::BridgeOpsWithinCeiling(bb), "K+1 locks are over the bridge-op ceiling");
  {
    auto at_k = bb;
    at_k.txs.pop_back();
    BOOST_REQUIRE_MESSAGE(specie::consensus::BridgeOpsWithinCeiling(at_k), "K locks are not (control)");
  }
  const auto body = specie::tx::SerializeBlockBody(bb);

  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
  const auto pr = specie::ledger::ComputePayloadRoot(bb);
  std::memcpy(hdr.payloadRoot.begin(), pr.data(), 32);
  const uint256 self = hdr.GetHash();

  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    ::CBlockIndex* pi = node.Chainstate().AcceptBlockHeader(hdr, st);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the header is accepted + indexed (headers-first)");
    BOOST_REQUIRE_MESSAGE(!(pi->nStatus & BLOCK_FAILED_VALID), "only the header is in — not condemned yet");
  }

  const auto hs = hdr.Serialize();
  std::vector<uint8_t> block_bytes(hs.begin(), hs.end());
  block_bytes.insert(block_bytes.end(), body.begin(), body.end());
  BOOST_CHECK_MESSAGE(node.SubmitBlock(block_bytes) == Outcome::INVALID,
                      "a body with K+1 bridge ops is rejected at the bridge-op ceiling gate");
  BOOST_CHECK_EQUAL(node.Height(), 0);

  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node.Chainstate().LookupBlockIndex(self);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the indexed header is still present");
    BOOST_CHECK_MESSAGE(
        (pi->nStatus & BLOCK_FAILED_VALID) != 0,
        "the previously-indexed header is condemned by the ceiling gate's header-first structural reject");
  }

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(header_first_bad_signature_body_condemns_the_header_and_re_push_is_cached_invalid) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-headerfirst-badsig";
  sfs::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({0, owner});
  specie::tx::SpecieTransaction tx;
  tx.inputs.push_back({50'000'000, owner, {}, std::vector<uint8_t>(7192, 0xAB)});
  tx.outputs.push_back({0, owner, {}});
  bb.txs.push_back(std::move(tx));
  const auto body = specie::tx::SerializeBlockBody(bb);

  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
  const auto pr = specie::ledger::ComputePayloadRoot(bb);
  std::memcpy(hdr.payloadRoot.begin(), pr.data(), 32);
  const uint256 self = hdr.GetHash();

  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    ::CBlockIndex* pi = node.Chainstate().AcceptBlockHeader(hdr, st);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "header accepted + indexed");
    BOOST_REQUIRE_MESSAGE(!(pi->nStatus & BLOCK_FAILED_VALID), "not condemned yet");
  }

  const auto hs = hdr.Serialize();
  std::vector<uint8_t> block_bytes(hs.begin(), hs.end());
  block_bytes.insert(block_bytes.end(), body.begin(), body.end());

  BOOST_CHECK_MESSAGE(node.SubmitBlock(block_bytes) == Outcome::INVALID, "bad-sig body is rejected");
  BOOST_CHECK_EQUAL(node.Height(), 0);
  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node.Chainstate().LookupBlockIndex(self);
    BOOST_REQUIRE(pi != nullptr);
    BOOST_CHECK_MESSAGE((pi->nStatus & BLOCK_FAILED_VALID) != 0,
                        "the sig reject condemned the header-first-indexed header (BLOCK_FAILED_VALID)");
  }

  BOOST_CHECK_MESSAGE(
      node.SubmitBlock(block_bytes) == Outcome::CACHED_INVALID,
      "a re-push of the condemned block is CACHED_INVALID (cheap) — the retry-DoS is closed, not re-verified");

  sfs::remove_all(dir);
}

static void HeaderFirstCondemnReSubmit(const char* dirname, size_t flip_off, const char* what) {
  const sfs::path dir = sfs::temp_directory_path() / dirname;
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE_MESSAGE(node.Startup(), "Startup() on fresh datadir");
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }

  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  auto bad = *tmpl;
  bad[flip_off] ^= 0x01;

  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(bad.data(), CBlockHeader::HEADER_SIZE));
  const uint256 self = hdr.GetHash();

  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    ::CBlockIndex* pi = node.Chainstate().AcceptBlockHeader(hdr, st);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, what << ": header accepted + indexed (not gated at header-accept)");
    BOOST_REQUIRE_MESSAGE(!(pi->nStatus & BLOCK_FAILED_VALID), "not condemned yet");
  }

  BOOST_CHECK_MESSAGE(node.SubmitBlock(bad) == Outcome::INVALID, what << ": tampered body is rejected");
  BOOST_CHECK_EQUAL(node.Height(), 0);
  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = node.Chainstate().LookupBlockIndex(self);
    BOOST_REQUIRE(pi != nullptr);
    BOOST_CHECK_MESSAGE((pi->nStatus & BLOCK_FAILED_VALID) != 0,
                        what << ": the reject condemned the header-first-indexed header (BLOCK_FAILED_VALID)");
  }

  BOOST_CHECK_MESSAGE(node.SubmitBlock(bad) == Outcome::CACHED_INVALID,
                      what << ": a re-push of the condemned block is CACHED_INVALID (cheap), not re-verified");

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(header_first_wrong_base_fee_body_condemns_the_header_and_re_push_is_cached_invalid) {
  HeaderFirstCondemnReSubmit("specie-headerfirst-basefee", specie::consensus::OFF_BASE_FEE, "baseFee");
}

BOOST_AUTO_TEST_CASE(header_first_wrong_v9_ring_root_body_condemns_the_header_and_re_push_is_cached_invalid) {
  HeaderFirstCondemnReSubmit("specie-headerfirst-v9ring", specie::consensus::OFF_RING_ROOT, "v9/ringRoot");
}
BOOST_AUTO_TEST_CASE(getblocktemplate_populates_every_committed_field) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-gbt-fields";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.ConnectCoinbaseBlock({{specie::tx::Emission(1), owner}}));

  auto t = node.GetBlockTemplate(owner);
  BOOST_REQUIRE(t.has_value());
  auto set = [](const std::string& s) { return !s.empty() && s.size() % 2 == 0; };
  BOOST_CHECK_MESSAGE(set(t->prev_hash_hex), "prev_hash_hex set");
  BOOST_CHECK_MESSAGE(set(t->stateroot_hex), "stateroot_hex (R') set");
  BOOST_CHECK_MESSAGE(set(t->payloadroot_hex), "payloadroot_hex set");
  BOOST_CHECK_MESSAGE(set(t->ringroot_hex), "ringroot_hex (Q') set");
  BOOST_CHECK_MESSAGE(set(t->executionroot_hex), "executionroot_hex set");
  BOOST_CHECK_MESSAGE(set(t->bridgeroot_hex), "bridgeroot_hex set (the field whose omission was a live bug)");
  BOOST_CHECK_MESSAGE(t->height == 2, "height = tip+1");
  BOOST_CHECK_MESSAGE(t->bits != 0, "nBits set");
  BOOST_CHECK_MESSAGE(t->coinbase_value > 0, "coinbase_value = emission+fees set");
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(submitblock_lost_race_sibling_is_connected_not_rejected) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-lost-race";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }

  specie::tx::Word o1{};
  o1[0] = 1;
  specie::tx::Word o2{};
  o2[0] = 1;
  o2[4] = 9;
  auto s1 = node.AssembleTemplateBlockBytes(o1);
  auto s2 = node.AssembleTemplateBlockBytes(o2);
  BOOST_REQUIRE(s1 && s2 && *s1 != *s2);

  BOOST_REQUIRE_MESSAGE(node.SubmitBlock(*s1) == Outcome::CONNECTED, "the first sibling wins and becomes the tip");
  const uint256 tip1 = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());

  const Outcome r = node.SubmitBlock(*s2);
  BOOST_CHECK_MESSAGE(r == Outcome::CONNECTED,
                      "a valid lost-race sibling is CONNECTED (valid, no peer punish), not INVALID; got "
                          << static_cast<int>(r));
  const uint256 tip2 = WITH_LOCK(::cs_main, return node.Chainstate().GetTip()->GetBlockHash());
  BOOST_CHECK_MESSAGE(tip2 == tip1, "the tip did NOT move to the lost-race sibling");
  sfs::remove_all(dir);
}
BOOST_AUTO_TEST_CASE(a_counted_bodyless_block_is_dropped_by_selection_never_condemned) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-bodyless-tripwire";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }

  specie::tx::Word o1{};
  o1[0] = 1;
  specie::tx::Word o2{};
  o2[0] = 1;
  o2[4] = 9;
  auto sb = node.AssembleTemplateBlockBytes(o1);
  auto gb = node.AssembleTemplateBlockBytes(o2);
  BOOST_REQUIRE(sb && gb && *sb != *gb);
  CBlockHeader bh;
  BOOST_REQUIRE(bh.Deserialize(sb->data(), CBlockHeader::HEADER_SIZE));
  const uint256 self = bh.GetHash();

  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    ::CBlockIndex* pi = node.Chainstate().AcceptBlockHeader(bh, st);
    BOOST_REQUIRE(pi != nullptr);
    node.Chainstate().ReceivedBlockTransactions(pi, 1);
    node.Chainstate().AddTipCandidate(pi);
  }
  BOOST_REQUIRE_EQUAL(node.Height(), 0);

  BOOST_REQUIRE_EQUAL(static_cast<int>(node.SubmitBlock(*gb)), static_cast<int>(Outcome::CONNECTED));
  BOOST_REQUIRE_EQUAL(node.Height(), 1);

  CBlockHeader gh;
  BOOST_REQUIRE(gh.Deserialize(gb->data(), CBlockHeader::HEADER_SIZE));
  {
    LOCK(::cs_main);
    BOOST_REQUIRE_MESSAGE(node.Chainstate().GetTip() && node.Chainstate().GetTip()->GetBlockHash() == gh.GetHash(),
                          "the healthy sibling is the tip — the bodyless block never displaced it");
    const ::CBlockIndex* pi = node.Chainstate().LookupBlockIndex(self);
    BOOST_REQUIRE_MESSAGE(pi != nullptr, "the bodyless block is indexed (it was received)");
    BOOST_REQUIRE_MESSAGE(pi->HaveNumChainTxs() && !(pi->nStatus & BLOCK_HAVE_DATA),
                          "precondition (non-vacuous): the block is COUNTED (nTx) but genuinely BODYLESS");
    BOOST_CHECK_MESSAGE(!(pi->nStatus & BLOCK_FAILED_VALID),
                        "a counted-bodyless block must NEVER be connected as an empty body and durably condemned");
  }

  // A disk-write failure during SubmitBlock leaves the block uncounted and bodyless without
  // condemning it, latches a fatal error, and refuses subsequent submissions on the halted node.
  const sfs::path io_dir = sfs::temp_directory_path() / "specie-bodyless-tripwire-iofail";
  sfs::remove_all(io_dir);
  specie::node::NodeContext io_node(*params, io_dir);
  BOOST_REQUIRE(io_node.Startup());
  {
    LOCK(::cs_main);
    io_node.Chainstate().TestSetSkipPoWChecks(true);
  }
  io_node.Bodies().TestSetFailWrites(true);
  BOOST_REQUIRE_EQUAL(static_cast<int>(io_node.SubmitBlock(*sb)), static_cast<int>(Outcome::SYSTEM_ERROR));
  io_node.Bodies().TestSetFailWrites(false);
  BOOST_CHECK(io_node.HadFatalError());
  BOOST_CHECK_EQUAL(io_node.Height(), 0);
  BOOST_CHECK_EQUAL(static_cast<int>(io_node.SubmitBlock(*gb)), static_cast<int>(Outcome::SYSTEM_ERROR));
  BOOST_CHECK_EQUAL(io_node.Height(), 0);
  {
    LOCK(::cs_main);
    const ::CBlockIndex* pi = io_node.Chainstate().LookupBlockIndex(self);
    BOOST_REQUIRE(pi != nullptr);
    BOOST_CHECK(!pi->HaveNumChainTxs() && !(pi->nStatus & BLOCK_HAVE_DATA));
    BOOST_CHECK(!(pi->nStatus & BLOCK_FAILED_VALID));
  }

  sfs::remove_all(io_dir);
  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(unannounced_bad_sig_block_is_cached_and_not_reverified) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-unannounced-badsig-cache";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }

  specie::tx::BlockBody bb;
  bb.coinbase.push_back({0, owner});
  specie::tx::SpecieTransaction tx;
  tx.inputs.push_back({50'000'000, owner, {}, std::vector<uint8_t>(7192, 0xAB)});
  tx.outputs.push_back({0, owner, {}});
  bb.txs.push_back(std::move(tx));
  const auto body = specie::tx::SerializeBlockBody(bb);

  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
  const auto pr = specie::ledger::ComputePayloadRoot(bb);
  std::memcpy(hdr.payloadRoot.begin(), pr.data(), 32);
  const uint256 self = hdr.GetHash();

  const auto hs = hdr.Serialize();
  std::vector<uint8_t> block_bytes(hs.begin(), hs.end());
  block_bytes.insert(block_bytes.end(), body.begin(), body.end());

  // Submit directly without pre-announcing the header via AcceptBlockHeader.
  BOOST_CHECK_EQUAL(node.SubmitSigVerifyCount(), 0u);
  BOOST_CHECK(node.SubmitBlock(block_bytes) == Outcome::INVALID);
  BOOST_CHECK_EQUAL(node.SubmitSigVerifyCount(), 1u);
  BOOST_CHECK_EQUAL(node.Height(), 0);
  {
    LOCK(::cs_main);
    BOOST_CHECK(node.Chainstate().LookupBlockIndex(self) == nullptr);
    BOOST_CHECK(node.Chainstate().IsPreIndexRejected(self));
    BOOST_CHECK_EQUAL(node.Chainstate().DebugPreIndexRejectCount(), 1u);
  }

  // Resubmission hits the pre-index reject cache without re-running signature verification.
  BOOST_CHECK(node.SubmitBlock(block_bytes) == Outcome::CACHED_INVALID);
  BOOST_CHECK_EQUAL(node.SubmitSigVerifyCount(), 1u);

  // Header-only re-announcement of the same hash is also rejected as cached-invalid.
  {
    LOCK(::cs_main);
    specie::validation::ValidationState st;
    BOOST_CHECK(node.Chainstate().AcceptBlockHeader(hdr, st) == nullptr);
    BOOST_CHECK(st.GetRejectClass() == specie::validation::ValidationState::RejectClass::CACHED_INVALID);
    // ReconsiderBlock clears the unindexed reject entry while still returning false for unindexed.
    BOOST_CHECK(!node.Chainstate().ReconsiderBlock(self));
    BOOST_CHECK(!node.Chainstate().IsPreIndexRejected(self));
    BOOST_CHECK_EQUAL(node.Chainstate().DebugPreIndexRejectCount(), 0u);
  }

  // After clearing, a fresh submission verifies once again and re-populates the cache.
  BOOST_CHECK(node.SubmitBlock(block_bytes) == Outcome::INVALID);
  BOOST_CHECK_EQUAL(node.SubmitSigVerifyCount(), 2u);
  BOOST_CHECK(node.SubmitBlock(block_bytes) == Outcome::CACHED_INVALID);
  BOOST_CHECK_EQUAL(node.SubmitSigVerifyCount(), 2u);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(payload_root_mismatch_does_not_poison_preindex_reject_cache) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-payload-mismatch-no-poison";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::tx::Word owner{};
  owner[0] = 1;
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  {
    LOCK(::cs_main);
    node.Chainstate().TestSetSkipPoWChecks(true);
  }

  auto tmpl = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(tmpl && tmpl->size() > CBlockHeader::HEADER_SIZE);
  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(tmpl->data(), CBlockHeader::HEADER_SIZE));
  const uint256 self = hdr.GetHash();

  // Pair the valid header with a different valid-syntax body whose payloadRoot mismatches.
  specie::tx::BlockBody wrong_bb;
  specie::tx::Word other_owner = owner;
  other_owner[0] = 2;
  wrong_bb.coinbase.push_back({specie::tx::Emission(1), other_owner});
  const auto wrong_body = specie::tx::SerializeBlockBody(wrong_bb);
  std::vector<uint8_t> poisoned(tmpl->begin(), tmpl->begin() + CBlockHeader::HEADER_SIZE);
  poisoned.insert(poisoned.end(), wrong_body.begin(), wrong_body.end());

  BOOST_CHECK(node.SubmitBlock(poisoned) == Outcome::INVALID);
  BOOST_CHECK_EQUAL(node.SubmitSigVerifyCount(), 0u);
  {
    LOCK(::cs_main);
    BOOST_CHECK(!node.Chainstate().IsPreIndexRejected(self));
    BOOST_CHECK_EQUAL(node.Chainstate().DebugPreIndexRejectCount(), 0u);
  }

  // Submitting the genuine block with the same header still connects cleanly.
  BOOST_CHECK(node.SubmitBlock(*tmpl) == Outcome::CONNECTED);
  BOOST_CHECK_EQUAL(node.Height(), 1);

  sfs::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(preindex_reject_cache_evicts_fifo_at_cap) {
  const sfs::path dir = sfs::temp_directory_path() / "specie-preindex-reject-cap";
  sfs::remove_all(dir);
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());

  const size_t cap = specie::chainstate::ChainstateManager::kMaxPreIndexRejects;
  const size_t extra = 8;
  auto make_hash = [](size_t i) {
    uint256 h;
    std::memset(h.data(), 0, 32);
    const uint64_t v = static_cast<uint64_t>(i + 1);
    std::memcpy(h.data(), &v, sizeof(v));
    return h;
  };

  {
    LOCK(::cs_main);
    for (size_t i = 0; i < cap + extra; ++i) {
      BOOST_REQUIRE(node.Chainstate().MarkHeaderFailedOnStructuralReject(make_hash(i)));
    }
    BOOST_CHECK_EQUAL(node.Chainstate().DebugPreIndexRejectCount(), cap);
    for (size_t i = 0; i < extra; ++i)
      BOOST_CHECK(!node.Chainstate().IsPreIndexRejected(make_hash(i)));
    for (size_t i = extra; i < cap + extra; ++i)
      BOOST_CHECK(node.Chainstate().IsPreIndexRejected(make_hash(i)));
  }

  sfs::remove_all(dir);
}
BOOST_AUTO_TEST_SUITE_END()
