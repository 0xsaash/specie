// Copyright (c) 2026 The Specie developers
// End-to-end tests of the bridge-release RPC and miner packing.
// getbridgeeligibility reports chain, tip, height eligibility (false at genesis,
// true after AGG_LAG), registration, vk_commit, burn_contract, anchor, balance,
// fee bps, and nullifier spent flags. getbridgeregistration reports tip and reserve.
// verifyreleasebatch is a read-only dry-run: it returns the items breakdown
// and leaves the release pool empty. sendreleasebatch admits a batch, is
// idempotent on resubmit, and fires the relay callback.
// A miner packs at most four batches per block, highest total_fee first, with
// coinbase equal to emission plus those fees; the fifth waits for the next block.
// At K, the packer skips a batch that would pass the bridge-op ceiling (pooled locks
// included) or the chain's remaining reserve, and keeps packing the batches after it.
// getbridgemembership reports op-4 leaves; invalidating the block re-admits batches.

#include <chainstate/chainparams.hpp>
#include <chainstate/pow.hpp>
#include <chainstate/wallet_abi.h>
#include <consensus/consensus_constants.h>
#include <consensus/fold/mock_release.hpp>
#include <kernel/cs_main.h>
#include <ledger/ledger_abi.h>
#include <node/node_context.hpp>
#include <rpc/node_rpc.hpp>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <sync.h>
#include <tx/release_batch.hpp>
#include <tx/transaction.hpp>
#include <util/strencodings.h>

#include <boost/test/unit_test.hpp>

#include <atomic>
#include <chrono>
#include <filesystem>
#include <memory>
#include <string>
#include <thread>
#include <vector>

namespace sfs = std::filesystem;
using specie::consensus::fold::MockReleaseVerifier;
using specie::node::NodeContext;
using specie::tx::BlockBody;
using specie::tx::ReleaseBatch;
using specie::tx::SpecieTransaction;
using specie::tx::TxInput;
using specie::tx::UnplacedBurnRecord;
using specie::tx::Word;

namespace {

Word W(uint8_t seed, uint8_t salt = 0) {
  Word w{};
  for (int i = 0; i < 12; ++i) {
    w[i * 4] = static_cast<uint8_t>((seed + i) & 0x7Fu);
    w[i * 4 + 1] = static_cast<uint8_t>(salt & 0x7Fu);
  }
  return w;
}

std::string HexWord(const Word& w) {
  return HexStr(std::span<const uint8_t>{w.data(), w.size()});
}

SpecieTransaction::RegParams MakeRegParams(uint8_t seed) {
  SpecieTransaction::RegParams p{};
  p.burn_contract = W(static_cast<uint8_t>(0x10 + seed));
  p.anchor_genesis = W(static_cast<uint8_t>(0x20 + seed));
  p.recovery_rule = W(static_cast<uint8_t>(0x30 + seed));
  p.release_vk_commit = W(static_cast<uint8_t>(0x40 + seed));
  p.envelope_version = 1;
  p.staleness_window = 12;
  return p;
}

ReleaseBatch MakeBatch(const SpecieTransaction::RegParams& p,
                       const std::vector<std::pair<uint64_t, Word>>& items,
                       uint8_t proof_tag) {
  const Word cid = specie::tx::RegParamsChainId(p);
  ReleaseBatch b;
  for (size_t i = 0; i < items.size(); ++i) {
    b.records.push_back(UnplacedBurnRecord{
        cid,
        items[i].first,
        W(static_cast<uint8_t>(0x60 + i), proof_tag),
        items[i].second,
    });
  }
  b.witness.b_cnt = static_cast<uint32_t>(b.records.size());
  b.witness.proof = std::vector<uint8_t>(128, proof_tag);
  b.witness.vk = std::vector<uint8_t>(64, 0xCC);
  b.witness.params[specie::tx::pw::BURN_CONTRACT] = p.burn_contract;
  b.witness.params[specie::tx::pw::ANCHOR_GENESIS] = p.anchor_genesis;
  b.witness.params[specie::tx::pw::RECOVERY_RULE] = p.recovery_rule;
  b.witness.params[specie::tx::pw::RELEASE_VK_COMMIT] = p.release_vk_commit;
  Word cfg{};
  cfg[0] = static_cast<uint8_t>(p.envelope_version & 0xFFu);
  cfg[1] = static_cast<uint8_t>((p.envelope_version >> 8) & 0xFFu);
  cfg[2] = static_cast<uint8_t>((p.envelope_version >> 16) & 0xFFu);
  cfg[3] = static_cast<uint8_t>((p.envelope_version >> 24) & 0xFFu);
  cfg[4] = static_cast<uint8_t>(p.staleness_window & 0xFFu);
  cfg[5] = static_cast<uint8_t>((p.staleness_window >> 8) & 0xFFu);
  b.witness.params[specie::tx::pw::CFG] = cfg;
  return b;
}

struct RpcHarness {
  sfs::path dir;
  std::unique_ptr<specie::chainstate::ChainParams> params;
  std::unique_ptr<NodeContext> node;
  std::unique_ptr<MockReleaseVerifier> verifier;
  CRPCTable table;
  std::array<uint8_t, 48> seed{};
  Word owner{};

  explicit RpcHarness(const char* tag) {
    dir = sfs::temp_directory_path() / ("specie_release_relay_rpc_" + std::string(tag) + "_" +
                                        std::to_string(std::chrono::steady_clock::now().time_since_epoch().count()));
    sfs::create_directories(dir);
    for (size_t i = 0; i < seed.size(); ++i)
      seed[i] = static_cast<uint8_t>(0x31 + i);
    BOOST_REQUIRE_EQUAL(specie_sig_keygen(seed.data(), owner.data()), 1);

    params = specie::chainstate::ChainParams::CreateRegTest();
    node = std::make_unique<NodeContext>(*params, dir);
    verifier = std::make_unique<MockReleaseVerifier>();
    verifier->code = 0;
    node->SetReleaseVerifier(verifier.get());
    node->SetMiningOwner(owner);
    BOOST_REQUIRE(node->Startup());
    specie::rpc::RegisterNodeRpc(table);
    if (RPCIsInWarmup(nullptr))
      SetRPCWarmupFinished();
  }

  ~RpcHarness() {
    node.reset();
    std::error_code ec;
    sfs::remove_all(dir, ec);
  }

  bool SignTx(SpecieTransaction& tx) const {
    Word dig{};
    if (!specie::tx::Txid(tx, 3u, 0u, dig))
      return false;
    size_t n = 0;
    specie_sig_sign(seed.data(), dig.data(), nullptr, &n);
    std::vector<uint8_t> sig(n);
    if (specie_sig_sign(seed.data(), dig.data(), sig.data(), &n) != 1)
      return false;
    sig.resize(n);
    tx.inputs[0].sig = std::move(sig);
    return true;
  }

  TxInput CoinbaseInput(int h) const {
    TxInput in{};
    in.amount = specie::tx::Emission(static_cast<uint64_t>(h));
    in.owner = owner;
    in.salt = specie::tx::CoinbaseSalt(static_cast<uint64_t>(h), 0);
    return in;
  }

  SpecieTransaction BuildRegister(int cb_h, const SpecieTransaction::RegParams& p, uint8_t salt_tag) const {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_REGISTER;
    t.expiry_height = 1'000'000;
    t.inputs.push_back(CoinbaseInput(cb_h));
    t.fee_max = t.inputs[0].amount / 2;
    t.outputs.push_back({0, W(0x40), W(salt_tag)});
    t.reg_params = p;
    BOOST_REQUIRE(SignTx(t));
    return t;
  }

  SpecieTransaction BuildLock(int cb_h, const Word& cid, uint64_t a_lock, uint8_t salt_tag) const {
    SpecieTransaction t;
    t.version = specie::consensus::TX_VERSION_BRIDGE_LOCK;
    t.expiry_height = 1'000'000;
    t.inputs.push_back(CoinbaseInput(cb_h));
    t.fee_max = t.inputs[0].amount / 2;
    t.outputs.push_back({0, W(0x50), W(salt_tag)});
    t.a_lock = a_lock;
    t.chain_id = cid;
    t.mint_selector = 6;
    t.dest = W(0x60);
    t.nonce = W(static_cast<uint8_t>(salt_tag + 0x20));
    BOOST_REQUIRE(SignTx(t));
    return t;
  }

  UniValue Call(const std::string& method, UniValue arr = UniValue(UniValue::VARR)) {
    JSONRPCRequest req;
    req.strMethod = method;
    req.params = std::move(arr);
    req.context = node.get();
    try {
      return table.execute(req);
    } catch (const UniValue& err) {
      BOOST_FAIL("RPC " + method + " threw: " + err.write());
      return UniValue();
    }
  }

  // Calls a method that must fail and returns the JSON-RPC error object.
  UniValue CallErr(const std::string& method, UniValue arr) {
    JSONRPCRequest req;
    req.strMethod = method;
    req.params = std::move(arr);
    req.context = node.get();
    try {
      const UniValue ok = table.execute(req);
      BOOST_FAIL("RPC " + method + " succeeded but must fail: " + ok.write());
    } catch (const UniValue& err) {
      return err;
    }
    return UniValue();
  }
};

}

BOOST_AUTO_TEST_SUITE(release_relay_rpc_tests)

BOOST_AUTO_TEST_CASE(rpc_eligibility_verify_send_greedy_m4_and_reorg_readmit, *boost::unit_test::label("slow")) {
  RpcHarness h("e2e");
  const auto p = MakeRegParams(1);
  const Word cid = specie::tx::RegParamsChainId(p);

  {
    UniValue args(UniValue::VARR);
    args.push_back(HexWord(cid));
    const UniValue el = h.Call("getbridgeeligibility", std::move(args));
    BOOST_CHECK_EQUAL(el["chain"].get_str(), "regtest");
    BOOST_CHECK_EQUAL(el["tip_height"].getInt<int64_t>(), 0);
    BOOST_CHECK_EQUAL(el["finality_floor"].getInt<int64_t>(), 0);
    BOOST_CHECK_EQUAL(el["next_height"].getInt<uint64_t>(), 1u);
    BOOST_CHECK(!el["release_height_eligible"].get_bool());
    BOOST_CHECK(!el["registered"].get_bool());
    BOOST_CHECK_EQUAL(el["release_fee_bps"].getInt<uint64_t>(), specie_release_fee_bps(1));
  }

  for (int i = 0; i < 12; ++i) {
    std::string hh;
    BOOST_REQUIRE(h.node->GenerateBlock(h.owner, {}, hh) == NodeContext::MintOutcome::Connected);
  }

  {
    LOCK(::cs_main);
    BOOST_REQUIRE(h.node->Mempool().Accept(h.BuildRegister(1, p, 0x81)) == specie::mempool::AcceptResult::ACCEPTED);
    BOOST_REQUIRE(h.node->Mempool().Accept(h.BuildLock(2, cid, 5'000'000, 0x82)) ==
                  specie::mempool::AcceptResult::ACCEPTED);
  }
  std::string fund_hash;
  BOOST_REQUIRE(h.node->GenerateBlock(h.owner, {}, fund_hash) == NodeContext::MintOutcome::Connected);
  const int64_t tip_h_after_fund = h.node->Height();

  const Word nf1 = W(10, 1);
  const Word nf2 = W(11, 2);
  const Word nf3 = W(12, 3);
  const Word nf4 = W(13, 4);
  const Word nf5 = W(14, 5);
  {
    UniValue nfs(UniValue::VARR);
    nfs.push_back(HexWord(nf1));
    nfs.push_back(HexWord(nf2));
    UniValue args(UniValue::VARR);
    args.push_back(HexWord(cid));
    args.push_back(std::move(nfs));
    const UniValue el = h.Call("getbridgeeligibility", std::move(args));
    BOOST_CHECK(el["release_height_eligible"].get_bool());
    BOOST_CHECK(el["registered"].get_bool());
    BOOST_CHECK_EQUAL(el["balance"].getInt<uint64_t>(), 5'000'000u);
    BOOST_CHECK_EQUAL(el["vk_commit"].get_str(), HexWord(p.release_vk_commit));
    BOOST_CHECK_EQUAL(el["burn_contract"].get_str(), HexWord(p.burn_contract));
    BOOST_CHECK_EQUAL(el["anchor"].get_str(), HexWord(p.anchor_genesis));
    BOOST_REQUIRE_EQUAL(el["nullifiers_spent"].size(), 2u);
    BOOST_CHECK(!el["nullifiers_spent"][0].get_bool());
    BOOST_CHECK(!el["nullifiers_spent"][1].get_bool());
  }

  {
    UniValue args(UniValue::VARR);
    args.push_back(HexWord(cid));
    const UniValue reg = h.Call("getbridgeregistration", std::move(args));
    BOOST_CHECK(reg["registered"].get_bool());
    BOOST_CHECK_EQUAL(reg["tip_height"].getInt<int64_t>(), tip_h_after_fund);
    BOOST_CHECK_EQUAL(reg["balance"].getInt<uint64_t>(), 5'000'000u);
  }

  std::atomic<int> relay_count{0};
  h.node->SetReleaseBatchRelay([&](const uint256&, int64_t) { relay_count.fetch_add(1); });

  const std::vector<std::pair<uint64_t, Word>> specs = {{100'000, nf1},
                                                        {200'000, nf2},
                                                        {300'000, nf3},
                                                        {400'000, nf4},
                                                        {500'000, nf5}};
  std::vector<std::string> hexes;
  for (size_t i = 0; i < specs.size(); ++i) {
    const auto b = MakeBatch(p, {specs[i]}, static_cast<uint8_t>(0xA1 + i));
    hexes.push_back(HexStr(specie::tx::SerializeUnplaced(b)));
  }

  {
    UniValue args(UniValue::VARR);
    args.push_back(hexes[0]);
    const UniValue vr = h.Call("verifyreleasebatch", std::move(args));
    BOOST_CHECK(vr["valid"].get_bool());
    BOOST_CHECK_EQUAL(vr["abi_rc"].getInt<int64_t>(), 0);
    BOOST_CHECK_EQUAL(vr["total_gross"].getInt<uint64_t>(), 100'000u);
    BOOST_CHECK_EQUAL(vr["total_fee"].getInt<uint64_t>(), 80u);
    BOOST_REQUIRE_EQUAL(vr["items"].size(), 1u);
    BOOST_CHECK_EQUAL(vr["items"][0]["gross"].getInt<uint64_t>(), 100'000u);
    BOOST_CHECK_EQUAL(vr["items"][0]["fee"].getInt<uint64_t>(), 80u);
    BOOST_CHECK_EQUAL(vr["items"][0]["net"].getInt<uint64_t>(), 99'920u);

    const UniValue pool_empty = h.Call("getreleasemempool");
    BOOST_CHECK_EQUAL(pool_empty["size"].getInt<uint64_t>(), 0u);
  }

  for (size_t i = 0; i < hexes.size(); ++i) {
    UniValue args(UniValue::VARR);
    args.push_back(hexes[i]);
    const UniValue sr = h.Call("sendreleasebatch", std::move(args));
    BOOST_CHECK(!sr["already_in_pool"].get_bool());
    BOOST_CHECK_EQUAL(sr["b_cnt"].getInt<uint64_t>(), 1u);
  }
  BOOST_CHECK_EQUAL(relay_count.load(), 5);
  {
    UniValue args(UniValue::VARR);
    args.push_back(hexes[0]);
    const UniValue sr_dup = h.Call("sendreleasebatch", std::move(args));
    BOOST_CHECK(sr_dup["already_in_pool"].get_bool());
    BOOST_CHECK_EQUAL(relay_count.load(), 5);
  }

  {
    const UniValue mp = h.Call("getreleasemempool");
    BOOST_CHECK_EQUAL(mp["size"].getInt<uint64_t>(), 5u);
    BOOST_REQUIRE_EQUAL(mp["batches"].size(), 5u);
    BOOST_CHECK_EQUAL(mp["batches"][0]["total_fee"].getInt<uint64_t>(), 400u);
    BOOST_CHECK_EQUAL(mp["batches"][4]["total_fee"].getInt<uint64_t>(), 80u);
  }

  std::string blk_rel_hash;
  BOOST_REQUIRE(h.node->GenerateBlock(h.owner, {}, blk_rel_hash) == NodeContext::MintOutcome::Connected);

  BlockBody bb_rel;
  int got_h = 0;
  BOOST_REQUIRE(h.node->GetBlockBody(blk_rel_hash, bb_rel, got_h));
  BOOST_CHECK_EQUAL(got_h, tip_h_after_fund + 1);
  BOOST_CHECK_EQUAL(bb_rel.witnesses.size(), 4u);
  BOOST_CHECK_EQUAL(bb_rel.releases.size(), 4u);
  uint64_t cb_sum = 0;
  for (const auto& co : bb_rel.coinbase)
    cb_sum += co.amount;
  BOOST_CHECK_EQUAL(cb_sum, specie_emission(static_cast<uint64_t>(got_h)) + 400u + 320u + 240u + 160u);

  {
    const UniValue mp = h.Call("getreleasemempool");
    BOOST_CHECK_EQUAL(mp["size"].getInt<uint64_t>(), 1u);
    BOOST_CHECK_EQUAL(mp["batches"][0]["total_fee"].getInt<uint64_t>(), 80u);
  }

  {
    UniValue nfs(UniValue::VARR);
    nfs.push_back(HexWord(nf1));
    nfs.push_back(HexWord(nf5));
    UniValue args(UniValue::VARR);
    args.push_back(HexWord(cid));
    args.push_back(std::move(nfs));
    const UniValue el = h.Call("getbridgeeligibility", std::move(args));
    BOOST_CHECK(!el["nullifiers_spent"][0].get_bool());
    BOOST_CHECK(el["nullifiers_spent"][1].get_bool());
    BOOST_CHECK_EQUAL(el["balance"].getInt<uint64_t>(), 5'000'000u - 1'400'000u);
  }

  {
    UniValue args(UniValue::VARR);
    args.push_back(blk_rel_hash);
    const UniValue bm = h.Call("getbridgemembership", std::move(args));
    BOOST_REQUIRE_EQUAL(bm["leaves"].size(), 4u);
    const UniValue& L0 = bm["leaves"][0];
    BOOST_CHECK_EQUAL(L0["op_type"].getInt<int>(), 4);
    BOOST_CHECK_EQUAL(L0["chain_id"].get_str(), HexWord(cid));
    BOOST_CHECK_EQUAL(L0["gross"].getInt<uint64_t>(), 500'000u);
    BOOST_CHECK_EQUAL(L0["release_fee"].getInt<uint64_t>(), 400u);
    BOOST_CHECK_EQUAL(L0["net"].getInt<uint64_t>(), 499'600u);
    BOOST_CHECK_EQUAL(L0["nf"].get_str(), HexWord(nf5));
    BOOST_CHECK_EQUAL(L0["slot"].getInt<uint64_t>(), L0["index"].getInt<uint64_t>());
  }

  const auto parsed_rel = uint256::FromHex(blk_rel_hash);
  BOOST_REQUIRE(parsed_rel.has_value());
  BOOST_REQUIRE(h.node->InvalidateBlock(*parsed_rel));
  for (int tries = 0; tries < 200; ++tries) {
    const UniValue mp = h.Call("getreleasemempool");
    if (mp["size"].getInt<uint64_t>() == 5u)
      break;
    std::this_thread::sleep_for(std::chrono::milliseconds(10));
  }
  {
    const UniValue mp = h.Call("getreleasemempool");
    BOOST_CHECK_EQUAL(mp["size"].getInt<uint64_t>(), 5u);
  }

  std::string blk_alt_hash;
  BOOST_REQUIRE(h.node->GenerateBlock(W(2), {}, blk_alt_hash) == NodeContext::MintOutcome::Connected);
  BlockBody bb_alt;
  int got_h_alt = 0;
  BOOST_REQUIRE(h.node->GetBlockBody(blk_alt_hash, bb_alt, got_h_alt));
  BOOST_CHECK_EQUAL(bb_alt.releases.size(), 4u);
  BOOST_CHECK_EQUAL(bb_alt.witnesses.size(), 4u);

  std::string blk_next_hash;
  BOOST_REQUIRE(h.node->GenerateBlock(h.owner, {}, blk_next_hash) == NodeContext::MintOutcome::Connected);
  BlockBody bb_next;
  int got_h_next = 0;
  BOOST_REQUIRE(h.node->GetBlockBody(blk_next_hash, bb_next, got_h_next));
  BOOST_CHECK_EQUAL(bb_next.releases.size(), 1u);
  BOOST_CHECK_EQUAL(bb_next.witnesses.size(), 1u);
  BOOST_CHECK_EQUAL(h.Call("getreleasemempool")["size"].getInt<uint64_t>(), 0u);
}

namespace {

std::vector<std::string> MempoolHexes(const std::vector<ReleaseBatch>& batches) {
  std::vector<std::string> out;
  for (const auto& b : batches)
    out.push_back(HexStr(specie::tx::SerializeUnplaced(b)));
  return out;
}

ReleaseBatch MakeEvenBatch(const SpecieTransaction::RegParams& p, size_t n, uint64_t gross, uint8_t tag) {
  std::vector<std::pair<uint64_t, Word>> items;
  for (size_t i = 0; i < n; ++i)
    items.emplace_back(gross, W(static_cast<uint8_t>(i), tag));
  return MakeBatch(p, items, static_cast<uint8_t>(0xB0 + tag));
}

}

// The packer walks the pool in fee order and takes a batch only if the block still has room for
// all of its records under the K bridge-op ceiling (pooled locks and registrations count too),
// fewer than M batches are placed, and the chain's reserve, as left by the batches already taken,
// covers it. A batch that does not fit is skipped, not the end of packing. After the block
// connects, the pool drops a batch its chain's reserve can no longer cover. Every expected block
// below differs from what a packer that stops at the first misfit, ignores the pooled locks, or
// checks each batch against the live reserve instead of the running one would build.
BOOST_AUTO_TEST_CASE(packer_fills_k_across_chains_skipping_misfits_and_tracking_each_reserve,
                     *boost::unit_test::label("slow")) {
  RpcHarness h("pack_k");
  const auto pa = MakeRegParams(1);
  const auto pb = MakeRegParams(2);
  const Word ca = specie::tx::RegParamsChainId(pa);
  const Word cb = specie::tx::RegParamsChainId(pb);
  const uint64_t K = specie::consensus::MAX_BRIDGE_PROOFS;
  BOOST_REQUIRE_EQUAL(K, 32u);
  BOOST_REQUIRE_EQUAL(specie::consensus::MAX_RELEASE_BATCHES, 4);

  for (int i = 0; i < 20; ++i) {
    std::string hh;
    BOOST_REQUIRE(h.node->GenerateBlock(h.owner, {}, hh) == NodeContext::MintOutcome::Connected);
  }
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(h.node->Mempool().Accept(h.BuildRegister(1, pa, 0x81)) == specie::mempool::AcceptResult::ACCEPTED);
    BOOST_REQUIRE(h.node->Mempool().Accept(h.BuildRegister(2, pb, 0x82)) == specie::mempool::AcceptResult::ACCEPTED);
    BOOST_REQUIRE(h.node->Mempool().Accept(h.BuildLock(3, ca, 5'000'000, 0x83)) ==
                  specie::mempool::AcceptResult::ACCEPTED);
    BOOST_REQUIRE(h.node->Mempool().Accept(h.BuildLock(4, cb, 500'000, 0x84)) ==
                  specie::mempool::AcceptResult::ACCEPTED);
  }
  std::string fund_hash;
  BOOST_REQUIRE(h.node->GenerateBlock(h.owner, {}, fund_hash) == NodeContext::MintOutcome::Connected);

  auto balance = [&](const Word& cid) {
    UniValue args(UniValue::VARR);
    args.push_back(HexWord(cid));
    return h.Call("getbridgeregistration", std::move(args))["balance"].getInt<uint64_t>();
  };
  BOOST_REQUIRE_EQUAL(balance(ca), 5'000'000u);
  BOOST_REQUIRE_EQUAL(balance(cb), 500'000u);

  // Fee order follows total gross: A20 > A12 > A7 > B2 > B1 > A1. Each B batch fits B's reserve
  // alone (admission checks that), but not both together.
  const std::vector<ReleaseBatch> pool = {
      MakeEvenBatch(pa, 20, 100'000, 1),  // A20: 2.0M
      MakeEvenBatch(pa, 12, 100'000, 2),  // A12: 1.2M, skipped for K (2 locks + 20 + 12 > 32)
      MakeEvenBatch(pa, 7, 100'000, 3),   // A7: 0.7M
      MakeEvenBatch(pb, 2, 200'000, 4),   // B2: 0.4M of B's 0.5M
      MakeEvenBatch(pb, 1, 300'000, 5),   // B1: fits K, but B has 0.1M left after B2
      MakeEvenBatch(pa, 1, 100'000, 6),   // A1: the 32nd op and 4th batch
  };
  const auto hexes = MempoolHexes(pool);
  for (const auto& hx : hexes) {
    UniValue args(UniValue::VARR);
    args.push_back(hx);
    BOOST_REQUIRE(!h.Call("sendreleasebatch", std::move(args))["already_in_pool"].get_bool());
  }
  {
    const UniValue mp = h.Call("getreleasemempool");
    BOOST_REQUIRE_EQUAL(mp["batches"].size(), pool.size());
    for (size_t i = 0; i + 1 < pool.size(); ++i)
      BOOST_REQUIRE_GT(mp["batches"][i]["total_fee"].getInt<uint64_t>(),
                       mp["batches"][i + 1]["total_fee"].getInt<uint64_t>());
    for (size_t i = 0; i < pool.size(); ++i)
      BOOST_REQUIRE_EQUAL(mp["batches"][i]["b_cnt"].getInt<uint64_t>(), pool[i].records.size());
  }
  {
    LOCK(::cs_main);
    BOOST_REQUIRE(h.node->Mempool().Accept(h.BuildLock(5, ca, 100'000, 0x85)) ==
                  specie::mempool::AcceptResult::ACCEPTED);
    BOOST_REQUIRE(h.node->Mempool().Accept(h.BuildLock(6, ca, 100'000, 0x86)) ==
                  specie::mempool::AcceptResult::ACCEPTED);
  }

  std::string k_hash;
  BOOST_REQUIRE(h.node->GenerateBlock(h.owner, {}, k_hash) == NodeContext::MintOutcome::Connected);
  BlockBody bb;
  int got_h = 0;
  BOOST_REQUIRE(h.node->GetBlockBody(k_hash, bb, got_h));
  size_t n_locks = 0;
  for (const auto& t : bb.txs)
    n_locks += t.version == specie::consensus::TX_VERSION_BRIDGE_LOCK ? 1u : 0u;
  BOOST_CHECK_EQUAL(n_locks, 2u);
  std::vector<uint32_t> b_cnts;
  for (const auto& w : bb.witnesses)
    b_cnts.push_back(w.b_cnt);
  const std::vector<uint32_t> want_b_cnts{20u, 7u, 2u, 1u};
  BOOST_CHECK_EQUAL_COLLECTIONS(b_cnts.begin(), b_cnts.end(), want_b_cnts.begin(), want_b_cnts.end());
  BOOST_CHECK_EQUAL(n_locks + bb.releases.size(), K);
  BOOST_CHECK_EQUAL(balance(ca), 5'000'000u + 200'000u - 2'000'000u - 700'000u - 100'000u);
  BOOST_CHECK_EQUAL(balance(cb), 500'000u - 400'000u);
  // After connect the pool drops B1: B's remaining reserve (0.1M) no longer covers its 0.3M.
  {
    const UniValue mp = h.Call("getreleasemempool");
    BOOST_REQUIRE_EQUAL(mp["batches"].size(), 1u);
    BOOST_CHECK_EQUAL(mp["batches"][0]["b_cnt"].getInt<uint64_t>(), 12u);
    BOOST_CHECK_EQUAL(mp["batches"][0]["chain_id"].get_str(), HexWord(ca));
  }

  // Next block: A12 now fits.
  std::string next_hash;
  BOOST_REQUIRE(h.node->GenerateBlock(h.owner, {}, next_hash) == NodeContext::MintOutcome::Connected);
  BlockBody bb_next;
  BOOST_REQUIRE(h.node->GetBlockBody(next_hash, bb_next, got_h));
  BOOST_REQUIRE_EQUAL(bb_next.witnesses.size(), 1u);
  BOOST_CHECK_EQUAL(bb_next.witnesses[0].b_cnt, 12u);
  BOOST_CHECK_EQUAL(balance(ca), 2'400'000u - 1'200'000u);
  BOOST_CHECK_EQUAL(balance(cb), 100'000u);
  BOOST_CHECK_EQUAL(h.Call("getreleasemempool")["size"].getInt<uint64_t>(), 0u);
}

// Input validation and error codes of the release RPCs: malformed hex and wrong-width Words are
// -8, an undecodable batch is -22 with stage "decode", a batch refused by the admission rules is
// -26 with its stage and verdict, and retryable is set only for a tip-dependent refusal. A refused
// batch is neither pooled nor relayed.
BOOST_AUTO_TEST_CASE(release_rpcs_validate_inputs_and_map_refusals_to_error_codes) {
  RpcHarness h("input_validation");
  const auto p = MakeRegParams(1);
  const Word cid = specie::tx::RegParamsChainId(p);
  std::atomic<int> relay_count{0};
  h.node->SetReleaseBatchRelay([&](const uint256&, int64_t) { relay_count.fetch_add(1); });

  const auto one = [](const std::string& v) {
    UniValue a(UniValue::VARR);
    a.push_back(v);
    return a;
  };

  const std::string cid_hex = HexWord(cid);
  BOOST_REQUIRE_EQUAL(cid_hex.size(), 96u);
  for (const std::string& bad : {cid_hex.substr(0, 94),
                                 cid_hex + "00",
                                 cid_hex.substr(0, 95),
                                 std::string("zz") + cid_hex.substr(2),
                                 std::string()}) {
    for (const char* m : {"getbridgeeligibility", "getbridgeregistration"}) {
      const UniValue e = h.CallErr(m, one(bad));
      BOOST_CHECK_MESSAGE(e["code"].getInt<int>() == RPC_INVALID_PARAMETER,
                          m << " with a " << bad.size() << "-char chain_id: code " << e["code"].getInt<int>());
    }
  }
  BOOST_CHECK(!h.Call("getbridgeregistration", one(cid_hex))["registered"].get_bool());
  BOOST_CHECK(h.Call("getbridgeregistration", one(cid_hex))["balance"].isNull());

  {
    UniValue nfs(UniValue::VARR);
    for (int i = 0; i < 256; ++i)
      nfs.push_back(HexWord(W(static_cast<uint8_t>(i), static_cast<uint8_t>(i >> 7))));
    UniValue args(UniValue::VARR);
    args.push_back(cid_hex);
    args.push_back(nfs);
    const UniValue el = h.Call("getbridgeeligibility", std::move(args));
    BOOST_CHECK_EQUAL(el["nullifiers_spent"].size(), 256u);
    nfs.push_back(HexWord(W(1, 9)));
    UniValue args2(UniValue::VARR);
    args2.push_back(cid_hex);
    args2.push_back(std::move(nfs));
    const UniValue e = h.CallErr("getbridgeeligibility", std::move(args2));
    BOOST_CHECK_EQUAL(e["code"].getInt<int>(), RPC_INVALID_PARAMETER);
  }
  {
    UniValue nfs(UniValue::VARR);
    nfs.push_back(HexWord(W(1)));
    nfs.push_back(HexWord(W(2)).substr(0, 94));
    UniValue args(UniValue::VARR);
    args.push_back(cid_hex);
    args.push_back(std::move(nfs));
    BOOST_CHECK_EQUAL(h.CallErr("getbridgeeligibility", std::move(args))["code"].getInt<int>(), RPC_INVALID_PARAMETER);
  }

  for (const char* m : {"sendreleasebatch", "verifyreleasebatch"}) {
    BOOST_CHECK_EQUAL(h.CallErr(m, one("abc"))["code"].getInt<int>(), RPC_INVALID_PARAMETER);
    BOOST_CHECK_EQUAL(h.CallErr(m, one("zz"))["code"].getInt<int>(), RPC_INVALID_PARAMETER);
  }

  const std::string good_hex = HexStr(specie::tx::SerializeUnplaced(MakeBatch(p, {{100'000, W(10, 1)}}, 0xA1)));
  const std::string truncated = good_hex.substr(0, good_hex.size() - 2);
  {
    const UniValue e = h.CallErr("sendreleasebatch", one(truncated));
    BOOST_CHECK_EQUAL(e["code"].getInt<int>(), RPC_DESERIALIZATION_ERROR);
    BOOST_CHECK_EQUAL(e["data"]["stage"].get_str(), "decode");
    BOOST_CHECK_EQUAL(e["data"]["verdict"].get_str(), "Malformed");
    BOOST_CHECK_EQUAL(e["data"]["abi_rc"].getInt<int64_t>(), 1);
    BOOST_CHECK(!e["data"]["retryable"].get_bool());
    const UniValue vr = h.Call("verifyreleasebatch", one(truncated));
    BOOST_CHECK(!vr["valid"].get_bool());
    BOOST_CHECK_EQUAL(vr["stage"].get_str(), "decode");
    BOOST_CHECK_EQUAL(vr["abi_rc"].getInt<int64_t>(), 1);
  }
  {
    const UniValue e = h.CallErr(
        "sendreleasebatch",
        one(HexStr(specie::tx::SerializeUnplaced(MakeBatch(p, {{100'000, W(10, 1)}, {200'000, W(10, 1)}}, 0xA2)))));
    BOOST_CHECK_EQUAL(e["code"].getInt<int>(), RPC_VERIFY_REJECTED);
    BOOST_CHECK_EQUAL(e["data"]["stage"].get_str(), "phase_a");
    BOOST_CHECK_EQUAL(e["data"]["verdict"].get_str(), "DuplicateNullifierInBatch");
    BOOST_CHECK(!e["data"]["retryable"].get_bool());
  }
  {
    ReleaseBatch mixed = MakeBatch(p, {{100'000, W(10, 1)}, {200'000, W(11, 2)}}, 0xA3);
    mixed.records[1].chain_id = specie::tx::RegParamsChainId(MakeRegParams(2));
    const UniValue e = h.CallErr("sendreleasebatch", one(HexStr(specie::tx::SerializeUnplaced(mixed))));
    BOOST_CHECK_EQUAL(e["code"].getInt<int>(), RPC_VERIFY_REJECTED);
    BOOST_CHECK_EQUAL(e["data"]["verdict"].get_str(), "MixedChainId");
    BOOST_CHECK(!e["data"]["retryable"].get_bool());
  }
  {
    // At genesis the next height is inside the ramp: a tip-dependent refusal, so retryable.
    const UniValue e = h.CallErr("sendreleasebatch", one(good_hex));
    BOOST_CHECK_EQUAL(e["code"].getInt<int>(), RPC_VERIFY_REJECTED);
    BOOST_CHECK_EQUAL(e["data"]["verdict"].get_str(), "ReleaseAtRampHeight");
    BOOST_CHECK(e["data"]["retryable"].get_bool());
  }
  BOOST_CHECK_EQUAL(relay_count.load(), 0);
  BOOST_CHECK_EQUAL(h.Call("getreleasemempool")["size"].getInt<uint64_t>(), 0u);
}

BOOST_AUTO_TEST_SUITE_END()
