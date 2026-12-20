// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests Specie's own node RPC commands, which cannot be taken from Bitcoin Core's test suite.
// Bitcoin's RPC behaviour is the spec, with the same CallRPC harness as the Bitcoin-derived
// rpc_tests. The Bitcoin-shaped read RPCs (getblockcount, getblockhash, getblock, getblockchaininfo,
// getmempoolinfo) must return Bitcoin-compatible JSON. Mining uses generatetoowner, which takes a
// 96-hex coinbase owner Word. Also covers regtest-only method gating, block-submit outcome mapping,
// and the byte order of history and membership-proof words in RPC responses. Parameter errors are
// checked by their JSON-RPC error code, and getcoin is checked against a coinbase it must find live.
// The proof-starvation warning in getblockchaininfo and getmininginfo is checked through a halt and
// its recovery.
#include <test/util/rpc_setup.h>

#include <bitcoin-build-config.h>
#include <chainstate/block.hpp>
#include <chainstate/chainparams.hpp>
#include <chainstate/chainstate_manager.hpp>
#include <chainstate/body_store.hpp>
#include <chainstate/pow.hpp>
#include <consensus/bridge_release_gate.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/history_receipt_verifier.hpp>
#include <consensus/fold/mock_aggregate.hpp>
#include <consensus/genesis_roots.h>
#include <ledger/i_coin_state.hpp>
#include <ledger/word_codec.h>
#include <kernel/cs_main.h>
#include <sync.h>
#include <node/node_context.hpp>
#include <node/blockstorage.h>
#include <node/warnings.h>
#include <rpc/node_rpc.hpp>
#include <rpc/protocol.h>
#include <rpc/request.h>
#include <rpc/server.h>
#include <mempool/mempool.hpp>
#include <tx/transaction.hpp>
#include <uint256.h>
#include <util/strencodings.h>
#include <util/translation.h>
#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <algorithm>
#include <any>
#include <array>
#include <cstdint>
#include <filesystem>
#include <string>
#include <vector>

namespace {
const std::string CANONICAL_OWNER = "01" + std::string(94, '0');

// Runs one RPC against the given context and returns its JSON-RPC error code, or 0 on success.
int RpcErrorCode(const std::any& context, const std::string& method, const UniValue& params) {
  JSONRPCRequest req;
  req.context = context;
  req.strMethod = method;
  req.params = params;
  if (RPCIsInWarmup(nullptr))
    SetRPCWarmupFinished();
  try {
    tableRPC.execute(req);
    return 0;
  } catch (const UniValue& e) {
    return e.find_value("code").getInt<int>();
  }
}

// Runs one RPC with already-typed parameters; errors throw std::runtime_error.
UniValue CallTyped(const std::any& context, const std::string& method, const UniValue& params) {
  JSONRPCRequest req;
  req.context = context;
  req.strMethod = method;
  req.params = params;
  if (RPCIsInWarmup(nullptr))
    SetRPCWarmupFinished();
  try {
    return tableRPC.execute(req);
  } catch (const UniValue& e) {
    throw std::runtime_error(e.find_value("message").get_str());
  }
}

UniValue Params(std::initializer_list<UniValue> v) {
  UniValue a(UniValue::VARR);
  for (const auto& x : v)
    a.push_back(x);
  return a;
}
}

BOOST_FIXTURE_TEST_SUITE(node_rpc_tests, RPCTestingSetup)

BOOST_AUTO_TEST_CASE(serve_only_the_body_committed_by_the_requested_header) {
  const auto dir = m_path_root / "block-read";
  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  BOOST_REQUIRE(node->MineTo(1));
  const auto first = node->BestBlockHashHex();
  specie::tx::Word other_owner{};
  other_owner[0] = 3;
  node->SetMiningOwner(other_owner);
  BOOST_REQUIRE(node->MineTo(2));
  node.reset();
  node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());

  ::node::BlockManager peers;
  peers.BindLive(node->Chainstate(), node->Bodies());
  const auto* tip = WITH_LOCK(::cs_main, return node->Chainstate().ActiveTip());
  const auto* prev = tip->pprev;
  const auto pos = WITH_LOCK(::cs_main, return prev->GetBlockPos());
  const auto other_pos = WITH_LOCK(::cs_main, return tip->GetBlockPos());
  CBlock block;
  BOOST_REQUIRE(peers.ReadBlock(block, *prev));
  BOOST_REQUIRE_EQUAL(RpcErrorCode(node.get(), "getblock", Params({first})), 0);
  BOOST_CHECK(!peers.ReadBlock(block, other_pos, prev->GetBlockHash()));

  std::vector<uint8_t> other_body;
  BOOST_REQUIRE(node->Bodies().ReadBody(other_pos, other_body));
  BOOST_REQUIRE(node->Bodies().TestOverwriteBody(pos, other_body));
  BOOST_CHECK(!peers.ReadBlock(block, *prev));
  BOOST_CHECK_EQUAL(RpcErrorCode(node.get(), "getblock", Params({first})), RPC_DATABASE_ERROR);
  BOOST_CHECK_EQUAL(RpcErrorCode(node.get(), "getblockstats", Params({first})), RPC_DATABASE_ERROR);
}

BOOST_AUTO_TEST_CASE(node_rpc_genesis_state) {
  BOOST_CHECK_EQUAL(CallRPC("getblockcount").getInt<int>(), 0);

  const std::string genesis{CallRPC("getbestblockhash").get_str()};
  BOOST_CHECK_EQUAL(genesis.size(), 64u);
  BOOST_CHECK_EQUAL(CallRPC("getblockhash 0").get_str(), genesis);

  const UniValue info{CallRPC("getblockchaininfo")};
  BOOST_CHECK_EQUAL(info.find_value("chain").get_str(), "regtest");
  BOOST_CHECK_EQUAL(info.find_value("blocks").getInt<int>(), 0);
  BOOST_CHECK_EQUAL(info.find_value("bestblockhash").get_str(), genesis);
}

BOOST_AUTO_TEST_CASE(node_rpc_getblockhash_out_of_range) {
  BOOST_CHECK_NO_THROW(CallRPC("getblockhash 0"));
  BOOST_CHECK_THROW(CallRPC("getblockhash 99"), std::runtime_error);
}

BOOST_AUTO_TEST_CASE(node_rpc_generatetoowner_advances_chain) {
  const int before{CallRPC("getblockcount").getInt<int>()};

  const UniValue gen{CallRPC("generatetoowner " + CANONICAL_OWNER)};
  const UniValue& blocks{gen.find_value("blocks")};
  BOOST_REQUIRE(blocks.isArray());
  BOOST_REQUIRE_EQUAL(blocks.size(), 1u);
  const std::string mined{blocks[0].get_str()};
  BOOST_CHECK_EQUAL(gen.find_value("height").getInt<int>(), before + 1);

  BOOST_CHECK_EQUAL(CallRPC("getblockcount").getInt<int>(), before + 1);
  BOOST_CHECK_EQUAL(CallRPC("getbestblockhash").get_str(), mined);
  BOOST_CHECK_EQUAL(CallRPC("getblockhash " + std::to_string(before + 1)).get_str(), mined);
}

BOOST_AUTO_TEST_CASE(node_rpc_contract_parity_fields) {
  for (int i = 0; i < 3; ++i)
    CallRPC("generatetoowner " + CANONICAL_OWNER);
  const int tip = CallRPC("getblockcount").getInt<int>();

  const UniValue bci{CallRPC("getblockchaininfo")};
  BOOST_CHECK_EQUAL(bci.find_value("bits").get_str().size(), 8u);
  BOOST_CHECK_EQUAL(bci.find_value("target").get_str().size(), 64u);
  BOOST_CHECK(bci.find_value("verificationprogress").isNum());

  const UniValue mi{CallRPC("getmininginfo")};
  BOOST_CHECK_EQUAL(mi.find_value("bits").get_str().size(), 8u);
  BOOST_CHECK_EQUAL(mi.find_value("target").get_str().size(), 64u);
  BOOST_CHECK(mi.find_value("networkhashps").isNum());

  const UniValue mp{CallRPC("getmempoolinfo")};
  BOOST_CHECK_EQUAL(mp.find_value("total_fee").getInt<int64_t>(), 0);
  BOOST_CHECK_EQUAL(mp.find_value("maxmempool").getInt<int64_t>(),
                    (int64_t)specie::mempool::Mempool::DEFAULT_MAX_SIZE_BYTES);
  BOOST_CHECK_EQUAL(mp.find_value("mempoolminfee").getInt<int64_t>(), (int64_t)specie::consensus::F_FEE_UNITS);
  BOOST_CHECK_EQUAL(mp.find_value("minrelaytxfee").getInt<int64_t>(), (int64_t)specie::consensus::F_FEE_UNITS);

  const UniValue bs{CallRPC("getblockstats " + std::to_string(tip))};
  BOOST_CHECK_EQUAL(bs.find_value("total_size").getInt<int64_t>(), 0);
  BOOST_CHECK_EQUAL(bs.find_value("total_weight").getInt<int64_t>(), 0);

  const UniValue gbt{CallRPC("getblocktemplate \"" + CANONICAL_OWNER + "\"")};
  BOOST_CHECK_EQUAL(gbt.find_value("target").get_str().size(), 64u);
  BOOST_CHECK(gbt.find_value("mintime").getInt<int64_t>() > 0);

  BOOST_CHECK(CallRPC("getnetworkhashps").isNum());
}

BOOST_AUTO_TEST_CASE(node_rpc_generatetoowner_rejects_noncanonical_owner) {
  const int before{CallRPC("getblockcount").getInt<int>()};

  const std::string noncanonical(96, 'f');
  BOOST_CHECK_THROW(CallRPC("generatetoowner " + noncanonical), std::runtime_error);
  BOOST_CHECK_EQUAL(CallRPC("getblockcount").getInt<int>(), before);

  BOOST_CHECK_NO_THROW(CallRPC("generatetoowner " + CANONICAL_OWNER));
  BOOST_CHECK_EQUAL(CallRPC("getblockcount").getInt<int>(), before + 1);
}

BOOST_AUTO_TEST_CASE(node_rpc_parameter_errors_carry_their_codes) {
  const std::any ctx = &m_node;
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "getblockhash", Params({0})), 0);
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "getblockhash", Params({1})), RPC_INVALID_PARAMETER);
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "getblockhash", Params({-1})), RPC_INVALID_PARAMETER);

  const int before{CallRPC("getblockcount").getInt<int>()};
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "generatetoowner", Params({std::string(96, 'f')})), RPC_INVALID_PARAMETER);
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "generatetoowner", Params({std::string(94, '0')})), RPC_INVALID_PARAMETER);
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "generatetoowner", Params({CANONICAL_OWNER, 0})), RPC_INVALID_PARAMETER);
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "generatetoowner", Params({CANONICAL_OWNER, -1})), RPC_INVALID_PARAMETER);
  BOOST_CHECK_EQUAL(CallRPC("getblockcount").getInt<int>(), before);

  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "getcoin", Params({std::string(94, '0')})), RPC_INVALID_PARAMETER);
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "getcoin", Params({std::string(98, '0')})), RPC_INVALID_PARAMETER);
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "getcoin", Params({std::string(96, '0')})), 0);
}

BOOST_AUTO_TEST_CASE(node_rpc_generatetoowner_mines_nblocks) {
  const int before{CallRPC("getblockcount").getInt<int>()};
  const UniValue gen{CallTyped(&m_node, "generatetoowner", Params({CANONICAL_OWNER, 3}))};
  const UniValue& blocks{gen.find_value("blocks")};
  BOOST_REQUIRE(blocks.isArray());
  BOOST_REQUIRE_EQUAL(blocks.size(), 3u);
  BOOST_CHECK_EQUAL(gen.find_value("height").getInt<int>(), before + 3);
  for (int i = 0; i < 3; ++i)
    BOOST_CHECK_EQUAL(CallRPC("getblockhash " + std::to_string(before + 1 + i)).get_str(), blocks[i].get_str());
}

BOOST_AUTO_TEST_CASE(node_rpc_getcoin_reports_a_matured_coinbase_live) {
  // A regtest coinbase joins the confirmed state once it has matured (8 blocks).
  const int start{CallRPC("getblockcount").getInt<int>()};
  CallTyped(&m_node, "generatetoowner", Params({CANONICAL_OWNER, 9}));
  const int tip{CallRPC("getblockcount").getInt<int>()};
  BOOST_REQUIRE_EQUAL(tip, start + 9);
  specie::tx::Word owner{};
  owner[0] = 0x01;
  auto commit = [&](int h, uint64_t amount) {
    specie::tx::Word c{};
    BOOST_REQUIRE(specie::tx::CoinbaseCommitment(static_cast<uint64_t>(h), 0, amount, owner, c));
    return HexStr(c);
  };
  const int mature = start + 1;
  BOOST_CHECK_MESSAGE(CallRPC("getcoin " + commit(mature, specie::tx::Emission(mature))).find_value("live").get_bool(),
                      "the matured coinbase minted to the owner is live");
  BOOST_CHECK_MESSAGE(
      !CallRPC("getcoin " + commit(mature, specie::tx::Emission(mature) - 1)).find_value("live").get_bool(),
      "a commitment with a different amount is not live");
  BOOST_CHECK_MESSAGE(!CallRPC("getcoin " + commit(tip, specie::tx::Emission(tip))).find_value("live").get_bool(),
                      "the tip's immature coinbase is not live yet");
}

BOOST_AUTO_TEST_CASE(node_rpc_getblock_by_hash) {
  const std::string genesis{CallRPC("getbestblockhash").get_str()};
  const UniValue block{CallRPC("getblock " + genesis)};
  BOOST_CHECK_EQUAL(block.find_value("hash").get_str(), genesis);
}

BOOST_AUTO_TEST_CASE(node_rpc_getmempoolinfo_empty) {
  const UniValue mp{CallRPC("getmempoolinfo")};
  BOOST_CHECK_EQUAL(mp.find_value("size").getInt<int>(), 0);
}

BOOST_AUTO_TEST_CASE(node_rpc_getblockchaininfo_consensus_constants) {
  const UniValue info{CallRPC("getblockchaininfo")};
  BOOST_CHECK_EQUAL(info.find_value("units_per_coin").getInt<int64_t>(), (int64_t)specie::consensus::UNITS_PER_COIN);
  BOOST_CHECK_EQUAL(info.find_value("subsidy_halving_interval").getInt<int64_t>(),
                    (int64_t)specie::consensus::HALVING_INTERVAL_BLOCKS);
  BOOST_CHECK_EQUAL(info.find_value("initial_subsidy").getInt<int64_t>(),
                    (int64_t)specie::consensus::EMISSION_INITIAL_UNITS);
  BOOST_CHECK_EQUAL(info.find_value("target_block_time_seconds").getInt<int64_t>(),
                    (int64_t)specie::consensus::BLOCK_INTERVAL_SECONDS);
}

BOOST_AUTO_TEST_CASE(node_rpc_generateblock_advances_chain) {
  const int before{CallRPC("getblockcount").getInt<int>()};
  const UniValue gen{CallRPC("generateblock " + CANONICAL_OWNER)};
  const std::string mined{gen.find_value("hash").get_str()};
  BOOST_CHECK_EQUAL(gen.find_value("height").getInt<int>(), before + 1);
  BOOST_CHECK_EQUAL(CallRPC("getblockcount").getInt<int>(), before + 1);
  BOOST_CHECK_EQUAL(CallRPC("getbestblockhash").get_str(), mined);
}

BOOST_AUTO_TEST_CASE(node_rpc_getcoin_unknown_is_not_live) {
  const std::string not_a_coin = "02" + std::string(94, '0');
  const UniValue r{CallRPC("getcoin " + not_a_coin)};
  BOOST_CHECK_EQUAL(r.find_value("live").get_bool(), false);
}

BOOST_AUTO_TEST_CASE(node_rpc_validateaddress_width24) {
  const UniValue ok{CallRPC("validateaddress " + CANONICAL_OWNER)};
  BOOST_CHECK_EQUAL(ok.find_value("isvalid").get_bool(), true);
  BOOST_CHECK_EQUAL(ok.find_value("address").get_str(), CANONICAL_OWNER);

  const UniValue short_hex{CallRPC("validateaddress " + std::string("01" + std::string(62, '0')))};
  BOOST_CHECK_EQUAL(short_hex.find_value("isvalid").get_bool(), false);

  const UniValue noncanon{CallRPC("validateaddress " + std::string("ffffffff" + std::string(88, '0')))};
  BOOST_CHECK_EQUAL(noncanon.find_value("isvalid").get_bool(), false);

  const UniValue bech{CallRPC("validateaddress rspc1qqqqqqqqqqqqqqqqqqqqqqqq")};
  BOOST_CHECK_EQUAL(bech.find_value("isvalid").get_bool(), false);
}

BOOST_AUTO_TEST_CASE(node_rpc_regtest_only_methods_refused_off_regtest) {
  const auto dir = std::filesystem::temp_directory_path() / "specie-rpc-mainnet-gate";
  std::filesystem::remove_all(dir);
  auto mainnet = specie::node::NodeContext::Create("mainnet", dir);
  BOOST_REQUIRE(mainnet);
  BOOST_REQUIRE_MESSAGE(!mainnet->IsRegtest(), "a mainnet NodeContext must not report regtest");

  auto refused = [&](const std::string& method, const UniValue& params) -> bool {
    JSONRPCRequest req;
    req.context = mainnet.get();
    req.strMethod = method;
    req.params = params;
    if (RPCIsInWarmup(nullptr))
      SetRPCWarmupFinished();
    try {
      tableRPC.execute(req);
      return false;
    } catch (const UniValue& e) {
      return e.find_value("code").getInt<int>() == RPC_METHOD_NOT_FOUND;
    }
  };

  UniValue owner_only(UniValue::VARR);
  owner_only.push_back(CANONICAL_OWNER);
  UniValue owner_and_txs(UniValue::VARR);
  owner_and_txs.push_back(CANONICAL_OWNER);
  owner_and_txs.push_back(UniValue{UniValue::VARR});
  UniValue mocktime(UniValue::VARR);
  mocktime.push_back(0);

  BOOST_CHECK_MESSAGE(refused("generatetoowner", owner_only), "generatetoowner must be METHOD_NOT_FOUND off regtest");
  BOOST_CHECK_MESSAGE(refused("generateblock", owner_and_txs), "generateblock must be METHOD_NOT_FOUND off regtest");
  BOOST_CHECK_MESSAGE(refused("setmocktime", mocktime), "setmocktime must be METHOD_NOT_FOUND off regtest");

  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(node_rpc_proof_starvation_warning_lifecycle) {
  const auto dir = std::filesystem::temp_directory_path() / "specie-rpc-proof-starvation-warning";
  std::filesystem::remove_all(dir);

  specie::consensus::fold::MockAggregateVerifier verifier;
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  node.SetAggregateVerifier(&verifier);
  node.SetAggproofEnforce(true);

  const std::any ctx = &node;
  auto has_starvation_warning = [&](const std::string& method) {
    const UniValue r = CallTyped(ctx, method, Params({}));
    const UniValue& ws = r.find_value("warnings");
    BOOST_REQUIRE(ws.isArray());
    for (size_t i = 0; i < ws.size(); ++i)
      if (ws[i].isStr() && ws[i].get_str().find("PROOF STARVATION") != std::string::npos)
        return true;
    return false;
  };

  BOOST_CHECK(!has_starvation_warning("getblockchaininfo"));
  BOOST_CHECK(!has_starvation_warning("getmininginfo"));

  const int lag = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(lag));
  BOOST_CHECK(!has_starvation_warning("getblockchaininfo"));
  BOOST_CHECK(!has_starvation_warning("getmininginfo"));

  specie::tx::Word owner{};
  owner[0] = 0x11;
  // Mine the block at lag + 1 by hand so it reaches SubmitBlock: it needs an aggregate for height 1,
  // none is held, so it is parked AGG_PENDING and the node reports halted.
  auto blk = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(blk.has_value());
  {
    CBlockHeader hdr;
    BOOST_REQUIRE(hdr.Deserialize(blk->data(), CBlockHeader::HEADER_SIZE));
    bool found = false;
    uint256 s;
    for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
      hdr.nNonce = static_cast<uint32_t>(n);
      if (specie::consensus::CheckProofOfWork(hdr, hdr.nBits, *params, specie::crypto::POWVerifyMode::MINING, &s)) {
        found = true;
        break;
      }
    }
    BOOST_REQUIRE(found);
    const auto ser = hdr.Serialize();
    std::copy(ser.begin(), ser.end(), blk->begin());
  }

  BOOST_REQUIRE(node.SubmitBlock(*blk) == specie::chainstate::BlockSubmitOutcome::AGG_PENDING);
  BOOST_REQUIRE(CallTyped(ctx, "getaggproofinfo", Params({})).find_value("halted").get_bool());
  BOOST_CHECK(has_starvation_warning("getblockchaininfo"));
  BOOST_CHECK(has_starvation_warning("getmininginfo"));

  // Delivering a valid aggregate for height 1 unblocks height lag + 1 and clears the warning.
  // RPC returns hashes in display order; the aggregate and VerifyAndStoreAggregate take internal
  // byte order, hence the reversals.
  const std::string h1_disp = *node.BlockHashAtHeightHex(1);
  const auto h1_info = node.GetBlockHeaderInfo(h1_disp);
  BOOST_REQUIRE(h1_info.found);
  const std::vector<uint8_t> h1_hdr = ParseHex(h1_info.header_hex);
  const auto groot = specie::consensus::RGenesisStateRootBytes();
  std::vector<uint8_t> gid = ParseHex(*node.BlockHashAtHeightHex(0));
  std::reverse(gid.begin(), gid.end());
  const auto sentinel = specie::consensus::fold::MockAggregateSentinel(h1_hdr, groot, gid);
  const std::vector<uint8_t> agg(sentinel.begin(), sentinel.end());
  std::vector<uint8_t> h1_le = ParseHex(h1_disp);
  std::reverse(h1_le.begin(), h1_le.end());
  const uint256 h1_id(std::span<const unsigned char>(h1_le.data(), h1_le.size()));
  BOOST_REQUIRE_EQUAL(node.VerifyAndStoreAggregate(h1_id, agg), 0);
  BOOST_REQUIRE_EQUAL(node.Height(), lag + 1);
  BOOST_REQUIRE(!CallTyped(ctx, "getaggproofinfo", Params({})).find_value("halted").get_bool());

  BOOST_CHECK(!has_starvation_warning("getblockchaininfo"));
  BOOST_CHECK(!has_starvation_warning("getmininginfo"));

  node.SetAggregateVerifier(nullptr);
  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(node_rpc_warnings_unified_across_rpcs) {
  auto warnings_of = [&](const std::string& method) {
    const UniValue r = CallRPC(method);
    const UniValue& ws = r.find_value("warnings");
    BOOST_REQUIRE(ws.isArray());
    return ws.write();
  };
  auto check_all_agree = [&]() {
    const std::string bci = warnings_of("getblockchaininfo");
    const std::string mi = warnings_of("getmininginfo");
    const std::string ni = warnings_of("getnetworkinfo");
    BOOST_CHECK_EQUAL(bci, mi);
    BOOST_CHECK_EQUAL(bci, ni);
    return bci;
  };

  // Standing node::Warnings (e.g. PRE_RELEASE_TEST_BUILD on non-release builds) surface identically
  // across all three RPCs.
  const std::string baseline = check_all_agree();
  if constexpr (!CLIENT_VERSION_IS_RELEASE) {
    BOOST_CHECK(baseline.find("pre-release test build") != std::string::npos);
  }

  // Store warning Set/Unset propagates to getblockchaininfo, getmininginfo and getnetworkinfo alike.
  BOOST_REQUIRE(m_node.warnings->Set(node::Warning::CLOCK_OUT_OF_SYNC, Untranslated("clock test warning")));
  const std::string with_clock = check_all_agree();
  BOOST_CHECK(with_clock.find("clock test warning") != std::string::npos);
  BOOST_REQUIRE(m_node.warnings->Unset(node::Warning::CLOCK_OUT_OF_SYNC));
  BOOST_CHECK_EQUAL(check_all_agree(), baseline);

  // Specie's proof-starvation warning also reaches getnetworkinfo (and therefore specie-cli -getinfo)
  // and clears from all three RPCs once coverage resumes. Freeze the monotonic clock so blocked_seconds
  // stays stable across the three separate RPC calls.
  specie::consensus::fold::MockAggregateVerifier verifier;
  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext& node = *m_node.unode;
  node.SetMonotonicNowForTest(1000);
  node.SetAggregateVerifier(&verifier);
  node.SetAggproofEnforce(true);

  const int lag = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(lag));
  specie::tx::Word owner{};
  owner[0] = 0x11;
  auto blk = node.AssembleTemplateBlockBytes(owner);
  BOOST_REQUIRE(blk.has_value());
  {
    CBlockHeader hdr;
    BOOST_REQUIRE(hdr.Deserialize(blk->data(), CBlockHeader::HEADER_SIZE));
    bool found = false;
    uint256 s;
    for (uint64_t n = 0; n <= 0xFFFFFFFFull; ++n) {
      hdr.nNonce = static_cast<uint32_t>(n);
      if (specie::consensus::CheckProofOfWork(hdr, hdr.nBits, *params, specie::crypto::POWVerifyMode::MINING, &s)) {
        found = true;
        break;
      }
    }
    BOOST_REQUIRE(found);
    const auto ser = hdr.Serialize();
    std::copy(ser.begin(), ser.end(), blk->begin());
  }
  BOOST_REQUIRE(node.SubmitBlock(*blk) == specie::chainstate::BlockSubmitOutcome::AGG_PENDING);
  const std::string with_halt = check_all_agree();
  BOOST_CHECK(with_halt.find("PROOF STARVATION") != std::string::npos);

  // Deprecated single-string mode picks the highest-priority Specie alert over the pre-release banner.
  const UniValue dep = specie::rpc::BuildWarnings(&node, m_node.warnings, /*use_deprecated=*/true);
  BOOST_REQUIRE(dep.isStr());
  BOOST_CHECK(dep.get_str().find("PROOF STARVATION") != std::string::npos);

  const std::string h1_disp = *node.BlockHashAtHeightHex(1);
  const auto h1_info = node.GetBlockHeaderInfo(h1_disp);
  BOOST_REQUIRE(h1_info.found);
  const std::vector<uint8_t> h1_hdr = ParseHex(h1_info.header_hex);
  const auto groot = specie::consensus::RGenesisStateRootBytes();
  std::vector<uint8_t> gid = ParseHex(*node.BlockHashAtHeightHex(0));
  std::reverse(gid.begin(), gid.end());
  const auto sentinel = specie::consensus::fold::MockAggregateSentinel(h1_hdr, groot, gid);
  const std::vector<uint8_t> agg(sentinel.begin(), sentinel.end());
  std::vector<uint8_t> h1_le = ParseHex(h1_disp);
  std::reverse(h1_le.begin(), h1_le.end());
  const uint256 h1_id(std::span<const unsigned char>(h1_le.data(), h1_le.size()));
  BOOST_REQUIRE_EQUAL(node.VerifyAndStoreAggregate(h1_id, agg), 0);
  BOOST_CHECK_EQUAL(check_all_agree(), baseline);

  // Wrapping getnetworkinfo preserves both help text and the OpenRPC method entry.
  const std::string help_text = CallRPC("help getnetworkinfo").get_str();
  BOOST_CHECK(help_text.find("getnetworkinfo") != std::string::npos);
  BOOST_CHECK(help_text.find("warnings") != std::string::npos);

  const UniValue openrpc = CallRPC("getopenrpcinfo");
  const UniValue& methods = openrpc.find_value("methods");
  BOOST_REQUIRE(methods.isArray());
  bool found_getnetworkinfo = false;
  for (size_t i = 0; i < methods.size(); ++i) {
    if (methods[i].find_value("name").get_str() == "getnetworkinfo") {
      found_getnetworkinfo = true;
      BOOST_CHECK(methods[i].find_value("result").isObject());
      break;
    }
  }
  BOOST_CHECK(found_getnetworkinfo);

  node.SetAggregateVerifier(nullptr);
  node.SetMonotonicNowForTest(-1);
}

BOOST_AUTO_TEST_CASE(node_rpc_getaggregatebytes_active_frontier) {
  specie::consensus::fold::MockAggregateVerifier verifier;
  specie::node::NodeContext& node = *m_node.unode;
  node.SetAggregateVerifier(&verifier);

  const std::any ctx = &m_node;
  // No aggregate held yet: active-frontier lookup returns RPC_INVALID_ADDRESS_OR_KEY (-5).
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "getaggregatebytes", Params({})), RPC_INVALID_ADDRESS_OR_KEY);

  const int lag = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node.MineTo(lag));

  auto store_mock_at = [&](int height) {
    const std::string disp = *node.BlockHashAtHeightHex(height);
    const auto info = node.GetBlockHeaderInfo(disp);
    BOOST_REQUIRE(info.found);
    const std::vector<uint8_t> hdr = ParseHex(info.header_hex);
    const auto groot = specie::consensus::RGenesisStateRootBytes();
    std::vector<uint8_t> gid = ParseHex(*node.BlockHashAtHeightHex(0));
    std::reverse(gid.begin(), gid.end());
    const auto sentinel = specie::consensus::fold::MockAggregateSentinel(hdr, groot, gid);
    const std::vector<uint8_t> agg(sentinel.begin(), sentinel.end());
    std::vector<uint8_t> le = ParseHex(disp);
    std::reverse(le.begin(), le.end());
    const uint256 id(std::span<const unsigned char>(le.data(), le.size()));
    BOOST_REQUIRE_EQUAL(node.VerifyAndStoreAggregate(id, agg), 0);
    return std::make_pair(disp, agg);
  };

  const auto [h1_hash, agg1] = store_mock_at(1);
  const auto [h3_hash, agg3] = store_mock_at(3);
  const std::string tip_hash = *node.BlockHashAtHeightHex(lag);

  // Omitting blockhash returns the highest held aggregate on the active chain (height 3, even though tip is lag).
  const UniValue active = CallTyped(ctx, "getaggregatebytes", Params({}));
  BOOST_CHECK_EQUAL(active.find_value("hash").get_str(), h3_hash);
  BOOST_CHECK_EQUAL(active.find_value("height").getInt<int>(), 3);
  BOOST_CHECK_EQUAL(active.find_value("aggregate").get_str(), HexStr(agg3));
  BOOST_CHECK_EQUAL(active.find_value("size").getInt<int64_t>(), static_cast<int64_t>(agg3.size()));

  // Passing an explicit hash still fetches that specific height with matching hash and height metadata.
  const UniValue at1 = CallTyped(ctx, "getaggregatebytes", Params({h1_hash}));
  BOOST_CHECK_EQUAL(at1.find_value("hash").get_str(), h1_hash);
  BOOST_CHECK_EQUAL(at1.find_value("height").getInt<int>(), 1);
  BOOST_CHECK_EQUAL(at1.find_value("aggregate").get_str(), HexStr(agg1));
  BOOST_CHECK_EQUAL(at1.find_value("size").getInt<int64_t>(), static_cast<int64_t>(agg1.size()));

  // Uncovered tip hash still returns -5.
  BOOST_CHECK_EQUAL(RpcErrorCode(ctx, "getaggregatebytes", Params({tip_hash})), RPC_INVALID_ADDRESS_OR_KEY);

  // Reorg off the branch holding height 3's aggregate: active-frontier lookup must follow the new
  // active chain (falling back to height 1) rather than returning the orphaned height-3 aggregate.
  CallTyped(ctx, "invalidateblock", Params({h3_hash}));
  BOOST_REQUIRE_EQUAL(node.Height(), 2);
  const UniValue after_inval = CallTyped(ctx, "getaggregatebytes", Params({}));
  BOOST_CHECK_EQUAL(after_inval.find_value("hash").get_str(), h1_hash);
  BOOST_CHECK_EQUAL(after_inval.find_value("height").getInt<int>(), 1);

  // Advance a competing branch past height 3 without storing an aggregate on it yet: active lookup
  // stays at height 1 until an aggregate lands on the new branch.
  CallTyped(ctx, "generatetoowner", Params({CANONICAL_OWNER, 2}));
  BOOST_REQUIRE_EQUAL(node.Height(), 4);
  BOOST_REQUIRE_NE(*node.BlockHashAtHeightHex(3), h3_hash);
  const UniValue new_branch_before = CallTyped(ctx, "getaggregatebytes", Params({}));
  BOOST_CHECK_EQUAL(new_branch_before.find_value("hash").get_str(), h1_hash);
  BOOST_CHECK_EQUAL(new_branch_before.find_value("height").getInt<int>(), 1);

  const auto [h4_hash, agg4] = store_mock_at(4);
  const UniValue new_branch_after = CallTyped(ctx, "getaggregatebytes", Params({}));
  BOOST_CHECK_EQUAL(new_branch_after.find_value("hash").get_str(), h4_hash);
  BOOST_CHECK_EQUAL(new_branch_after.find_value("height").getInt<int>(), 4);
  BOOST_CHECK_EQUAL(new_branch_after.find_value("aggregate").get_str(), HexStr(agg4));

  node.SetAggregateVerifier(nullptr);
}

BOOST_AUTO_TEST_CASE(membership_rpc_response_per_outcome) {
  using PO = specie::node::FrontierFollower::ProofOutcome;

  {
    specie::ledger::MembershipProof p;
    p.present = false;
    const UniValue r = specie::rpc::BuildMembershipResponse(PO::Ok, p, 14);
    BOOST_CHECK_EQUAL(r.find_value("present").get_bool(), false);
    BOOST_CHECK_EQUAL(r.find_value("height").getInt<int64_t>(), 14);
    BOOST_CHECK(r.find_value("index").isNull());
    BOOST_CHECK(r.find_value("leaf").isNull());
  }

  {
    specie::ledger::MembershipProof p;
    p.present = true;
    p.index = 7;
    p.leaf = specie::ledger::Word{};
    p.siblings = std::vector<specie::ledger::Word>{specie::ledger::Word{}, specie::ledger::Word{}};
    const std::string fake_bh(64, 'a');
    const UniValue r = specie::rpc::BuildMembershipResponse(PO::Ok, p, 20, fake_bh);
    BOOST_CHECK_EQUAL(r.find_value("present").get_bool(), true);
    BOOST_CHECK_EQUAL(r.find_value("height").getInt<int64_t>(), 20);
    BOOST_CHECK_EQUAL(r.find_value("blockhash").get_str(), fake_bh);
    BOOST_CHECK_EQUAL(r.find_value("index").getInt<int64_t>(), 7);
    BOOST_CHECK(r.find_value("leaf").isStr() && r.find_value("leaf").get_str().size() == 96u);
    BOOST_REQUIRE(r.find_value("siblings").isArray());
    BOOST_CHECK_EQUAL(r.find_value("siblings").size(), 2u);
  }

  {
    specie::ledger::MembershipProof p;
    bool threw = false;
    try {
      specie::rpc::BuildMembershipResponse(PO::Stalled, p, 14);
    } catch (const UniValue& e) {
      threw = true;
      BOOST_CHECK_EQUAL(e.find_value("code").getInt<int>(), RPC_MISC_ERROR);
      BOOST_CHECK(e.find_value("message").get_str().find("STALLED") != std::string::npos);
    }
    BOOST_CHECK_MESSAGE(threw, "a Stalled outcome must throw an RPC error, not return a response");
  }

  {
    specie::ledger::MembershipProof p;
    p.present = false;
    p.corrupt = true;
    bool threw = false;
    try {
      specie::rpc::BuildMembershipResponse(PO::Corrupt, p, 14);
    } catch (const UniValue& e) {
      threw = true;
      BOOST_CHECK_EQUAL(e.find_value("code").getInt<int>(), RPC_DATABASE_ERROR);
      BOOST_CHECK(e.find_value("message").get_str().find("CORRUPTION") != std::string::npos);
    }
    BOOST_CHECK_MESSAGE(threw, "a detected-corruption outcome must throw an RPC error, not report present:false");
  }
}

BOOST_AUTO_TEST_CASE(getbridgemembership_ties_response_to_block_hash_and_header) {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-rpc-bridge-membership-anchor";
  std::filesystem::remove_all(dir);

  auto params = specie::chainstate::ChainParams::CreateRegTest();
  specie::node::NodeContext node(*params, dir);
  BOOST_REQUIRE(node.Startup());
  BOOST_REQUIRE(node.MineTo(2));

  const std::string bh = *node.BlockHashAtHeightHex(2);
  CRPCTable table;
  specie::rpc::RegisterNodeRpc(table);
  if (RPCIsInWarmup(nullptr))
    SetRPCWarmupFinished();

  JSONRPCRequest req;
  req.context = &node;
  req.strMethod = "getbridgemembership";
  req.params = UniValue(UniValue::VARR);
  req.params.push_back(bh);
  const UniValue r = table.execute(req);

  BOOST_CHECK_EQUAL(r.find_value("hash").get_str(), bh);
  BOOST_CHECK_EQUAL(r.find_value("on_active_chain").get_bool(), true);
  BOOST_CHECK_EQUAL(r.find_value("height").getInt<int>(), 2);
  const std::string hdr_hex = r.find_value("header").get_str();
  BOOST_REQUIRE_EQUAL(hdr_hex.size(), CBlockHeader::HEADER_SIZE * 2);

  const auto hdr_bytes = TryParseHex<uint8_t>(hdr_hex);
  BOOST_REQUIRE(hdr_bytes.has_value() && hdr_bytes->size() == CBlockHeader::HEADER_SIZE);
  CBlockHeader hdr;
  BOOST_REQUIRE(hdr.Deserialize(hdr_bytes->data(), hdr_bytes->size()));
  BOOST_CHECK_EQUAL(hdr.GetHash().ToString(), bh);
  BOOST_CHECK_EQUAL(HexStr(hdr.bridgeRoot), r.find_value("bridge_root").get_str());

  // Negative consumer check: a self-consistent fabricated bridge_root differs from the authenticated header's bridgeRoot.
  std::string forged_root = r.find_value("bridge_root").get_str();
  forged_root[0] = (forged_root[0] == '0') ? '1' : '0';
  BOOST_CHECK_NE(HexStr(hdr.bridgeRoot), forged_root);

  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_CASE(node_rpc_release_rpcs_reject_noncanonical_words) {
  const std::any ctx = &m_node;
  const std::string canon = CANONICAL_OWNER;
  const std::string noncanon = "0100007f" + std::string(88, '0');  // limb 0 == KoalaBear P
  const std::string canon_pw(480, '0');
  const std::string bad_pw_first = noncanon + std::string(384, '0');
  const std::string bad_pw_last = std::string(384, '0') + noncanon;

  auto expect_noncanon = [&](const std::string& method, const UniValue& params, const char* label) {
    JSONRPCRequest req;
    req.context = ctx;
    req.strMethod = method;
    req.params = params;
    if (RPCIsInWarmup(nullptr))
      SetRPCWarmupFinished();
    bool threw = false;
    try {
      tableRPC.execute(req);
    } catch (const UniValue& e) {
      threw = true;
      BOOST_CHECK_MESSAGE(e.find_value("code").getInt<int>() == RPC_INVALID_PARAMETER,
                          label << ": expected RPC_INVALID_PARAMETER");
      BOOST_CHECK_MESSAGE(e.find_value("message").get_str().find("not a canonical Word") != std::string::npos,
                          label << ": unexpected message: " << e.find_value("message").get_str());
    }
    BOOST_CHECK_MESSAGE(threw, label << ": expected RPC_INVALID_PARAMETER throw");
  };

  // submitreleaseblock: chain_id, dest, nf, param_words (first & last), and extra[].dest / extra[].nf.
  expect_noncanon("submitreleaseblock",
                  Params({canon, noncanon, 40000, canon, canon, "00", "00", canon_pw}),
                  "submitreleaseblock chain_id");
  expect_noncanon("submitreleaseblock",
                  Params({canon, canon, 40000, noncanon, canon, "00", "00", canon_pw}),
                  "submitreleaseblock dest");
  expect_noncanon("submitreleaseblock",
                  Params({canon, canon, 40000, canon, noncanon, "00", "00", canon_pw}),
                  "submitreleaseblock nf");
  expect_noncanon("submitreleaseblock",
                  Params({canon, canon, 40000, canon, canon, "00", "00", bad_pw_first}),
                  "submitreleaseblock param_words[0]");
  expect_noncanon("submitreleaseblock",
                  Params({canon, canon, 40000, canon, canon, "00", "00", bad_pw_last}),
                  "submitreleaseblock param_words[4]");
  {
    UniValue extra_bad_dest(UniValue::VARR);
    UniValue e(UniValue::VOBJ);
    e.pushKV("gross", 40000);
    e.pushKV("dest", noncanon);
    e.pushKV("nf", canon);
    extra_bad_dest.push_back(e);
    expect_noncanon("submitreleaseblock",
                    Params({canon, canon, 40000, canon, canon, "00", "00", canon_pw, 0, extra_bad_dest}),
                    "submitreleaseblock extra.dest");
  }
  {
    UniValue extra_bad_nf(UniValue::VARR);
    UniValue e(UniValue::VOBJ);
    e.pushKV("gross", 40000);
    e.pushKV("dest", canon);
    e.pushKV("nf", noncanon);
    extra_bad_nf.push_back(e);
    expect_noncanon("submitreleaseblock",
                    Params({canon, canon, 40000, canon, canon, "00", "00", canon_pw, 0, extra_bad_nf}),
                    "submitreleaseblock extra.nf");
  }

  // stagerelease: chain_id, dest, nf, param_words.
  expect_noncanon("stagerelease",
                  Params({canon, noncanon, 40000, canon, canon, "00", "00", canon_pw}),
                  "stagerelease chain_id");
  expect_noncanon("stagerelease",
                  Params({canon, canon, 40000, noncanon, canon, "00", "00", canon_pw}),
                  "stagerelease dest");
  expect_noncanon("stagerelease",
                  Params({canon, canon, 40000, canon, noncanon, "00", "00", canon_pw}),
                  "stagerelease nf");
  expect_noncanon("stagerelease",
                  Params({canon, canon, 40000, canon, canon, "00", "00", bad_pw_last}),
                  "stagerelease param_words");

  // verifyrelease: chain_id, dest, nf, param_words.
  expect_noncanon("verifyrelease",
                  Params({noncanon, 40000, canon, canon, "00", "00", canon_pw}),
                  "verifyrelease chain_id");
  expect_noncanon("verifyrelease", Params({canon, 40000, noncanon, canon, "00", "00", canon_pw}), "verifyrelease dest");
  expect_noncanon("verifyrelease", Params({canon, 40000, canon, noncanon, "00", "00", canon_pw}), "verifyrelease nf");
  expect_noncanon("verifyrelease",
                  Params({canon, 40000, canon, canon, "00", "00", bad_pw_last}),
                  "verifyrelease param_words");
}

BOOST_AUTO_TEST_CASE(node_rpc_getblock_emits_post_ramp_releases_only) {
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-rpc-getblock-releases";
  std::filesystem::remove_all(dir);

  auto node = specie::node::NodeContext::Create("regtest", dir);
  BOOST_REQUIRE(node->Startup());
  BOOST_REQUIRE(node->EnableMockProof());
  node->SetAggproofEnforce(true);

  auto mkword = [](uint8_t seed) {
    specie::tx::Word w{};
    for (size_t i = 0; i < 12; ++i)
      w[i * 4] = static_cast<uint8_t>(seed + i);
    return w;
  };
  const specie::tx::Word owner = mkword(0x11);
  const specie::tx::Word chain_id = mkword(0x33);
  node->SetMiningOwner(owner);

  const int agg_lag = static_cast<int>(specie::consensus::AGG_LAG);
  BOOST_REQUIRE(node->MineTo(agg_lag + 1));

  CRPCTable table;
  specie::rpc::RegisterNodeRpc(table);
  if (RPCIsInWarmup(nullptr))
    SetRPCWarmupFinished();

  auto getblock_v2 = [&](const std::string& hash_hex) {
    JSONRPCRequest req;
    req.context = node.get();
    req.strMethod = "getblock";
    req.params = Params({hash_hex, 2});
    return table.execute(req);
  };

  // Ramp-height blocks (h <= AGG_LAG) must report an empty releases array.
  const UniValue ramp_blk = getblock_v2(*node->BlockHashAtHeightHex(agg_lag));
  BOOST_REQUIRE(ramp_blk.find_value("releases").isArray());
  BOOST_CHECK_EQUAL(ramp_blk.find_value("releases").size(), 0u);

  // Seed a funded chain and commit its bridgeRoot in the parent header, then connect
  // a post-ramp block containing a release.
  node->SeedBridgeForTest(chain_id, mkword(0x90), 500'000);
  BOOST_REQUIRE(node->MineTo(agg_lag + 2));

  specie::tx::BlockRelease r;
  r.chain_id = chain_id;
  r.gross = 100'000;
  r.dest = mkword(0xD0);
  r.nf = mkword(0x44);

  specie::tx::ReleaseWitness w;
  w.proof = std::vector<uint8_t>(256, 0xAB);
  w.vk = std::vector<uint8_t>(64, 0xCD);
  for (size_t i = 0; i < specie::tx::pw::COUNT; ++i)
    w.params[i] = mkword(static_cast<uint8_t>(0x51 + i));

  const auto bytes = node->AssembleTemplateBlockBytesWithReleases(owner, {r}, {w});
  BOOST_REQUIRE(bytes.has_value());
  BOOST_REQUIRE(node->GrindAndSubmitTemplate(*bytes) == specie::chainstate::BlockSubmitOutcome::CONNECTED);
  const int rel_height = node->Height();
  BOOST_REQUIRE_EQUAL(rel_height, agg_lag + 3);

  specie::consensus::ReleaseEffect eff{};
  BOOST_REQUIRE(specie::consensus::CheckRelease(r, static_cast<uint64_t>(rel_height), eff) ==
                specie::consensus::ReleaseGateError::Ok);
  const specie::tx::Word expected_commit = specie::consensus::DeriveReleasedCoin(eff.net, r.dest, r.nf);

  const UniValue post_blk = getblock_v2(node->BestBlockHashHex());
  const UniValue& rels = post_blk.find_value("releases");
  BOOST_REQUIRE(rels.isArray());
  BOOST_REQUIRE_EQUAL(rels.size(), 1u);
  BOOST_CHECK_EQUAL(rels[0].find_value("gross").getInt<int64_t>(), static_cast<int64_t>(r.gross));
  BOOST_CHECK_EQUAL(rels[0].find_value("fee").getInt<int64_t>(), static_cast<int64_t>(eff.fee));
  BOOST_CHECK_EQUAL(rels[0].find_value("amount").getInt<int64_t>(), static_cast<int64_t>(eff.net));
  BOOST_CHECK_EQUAL(rels[0].find_value("owner").get_str(), HexStr(r.dest));
  BOOST_CHECK_EQUAL(rels[0].find_value("nf").get_str(), HexStr(r.nf));
  BOOST_CHECK_EQUAL(rels[0].find_value("chain_id").get_str(), HexStr(r.chain_id));
  BOOST_CHECK_EQUAL(rels[0].find_value("commitment").get_str(), HexStr(expected_commit));

  std::filesystem::remove_all(dir);
}

BOOST_AUTO_TEST_SUITE_END()

BOOST_AUTO_TEST_SUITE(submitblock_reason)

BOOST_AUTO_TEST_CASE(every_outcome_maps_to_its_external_reason) {
  using O = specie::chainstate::BlockSubmitOutcome;
  auto reason = [](O o) { return specie::rpc::SubmitBlockReply(o); };

  BOOST_CHECK_MESSAGE(reason(O::CONNECTED).isNull(), "CONNECTED -> JSON null (accepted)");
  BOOST_CHECK_EQUAL(reason(O::ALREADY_HAVE).get_str(), "duplicate");
  BOOST_CHECK_EQUAL(reason(O::STORED).get_str(), "inconclusive");
  BOOST_CHECK_EQUAL(reason(O::AGG_PENDING).get_str(), "inconclusive");
  BOOST_CHECK_EQUAL(reason(O::ORPHAN).get_str(), "inconclusive");
  BOOST_CHECK_EQUAL(reason(O::LOW_WORK).get_str(), "inconclusive");
  BOOST_CHECK_EQUAL(reason(O::TIME_FUTURE).get_str(), "time-too-new");
  BOOST_CHECK_EQUAL(reason(O::CACHED_INVALID).get_str(), "duplicate-invalid");
  BOOST_CHECK_EQUAL(reason(O::INVALID).get_str(), "rejected");
}

BOOST_AUTO_TEST_CASE(may_become_valid_outcomes_are_never_rejected) {
  using O = specie::chainstate::BlockSubmitOutcome;
  for (O o : {O::STORED, O::AGG_PENDING, O::ORPHAN, O::LOW_WORK, O::TIME_FUTURE}) {
    const UniValue r = specie::rpc::SubmitBlockReply(o);
    BOOST_REQUIRE(r.isStr());
    BOOST_CHECK_MESSAGE(
        r.get_str() != "rejected",
        "a may-become-valid outcome must not be reported as a consensus 'rejected' (the structural class)");
  }
  BOOST_CHECK_EQUAL(specie::rpc::SubmitBlockReply(O::INVALID).get_str(), "rejected");
}

BOOST_AUTO_TEST_CASE(system_error_throws_an_rpc_error_not_a_reason) {
  using O = specie::chainstate::BlockSubmitOutcome;
  bool threw = false;
  try {
    specie::rpc::SubmitBlockReply(O::SYSTEM_ERROR);
  } catch (const UniValue& e) {
    threw = true;
    BOOST_CHECK_MESSAGE(e.find_value("code").getInt<int>() == RPC_INTERNAL_ERROR,
                        "our-fault SYSTEM_ERROR throws RPC_INTERNAL_ERROR, never a block-verdict reason string");
  }
  BOOST_CHECK_MESSAGE(threw, "SYSTEM_ERROR must throw, not return a reason");
}

BOOST_AUTO_TEST_SUITE_END()

BOOST_AUTO_TEST_SUITE(gethistoryproof_word_encoding)

namespace {
std::array<uint8_t, 48> HexToBytes48(const std::string& h) {
  BOOST_REQUIRE_EQUAL(h.size(), 96u);
  auto nib = [](char c) -> int {
    if (c >= '0' && c <= '9')
      return c - '0';
    if (c >= 'a' && c <= 'f')
      return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F')
      return 10 + (c - 'A');
    return -1;
  };
  std::array<uint8_t, 48> b{};
  for (int i = 0; i < 48; ++i) {
    const int hi = nib(h[2 * i]), lo = nib(h[2 * i + 1]);
    BOOST_REQUIRE(hi >= 0 && lo >= 0);
    b[i] = static_cast<uint8_t>((hi << 4) | lo);
  }
  return b;
}
}

BOOST_AUTO_TEST_CASE(history_word_hex_is_big_endian_per_limb) {
  specie_core::W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = 0x01020304u + static_cast<uint32_t>(i) * 0x01010101u;

  const std::string hex = specie::rpc::HistWordToHex(w);
  BOOST_REQUIRE_EQUAL(hex.size(), 96u);
  BOOST_CHECK_EQUAL(hex.substr(0, 8), "01020304");
  BOOST_CHECK_EQUAL(hex.substr(88, 8), "0c0d0e0f");

  uint8_t le[48];
  specie::consensus::fold::HistPackWordLE(w, le);
  BOOST_CHECK_EQUAL(le[0], 0x04);
  BOOST_CHECK_EQUAL(le[1], 0x03);
  BOOST_CHECK_EQUAL(le[2], 0x02);
  BOOST_CHECK_EQUAL(le[3], 0x01);

  const std::array<uint8_t, 48> disp = HexToBytes48(hex);

  for (int limb = 0; limb < 12; ++limb)
    for (int b = 0; b < 4; ++b)
      BOOST_CHECK_EQUAL(disp[limb * 4 + b], le[limb * 4 + (3 - b)]);

  std::array<uint8_t, 48> whole_reversed{};
  for (int i = 0; i < 48; ++i)
    whole_reversed[i] = disp[47 - i];
  bool whole_matches = true;
  for (int i = 0; i < 48; ++i)
    whole_matches = whole_matches && (whole_reversed[i] == le[i]);
  BOOST_CHECK_MESSAGE(!whole_matches, "reversing the whole word must NOT equal the per-limb-LE ABI wire");

  bool verbatim_matches = true;
  for (int i = 0; i < 48; ++i)
    verbatim_matches = verbatim_matches && (disp[i] == le[i]);
  BOOST_CHECK_MESSAGE(!verbatim_matches, "feeding the display hex verbatim into the ABI is the interop bug");
}

BOOST_AUTO_TEST_CASE(byte_symmetric_limbs_escape_the_mismatch) {
  specie_core::W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = 0x12343412u;

  const std::array<uint8_t, 48> disp = HexToBytes48(specie::rpc::HistWordToHex(w));
  uint8_t le[48];
  specie::consensus::fold::HistPackWordLE(w, le);
  for (int i = 0; i < 48; ++i)
    BOOST_CHECK_EQUAL(disp[i], le[i]);
}

BOOST_AUTO_TEST_SUITE_END()

BOOST_AUTO_TEST_SUITE(getmembershipproof_word_encoding)

BOOST_AUTO_TEST_CASE(membership_proof_words_are_per_limb_le) {
  using specie::ledger::Word;

  specie_core::W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = 0x01020304u + static_cast<uint32_t>(i) * 0x01010101u;

  const std::array<uint8_t, 48> le_bytes = specie::ledger::WordToBytes(w);
  Word leaf{};
  std::copy(le_bytes.begin(), le_bytes.end(), leaf.begin());

  specie_core::W12 sw{};
  for (int i = 0; i < 12; ++i)
    sw[i] = 0x0A0B0C0Du + static_cast<uint32_t>(i) * 0x01010101u;
  const std::array<uint8_t, 48> sle = specie::ledger::WordToBytes(sw);
  Word sib{};
  std::copy(sle.begin(), sle.end(), sib.begin());

  BOOST_REQUIRE(specie::consensus::fold::HistWordCanonical(w));
  BOOST_REQUIRE(specie::consensus::fold::HistWordCanonical(sw));

  specie::ledger::MembershipProof p;
  p.present = true;
  p.index = 42;
  p.leaf = leaf;
  p.siblings = {sib};

  using PO = specie::node::FrontierFollower::ProofOutcome;
  const UniValue o = specie::rpc::BuildMembershipResponse(PO::Ok, p, 123);

  BOOST_REQUIRE(o.find_value("present").get_bool());
  const std::string leaf_hex = o.find_value("leaf").get_str();
  BOOST_REQUIRE_EQUAL(leaf_hex.size(), 96u);
  BOOST_CHECK_EQUAL(leaf_hex.substr(0, 8), "04030201");

  const std::string hist_hex = specie::rpc::HistWordToHex(w);
  BOOST_CHECK_EQUAL(hist_hex.substr(0, 8), "01020304");
  BOOST_CHECK_MESSAGE(
      leaf_hex != hist_hex,
      "membership (LE) and history (BE) Word hex must differ for a non-symmetric word — the API-consistency trap");

  const UniValue sibs = o.find_value("siblings");
  BOOST_REQUIRE_EQUAL(sibs.size(), 1u);
  const std::string sib_hex = sibs[0].get_str();
  BOOST_REQUIRE_EQUAL(sib_hex.size(), 96u);
  BOOST_CHECK_EQUAL(sib_hex.substr(0, 8), "0d0c0b0a");
  BOOST_CHECK(sib_hex != specie::rpc::HistWordToHex(sw));
}

BOOST_AUTO_TEST_SUITE_END()
