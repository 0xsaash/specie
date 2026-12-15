// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// bridge_release_e2e_kat_tests: replays the op-4 release vector
// (node/test/fixtures/bridge_release_e2e.json) at the level the node can check itself.
// A release asserts coins were burned on another chain, which the node cannot re-derive, so this
// vector is the only independent check of the release path; all other rules are re-executed.
// Checks: 1. parse parity on register/lock/release and ramp no-op bodies (def:relayedextra);
// 2. gross-vs-net: debiting net instead of gross would mint the fee, via the node's CheckRelease;
// 3. the op-4 execution op of the release block and its gross sensitivity; 4. root replay (state
// and bridge roots for every block before the release; for the release block at AGG_LAG+1, the
// reserve debit and nullifier, rule:releaseheight); 5. ring root at every step.
// The release block's execution_root, post_state_root and post_bridge_root are compared like every
// other block's.
// post_bridge_root = h2(bridgeStateRoot, bridge_op_digest), with ZERO12 digest on ramp blocks.
// The ring has RING_SLOTS = 128 slots and starts empty.

#include <chainstate/block_transition.hpp>
#include <chainstate/bridge_state.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <consensus/bridge_release_gate.hpp>
#include <ledger/coin_state.hpp>
#include <ledger/ledger_abi.h>
#include <consensus/consensus_constants.h>
#include <node/producer_body.hpp>
#include <tx/transaction.hpp>
#include "util/placed_record.hpp"

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {

std::vector<uint8_t> Unhex(const std::string& s) {
  std::vector<uint8_t> v;
  v.reserve(s.size() / 2);
  for (size_t i = 0; i + 1 < s.size(); i += 2)
    v.push_back(static_cast<uint8_t>(std::strtoul(s.substr(i, 2).c_str(), nullptr, 16)));
  return v;
}

specie::tx::Word WordFromHex(const std::string& s) {
  specie::tx::Word w{};
  const auto v = Unhex(s);
  BOOST_REQUIRE_MESSAGE(v.size() == 48, "a Word must be 48 bytes, got " << v.size());
  std::copy(v.begin(), v.end(), w.begin());
  return w;
}

std::string Hex48(const uint8_t* p) {
  static const char* k = "0123456789abcdef";
  std::string s;
  s.reserve(96);
  for (int i = 0; i < 48; ++i) {
    s.push_back(k[p[i] >> 4]);
    s.push_back(k[p[i] & 0x0f]);
  }
  return s;
}

UniValue Load() {
  std::ifstream f("node/test/fixtures/bridge_release_e2e.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open node/test/fixtures/bridge_release_e2e.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue root;
  BOOST_REQUIRE_MESSAGE(root.read(ss.str()), "bridge_release_e2e.json is not valid JSON");
  return root;
}

}

BOOST_AUTO_TEST_SUITE(bridge_release_e2e_kat)

BOOST_AUTO_TEST_CASE(the_three_producer_bodies_parse_through_the_node_codec) {
  const UniValue k = Load();

  for (const char* blk : {"block1_register", "block2_lock"}) {
    const UniValue& b = k[blk];
    specie::tx::BlockBody parsed;
    BOOST_REQUIRE_MESSAGE(specie::node::DeserializeProducerBody(Unhex(b["body_hex"].get_str()), parsed),
                          blk << ": the node's producer-body parser rejected a body the fold produced and proved");
    BOOST_CHECK_MESSAGE(!parsed.coinbase.empty(), blk << ": every block body carries a coinbase");
  }

  const UniValue& ramp = k["ramp_noop_blocks"];
  BOOST_REQUIRE_MESSAGE(ramp.isArray() && !ramp.empty(), "the vector must carry ramp_noop_blocks");
  for (size_t i = 0; i < ramp.size(); ++i) {
    specie::tx::BlockBody parsed;
    BOOST_REQUIRE_MESSAGE(specie::node::DeserializeProducerBody(Unhex(ramp[i]["body_hex"].get_str()), parsed),
                          "ramp_noop_blocks[" << i << "]: the node's producer-body parser rejected a ramp no-op body");
    BOOST_CHECK_MESSAGE(parsed.releases.empty(),
                        "ramp_noop_blocks[" << i << "] carries a release — a ramp block is coinbase-only (op_type 0)");
    BOOST_CHECK_MESSAGE(parsed.txs.empty(), "ramp_noop_blocks[" << i << "] carries a transaction");
    BOOST_CHECK_MESSAGE(!parsed.coinbase.empty(), "ramp_noop_blocks[" << i << "] has no coinbase");
  }

  const UniValue& b3 = k["block_release"];
  specie::tx::BlockBody rel_body;
  BOOST_REQUIRE(specie::node::DeserializeProducerBody(Unhex(b3["body_hex"].get_str()), rel_body));

  const UniValue& r = b3["release"];
  BOOST_REQUIRE_MESSAGE(rel_body.releases.size() == 1,
                        "block_release must carry exactly one op-4 release, parsed " << rel_body.releases.size());
  BOOST_CHECK_MESSAGE(rel_body.witnesses.size() == 1 && rel_body.witnesses[0].b_cnt == 1,
                      "single batch witness covers b_cnt=1 release");

  const auto& got = rel_body.releases[0];
  BOOST_CHECK_MESSAGE(got.gross == static_cast<uint64_t>(r["gross_debit"].getInt<int64_t>()),
                      "parsed release GROSS "
                          << got.gross << " != vector " << r["gross_debit"].getInt<int64_t>()
                          << " (the wire carries the gross; net = gross - release_fee(height, gross) is derived)");
  BOOST_CHECK_MESSAGE(got.chain_id == WordFromHex(r["chain_id"].get_str()), "parsed chain_id != vector");
  BOOST_CHECK_MESSAGE(got.dest == WordFromHex(r["dest"].get_str()), "parsed dest != vector");
  BOOST_CHECK_MESSAGE(got.nf == WordFromHex(r["nf"].get_str()), "parsed nf != vector");
}

BOOST_AUTO_TEST_CASE(the_reserve_is_debited_gross_not_net) {
  const UniValue k = Load();
  const UniValue& b3 = k["block_release"];
  const UniValue& r = b3["release"];

  specie::tx::BlockRelease wire{};
  wire.gross = 40000;
  wire.chain_id = WordFromHex(r["chain_id"].get_str());
  wire.dest = WordFromHex(r["dest"].get_str());
  wire.nf = WordFromHex(r["nf"].get_str());

  specie::consensus::ReleaseEffect eff{};
  const uint64_t rel_h = static_cast<uint64_t>(b3["height"].getInt<int64_t>());
  BOOST_REQUIRE_MESSAGE(specie::consensus::CheckRelease(wire, rel_h, eff) == specie::consensus::ReleaseGateError::Ok,
                        "the release must pass CheckRelease");
  BOOST_CHECK_EQUAL(eff.gross, 40000u);
  BOOST_CHECK_EQUAL(eff.fee, 32u);
  BOOST_CHECK_EQUAL(eff.net, 39968u);
  BOOST_CHECK(eff.coin == specie::consensus::DeriveReleasedCoin(eff.net, wire.dest, wire.nf));
  BOOST_CHECK(eff.coin != specie::consensus::DeriveReleasedCoin(eff.gross, wire.dest, wire.nf));
}

BOOST_AUTO_TEST_CASE(the_release_block_execution_root_matches_the_fold) {
  const UniValue k = Load();
  const UniValue& b3 = k["block_release"];

  specie::tx::BlockBody bb;
  BOOST_REQUIRE(specie::node::DeserializeProducerBody(Unhex(b3["body_hex"].get_str()), bb));

  std::vector<specie::chainstate::TransitionOp> ops;
  BOOST_REQUIRE_MESSAGE(specie::chainstate::BuildBlockOps({}, bb, specie::consensus::AGG_LAG + 1, ops),
                        "BuildBlockOps failed on the release block");

  BOOST_REQUIRE_EQUAL(ops.size(), 1u);
  BOOST_CHECK_EQUAL(ops[0].op_type, static_cast<uint32_t>(specie::consensus::OP_BRIDGE_RELEASE));
  BOOST_CHECK_EQUAL(ops[0].tx_index, 0u);
  BOOST_CHECK_EQUAL(ops[0].amount, bb.releases[0].gross);
  BOOST_CHECK(ops[0].mint_commitment == WordFromHex(b3["release"]["nf"].get_str()));
  BOOST_REQUIRE_EQUAL(b3["height"].getInt<int64_t>(), static_cast<int64_t>(specie::consensus::AGG_LAG + 1));
  BOOST_CHECK_EQUAL(ops[0].amount, 40002u);
  BOOST_CHECK_MESSAGE(Hex48(specie::chainstate::ComputeExecutionRoot(ops, specie::consensus::AGG_LAG + 1).data()) ==
                          b3["execution_root"].get_str(),
                      "the release block's execution_root does not match the fold's");

  constexpr uint64_t kTermH = 10'000'000;
  specie::tx::BlockBody b_lo = bb, b_hi = bb;
  b_lo.releases[0].gross = 21249;
  b_hi.releases[0].gross = 21250;
  specie::consensus::ReleaseEffect e_lo{}, e_hi{};
  BOOST_REQUIRE(specie::consensus::CheckRelease(b_lo.releases[0], kTermH, e_lo) ==
                specie::consensus::ReleaseGateError::Ok);
  BOOST_REQUIRE(specie::consensus::CheckRelease(b_hi.releases[0], kTermH, e_hi) ==
                specie::consensus::ReleaseGateError::Ok);
  BOOST_CHECK_EQUAL(e_lo.net, e_hi.net);
  std::vector<specie::chainstate::TransitionOp> o_lo, o_hi;
  BOOST_REQUIRE(specie::chainstate::BuildBlockOps({}, b_lo, kTermH, o_lo));
  BOOST_REQUIRE(specie::chainstate::BuildBlockOps({}, b_hi, kTermH, o_hi));
  BOOST_CHECK_MESSAGE(specie::chainstate::ComputeExecutionRoot(o_lo, kTermH) !=
                          specie::chainstate::ComputeExecutionRoot(o_hi, kTermH),
                      "gross=21249 vs gross=21250 share net=21165 but must yield distinct op-4 execution leaves");
}

BOOST_AUTO_TEST_CASE(the_released_coin_is_derived_from_net) {
  const UniValue k = Load();
  const UniValue& r = k["block_release"]["release"];

  const specie::tx::Word dest = WordFromHex(r["dest"].get_str());
  const specie::tx::Word nf = WordFromHex(r["nf"].get_str());
  const uint64_t net = static_cast<uint64_t>(r["net"].getInt<int64_t>());
  const uint64_t gross = static_cast<uint64_t>(r["gross_debit"].getInt<int64_t>());

  const specie::tx::Word from_net = specie::consensus::DeriveReleasedCoin(net, dest, nf);
  BOOST_CHECK_MESSAGE(from_net == WordFromHex(r["released_coin"].get_str()),
                      "the node's released-coin derivation must reproduce the fold's released_coin from NET");

  const specie::tx::Word from_gross = specie::consensus::DeriveReleasedCoin(gross, dest, nf);
  BOOST_CHECK_MESSAGE(
      from_gross != WordFromHex(r["released_coin"].get_str()),
      "deriving from GROSS produced the same coin — then this vector cannot distinguish the two amounts "
      "and the check above is vacuous");
}

BOOST_AUTO_TEST_CASE(the_replayed_chain_reproduces_every_state_and_bridge_root) {
  const UniValue k = Load();
  const std::filesystem::path dir = std::filesystem::temp_directory_path() / "specie-op4-root-replay";
  std::filesystem::remove_all(dir);

  specie::ledger::CoinState state(dir);
  specie::chainstate::BridgeState bridge;

  const UniValue& coins = k["genesis"]["coins"];
  BOOST_REQUIRE_MESSAGE(coins.isArray() && !coins.empty(), "the vector must declare its genesis coins");
  std::vector<uint8_t> fx;
  const uint32_t n = static_cast<uint32_t>(coins.size());
  for (int i = 0; i < 4; ++i)
    fx.push_back(static_cast<uint8_t>((n >> (8 * i)) & 0xff));
  for (size_t i = 0; i < coins.size(); ++i) {
    fx.push_back(0x00);
    const auto c = Unhex(coins[i].get_str());
    BOOST_REQUIRE_MESSAGE(c.size() == 48, "a genesis coin must be a 48-byte commitment");
    fx.insert(fx.end(), c.begin(), c.end());
  }
  specie::ledger::Word root{};
  std::vector<uint8_t> grec;
  BOOST_REQUIRE(specie::testutil::ApplyEffectsAsPlaced(state, fx, root, grec));
  state.Checkpoint();
  BOOST_REQUIRE_MESSAGE(
      Hex48(root.data()) == k["genesis"]["state_root"].get_str(),
      "the seeded genesis state root does not match the vector — every root below would be built on a "
      "different starting state, so this is checked FIRST rather than discovered as failures later");

  std::vector<const UniValue*> steps;
  std::vector<std::string> tags;
  steps.push_back(&k["block1_register"]);
  tags.emplace_back("block1_register");
  steps.push_back(&k["block2_lock"]);
  tags.emplace_back("block2_lock");
  const UniValue& ramp = k["ramp_noop_blocks"];
  for (size_t i = 0; i < ramp.size(); ++i) {
    steps.push_back(&ramp[i]);
    tags.emplace_back("ramp_noop_blocks[" + std::to_string(i) + "]");
  }
  steps.push_back(&k["block_release"]);
  tags.emplace_back("block_release");

  const uint64_t base_fee = static_cast<uint64_t>(k["base_fee"].getInt<int64_t>());
  std::string release_bridge_root;

  specie::chainstate::CoinbaseMaturityRing ring(static_cast<size_t>(specie::consensus::RING_SLOTS));

  for (size_t i = 0; i < steps.size(); ++i) {
    const UniValue& b = *steps[i];
    const uint64_t h = static_cast<uint64_t>(b["height"].getInt<int>());
    const std::string& tag = tags[i];

    specie::tx::BlockBody bb;
    auto raw_body = Unhex(b["body_hex"].get_str());
    BOOST_REQUIRE_MESSAGE(specie::node::DeserializeProducerBody(raw_body, bb), tag + ": the producer body must parse");

    std::vector<specie::chainstate::TransitionOp> ops;
    BOOST_REQUIRE_MESSAGE(specie::chainstate::BuildBlockOps({}, bb, h, ops), tag + ": BuildBlockOps failed");
    const specie::tx::Word bd = specie::chainstate::ComputeBridgeOpDigest(ops);

    const auto fee_burned = [&](const specie::tx::SpecieTransaction& t) -> uint64_t {
      uint64_t sin = 0, sout = 0;
      for (const auto& in : t.inputs)
        sin += in.amount;
      for (const auto& o : t.outputs)
        sout += o.amount;
      const uint64_t realized = specie_realized_fee(base_fee,
                                                    t.version,
                                                    static_cast<uint32_t>(t.inputs.size()),
                                                    static_cast<uint32_t>(t.outputs.size()));
      const uint64_t sec = specie_sec_fee(h, sin);
      const uint64_t spent = sout + realized + sec;
      return sin > spent ? sin - spent : 0;
    };
    if (tag == "block_release") {
      BOOST_REQUIRE_EQUAL(bb.releases.size(), 1u);
      BOOST_CHECK_EQUAL(bridge.Balance(bb.releases[0].chain_id), 250000u);
      BOOST_CHECK(!bridge.IsNullifierSpent(bb.releases[0].chain_id, bb.releases[0].nf));
    }
    const auto ae = bridge.ApplyBlock(bb, fee_burned, h);
    BOOST_REQUIRE_MESSAGE(ae == specie::chainstate::BridgeState::ApplyError::Ok,
                          tag + ": the bridge ops must apply — the fold accepted this block (ApplyError=" +
                              std::to_string(static_cast<int>(ae)) + ")");
    const std::string got_bridge = Hex48(bridge.BridgeRoot(bd).data());
    BOOST_CHECK_MESSAGE(got_bridge == b["post_bridge_root"].get_str(),
                        tag + ": post_bridge_root does not match the fold's (node " + got_bridge + " vs vector " +
                            b["post_bridge_root"].get_str() + ")");
    if (tag == "block_release") {
      release_bridge_root = got_bridge;
      BOOST_CHECK_MESSAGE(bridge.Balance(bb.releases[0].chain_id) ==
                              static_cast<uint64_t>(b["reserve_balance_after"].getInt<int64_t>()),
                          "reserve after the release: node " + std::to_string(bridge.Balance(bb.releases[0].chain_id)) +
                              " vs vector " + std::to_string(b["reserve_balance_after"].getInt<int64_t>()) +
                              " (the GROSS debit)");
      BOOST_CHECK(bridge.IsNullifierSpent(bb.releases[0].chain_id, bb.releases[0].nf));
    }

    std::vector<uint8_t> effects;
    specie::chainstate::SerializeEffects(ops, effects);
    specie::ledger::Word sr{};
    std::vector<uint8_t> srec;
    BOOST_REQUIRE_MESSAGE(specie::testutil::ApplyEffectsAsPlaced(state, effects, sr, srec),
                          tag + ": the coin-state apply failed");
    state.Checkpoint();
    BOOST_CHECK_MESSAGE(Hex48(sr.data()) == b["post_state_root"].get_str(),
                        tag + ": post_state_root does not match the fold's");

    {
      std::vector<specie::ledger::WordLimbs> coins;
      coins.reserve(bb.coinbase.size());
      for (size_t ci = 0; ci < bb.coinbase.size(); ++ci) {
        specie::tx::Word cw{};
        BOOST_REQUIRE_MESSAGE(specie::tx::CoinbaseCommitment(h,
                                                             static_cast<uint32_t>(ci),
                                                             bb.coinbase[ci].amount,
                                                             bb.coinbase[ci].owner,
                                                             cw),
                              tag + ": the coinbase commitment could not be derived");
        coins.push_back(specie::ledger::WordFromBytes(cw.data()));
      }
      ring.push(ring.slot_of(h), coins);
      uint8_t rb[48];
      specie::ledger::WordToBytes(ring.root().data(), rb);
      const std::string got_ring = Hex48(rb);
      BOOST_CHECK_MESSAGE(got_ring == b["post_ring_root"].get_str(),
                          tag + ": post_ring_root does not match the fold's (node " + got_ring + " vs vector " +
                              b["post_ring_root"].get_str() + ")");
    }
  }

  BOOST_REQUIRE_MESSAGE(!release_bridge_root.empty(), "block_release was not replayed");
  const std::string& final_bridge = release_bridge_root;
  const UniValue& nc = k["block_release"]["negative_control_net_debit"];
  BOOST_CHECK_MESSAGE(
      final_bridge != nc["post_bridge_root"].get_str(),
      "the replayed bridge reproduced the NEGATIVE CONTROL root — the reserve was debited NET instead of "
      "GROSS, which mints the fee from nothing on every release");
  BOOST_CHECK_MESSAGE(nc["post_bridge_root"].get_str() != k["block_release"]["post_bridge_root"].get_str(),
                      "the negative control equals the correct root — the control is vacuous and proves nothing");
}

BOOST_AUTO_TEST_SUITE_END()
