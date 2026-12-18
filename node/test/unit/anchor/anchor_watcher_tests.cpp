// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the pure logic of Bitcoin anchoring.
// Covers extracting anchors from a Bitcoin `getblock 2` JSON result and the finality-floor
// self-confirmation state machine. No live Bitcoin node is used: the tests feed crafted JSON and a
// mock id_at callback. Extraction must skip malformed transactions and outputs without losing the
// anchors after them; the successor-depth gate must hold when the tip is below the anchored height.

#include "anchor/anchor.h"
#include "anchor/anchor_watcher.h"

#include <script/script.h>
#include <uint256.h>
#include <univalue.h>
#include <util/strencodings.h>

#include <boost/test/unit_test.hpp>

#include <optional>
#include <string>

using namespace specie::anchor;

namespace {
AnchorId Id(uint8_t fill) {
  AnchorId r{};
  for (int i = 0; i < 32; ++i)
    r[i] = static_cast<uint8_t>(fill + i);
  return r;
}

UniValue MakeBlock(int64_t height, int64_t confs, uint64_t H, const AnchorId& R, int outs, int anchor_idx) {
  UniValue block(UniValue::VOBJ);
  block.pushKV("height", height);
  block.pushKV("confirmations", confs);
  UniValue txs(UniValue::VARR);
  UniValue tx(UniValue::VOBJ);
  tx.pushKV("txid", std::string(64, 'a'));
  UniValue vout(UniValue::VARR);
  for (int i = 0; i < outs; ++i) {
    UniValue o(UniValue::VOBJ);
    UniValue spk(UniValue::VOBJ);
    const CScript s = (i == anchor_idx) ? EncodeAnchorScript(H, R)
                                        : CScript() << OP_DUP << OP_HASH160 << std::vector<uint8_t>(20, 0x11)
                                                    << OP_EQUALVERIFY << OP_CHECKSIG;
    spk.pushKV("hex", HexStr(s));
    o.pushKV("scriptPubKey", spk);
    vout.push_back(o);
  }
  tx.pushKV("vout", vout);
  txs.push_back(tx);
  block.pushKV("tx", txs);
  return block;
}
}

BOOST_AUTO_TEST_SUITE(anchor_watcher)

BOOST_AUTO_TEST_CASE(extract_from_block) {
  const uint64_t H = 123456;
  const AnchorId R = Id(0x50);
  const UniValue block = MakeBlock(800000, 10, H, R, 3, 1);

  const auto found = ExtractAnchorsFromBlock(block);
  BOOST_REQUIRE_MESSAGE(found.size() == 1, "exactly one anchor extracted from the block");
  BOOST_CHECK_EQUAL(found[0].anchor.height, H);
  BOOST_CHECK(found[0].anchor.id == R);
  BOOST_CHECK_EQUAL(found[0].btc_height, 800000);
  BOOST_CHECK_EQUAL(found[0].confirmations, 10);
}

// The RPC txid is display (big-endian) hex; the extracted txid is in internal byte order, so its
// GetHex() gives back the RPC string and its first internal byte is the last display byte.
BOOST_AUTO_TEST_CASE(extracted_txid_is_in_internal_byte_order) {
  const std::string display = "91cabb9f00112233445566778899aabbccddeeff0123456789abcdef01239ec2";
  UniValue block = MakeBlock(800000, 10, 7, Id(0x51), 1, 0);
  UniValue txs = block["tx"];
  UniValue tx = txs[0];
  tx.pushKV("txid", display);
  UniValue one(UniValue::VARR);
  one.push_back(tx);
  block.pushKV("tx", one);
  const auto found = ExtractAnchorsFromBlock(block);
  BOOST_REQUIRE_EQUAL(found.size(), 1u);
  BOOST_CHECK_EQUAL(found[0].btc_txid.GetHex(), display);
  BOOST_CHECK_EQUAL(found[0].btc_txid.begin()[0], 0xc2);
  BOOST_CHECK_EQUAL(found[0].btc_txid.begin()[31], 0x91);
  BOOST_CHECK(found[0].btc_txid == uint256::FromHex(display).value());
}

BOOST_AUTO_TEST_CASE(extract_skips_non_anchor_blocks) {
  const UniValue block = MakeBlock(1, 1, 1, Id(0), 2, -1);
  BOOST_CHECK(ExtractAnchorsFromBlock(block).empty());
  BOOST_CHECK(ExtractAnchorsFromBlock(UniValue(UniValue::VOBJ)).empty());
  BOOST_CHECK(ExtractAnchorsFromBlock(UniValue(UniValue::VARR)).empty());
  BOOST_CHECK(ExtractAnchorsFromBlock(UniValue("not a block")).empty());
}

BOOST_AUTO_TEST_CASE(extract_skips_malformed_entries_and_keeps_every_anchor) {
  UniValue block(UniValue::VOBJ);
  block.pushKV("height", 900);
  block.pushKV("confirmations", 7);
  UniValue txs(UniValue::VARR);
  txs.push_back(UniValue(42));
  {
    UniValue tx(UniValue::VOBJ);
    tx.pushKV("txid", std::string(64, 'b'));
    tx.pushKV("vout", "not an array");
    txs.push_back(tx);
  }
  {
    UniValue tx(UniValue::VOBJ);
    tx.pushKV("txid", std::string(64, 'c'));
    UniValue vout(UniValue::VARR);
    vout.push_back(UniValue(7));
    UniValue no_spk(UniValue::VOBJ);
    no_spk.pushKV("value", 0);
    vout.push_back(no_spk);
    UniValue spk_num(UniValue::VOBJ);
    UniValue spk_inner(UniValue::VOBJ);
    spk_inner.pushKV("hex", 5);
    spk_num.pushKV("scriptPubKey", spk_inner);
    vout.push_back(spk_num);
    UniValue good(UniValue::VOBJ);
    UniValue good_spk(UniValue::VOBJ);
    good_spk.pushKV("hex", HexStr(EncodeAnchorScript(11, Id(0x10))));
    good.pushKV("scriptPubKey", good_spk);
    vout.push_back(good);
    tx.pushKV("vout", vout);
    txs.push_back(tx);
  }
  {
    UniValue tx(UniValue::VOBJ);
    tx.pushKV("txid", std::string(64, 'd'));
    UniValue vout(UniValue::VARR);
    UniValue good(UniValue::VOBJ);
    UniValue good_spk(UniValue::VOBJ);
    good_spk.pushKV("hex", HexStr(EncodeAnchorScript(22, Id(0x20))));
    good.pushKV("scriptPubKey", good_spk);
    vout.push_back(good);
    tx.pushKV("vout", vout);
    txs.push_back(tx);
  }
  block.pushKV("tx", txs);

  const auto found = ExtractAnchorsFromBlock(block);
  BOOST_REQUIRE_EQUAL(found.size(), 2u);
  BOOST_CHECK_EQUAL(found[0].anchor.height, 11u);
  BOOST_CHECK(found[0].anchor.id == Id(0x10));
  BOOST_CHECK_EQUAL(found[1].anchor.height, 22u);
  BOOST_CHECK(found[1].anchor.id == Id(0x20));
  for (const auto& f : found) {
    BOOST_CHECK_EQUAL(f.btc_height, 900);
    BOOST_CHECK_EQUAL(f.confirmations, 7);
  }
}

BOOST_AUTO_TEST_CASE(finality_floor_self_confirmation) {
  const AnchorId R100 = Id(0x11);
  AnchorState::IdAtFn id_at = [&](uint64_t h) -> std::optional<AnchorId> {
    if (h == 100)
      return R100;
    return std::nullopt;
  };
  AnchorState st(0, 6);

  auto mk = [](uint64_t H, const AnchorId& R, int confs) { return ObservedAnchor{Anchor{H, R}, uint256{}, 0, confs}; };

  BOOST_CHECK(st.Observe(mk(100, R100, 6), id_at, 106) == Ingest::Advanced);
  BOOST_CHECK_EQUAL(st.FinalityFloor(), 100u);

  BOOST_CHECK(st.Observe(mk(100, R100, 20), id_at, 200) == Ingest::AlreadyFinal);
  BOOST_CHECK_EQUAL(st.FinalityFloor(), 100u);

  BOOST_CHECK(st.Observe(mk(200, Id(0x22), 10), id_at, 300) == Ingest::NotYetValidated);
  BOOST_CHECK_EQUAL(st.FinalityFloor(), 100u);

  BOOST_CHECK(!st.ReorgAllowedTo(99));
  BOOST_CHECK(st.ReorgAllowedTo(100));
  BOOST_CHECK(st.ReorgAllowedTo(150));
}

BOOST_AUTO_TEST_CASE(finality_rejects_shallow_and_conflicting) {
  const AnchorId R = Id(0x33);
  AnchorState::IdAtFn id_at = [&](uint64_t h) -> std::optional<AnchorId> {
    return (h == 500) ? std::optional<AnchorId>(R) : std::nullopt;
  };
  AnchorState st(0, 6);

  BOOST_CHECK(st.Observe(ObservedAnchor{Anchor{500, R}, {}, 0, 3}, id_at, 600) == Ingest::NotDeepEnough);
  BOOST_CHECK_EQUAL(st.FinalityFloor(), 0u);

  BOOST_CHECK(st.Observe(ObservedAnchor{Anchor{500, Id(0x99)}, {}, 0, 100}, id_at, 600) == Ingest::Conflict);
  BOOST_CHECK_EQUAL(st.FinalityFloor(), 0u);

  BOOST_CHECK(st.Observe(ObservedAnchor{Anchor{500, R}, {}, 0, 6}, id_at, 506) == Ingest::Advanced);
  BOOST_CHECK_EQUAL(st.FinalityFloor(), 500u);
}

// spec: rule:btcfinality
BOOST_AUTO_TEST_CASE(specie_successor_depth_gate) {
  const uint64_t H = 100;
  const AnchorId R = Id(0x44);
  AnchorState::IdAtFn id_at = [&](uint64_t h) -> std::optional<AnchorId> {
    return (h == H) ? std::optional<AnchorId>(R) : std::nullopt;
  };
  const uint64_t k = static_cast<uint64_t>(ANCHOR_SPECIE_FINALIZATION_DEPTH);
  auto obs = [&](int confs) { return ObservedAnchor{Anchor{H, R}, uint256{}, 0, confs}; };

  {
    AnchorState st(0, 6);
    BOOST_CHECK(st.Observe(obs(6), id_at, H + k) == Ingest::Advanced);
    BOOST_CHECK_EQUAL(st.FinalityFloor(), H);
  }

  {
    AnchorState st(0, 6);
    BOOST_CHECK(st.Observe(obs(6), id_at, H + k - 1) == Ingest::AwaitingSpecieDepth);
    BOOST_CHECK_EQUAL(st.FinalityFloor(), 0u);
  }

  {
    AnchorState st(0, 6);
    BOOST_CHECK(st.Observe(obs(6), id_at, H + 10000) == Ingest::Advanced);
    BOOST_CHECK_EQUAL(st.FinalityFloor(), H);
  }

  {
    AnchorState st(0, 6);
    BOOST_CHECK(st.Observe(ObservedAnchor{Anchor{H, Id(0x99)}, {}, 0, 6}, id_at, H + k - 1) == Ingest::Conflict);
    BOOST_CHECK_EQUAL(st.FinalityFloor(), 0u);
  }

  {
    AnchorState st(0, 6);
    BOOST_CHECK(st.Observe(obs(6), id_at, H + k - 1) == Ingest::AwaitingSpecieDepth);
    BOOST_CHECK(st.Observe(obs(6), id_at, H + k) == Ingest::Advanced);
    BOOST_CHECK_EQUAL(st.FinalityFloor(), H);
  }
}

// spec: rule:btcfinality
BOOST_AUTO_TEST_CASE(successor_depth_gate_holds_when_the_tip_is_below_the_anchor) {
  const uint64_t H = 1000;
  const AnchorId R = Id(0x66);
  AnchorState::IdAtFn id_at = [&](uint64_t h) -> std::optional<AnchorId> {
    return (h == H) ? std::optional<AnchorId>(R) : std::nullopt;
  };
  AnchorState st(0, 6);
  const ObservedAnchor o{Anchor{H, R}, uint256{}, 0, 6};
  BOOST_CHECK(st.Observe(o, id_at, 500) == Ingest::AwaitingSpecieDepth);
  BOOST_CHECK(st.Observe(o, id_at, H - 1) == Ingest::AwaitingSpecieDepth);
  BOOST_CHECK(st.Observe(o, id_at, H) == Ingest::AwaitingSpecieDepth);
  BOOST_CHECK_EQUAL(st.FinalityFloor(), 0u);
}

BOOST_AUTO_TEST_CASE(conflict_at_a_finalized_height_still_alerts) {
  const AnchorId ours = Id(0x55);
  AnchorState::IdAtFn id_at = [&](uint64_t h) -> std::optional<AnchorId> {
    return (h == 100) ? std::optional<AnchorId>(ours) : std::nullopt;
  };
  AnchorState st(100, 6);
  auto at100 = [](const AnchorId& R, int confs) { return ObservedAnchor{Anchor{100, R}, uint256{}, 0, confs}; };

  BOOST_CHECK(st.Observe(at100(Id(0x99), 10), id_at, 1000) == Ingest::Conflict);
  BOOST_CHECK_EQUAL(st.FinalityFloor(), 100u);
  BOOST_CHECK(st.Observe(at100(ours, 10), id_at, 1000) == Ingest::AlreadyFinal);
  // Below-floor anchors whose confirmation depth is not yet visible return NotDeepEnough (retryable)
  // rather than AlreadyFinal so the sidecar does not retire a conflicting anchor prematurely.
  BOOST_CHECK(st.Observe(at100(Id(0x99), 3), id_at, 1000) == Ingest::NotDeepEnough);
  BOOST_CHECK(st.Observe(at100(Id(0x99), 6), id_at, 1000) == Ingest::Conflict);
  BOOST_CHECK(st.Observe(at100(Id(0x99), 5), id_at, 1000) == Ingest::NotDeepEnough);
  BOOST_CHECK(st.Observe(ObservedAnchor{Anchor{50, Id(0x99)}, uint256{}, 0, 10}, id_at, 1000) == Ingest::AlreadyFinal);
  BOOST_CHECK_EQUAL(st.FinalityFloor(), 100u);
}

BOOST_AUTO_TEST_SUITE_END()
