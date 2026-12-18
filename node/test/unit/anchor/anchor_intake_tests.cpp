// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the node-side re-verification of Bitcoin anchors (NodeVerifyAnchor).
// The node re-runs Bitcoin proof of work, Merkle inclusion and anchor decoding on its own, then
// self-confirms that the anchored root equals id_at(H) using the shared AnchorState logic.
// A synthetic Bitcoin tx carrying an anchor OP_RETURN, in a single-tx block mined at an easy target,
// drives every outcome: Advanced, Conflict, NotYetValidated, NotDeepEnough, AlreadyFinal,
// AwaitingSpecieDepth, BadPoW (including a header above the node's pow limit), NotIncluded and
// NoAnchor. A conflicting anchor never advances the finality floor. The txid of the fixture is pinned.

#include "anchor/anchor.h"
#include "anchor/anchor_verify.h"
#include "anchor/bitcoin_spv.h"

#include <arith_uint256.h>
#include <uint256.h>

#include <boost/test/unit_test.hpp>

#include <optional>

using namespace specie::anchor;
using namespace specie::spv;

namespace {
const uint32_t kEasyBits = 0x2000ffff;
uint256 PowLimitFor(uint32_t bits) {
  arith_uint256 t;
  t.SetCompact(bits);
  return ArithToUint256(t);
}
uint256 Val(uint64_t v) {
  return ArithToUint256(arith_uint256{v});
}
AnchorId AId(uint64_t v) {
  AnchorId r{};
  for (int i = 0; i < 8; ++i)
    r[i] = static_cast<uint8_t>((v >> (8 * i)) & 0xff);
  return r;
}

BtcHeader MineSingleTx(const uint256& txid, const uint256& powlimit) {
  BtcHeader h;
  h.version = 0x20000000;
  h.hashPrev = Val(0xabc);
  h.merkleRoot = txid;
  h.time = 1000000;
  h.bits = kEasyBits;
  h.nonce = 0;
  while (!CheckHeaderPoW(h, powlimit))
    ++h.nonce;
  return h;
}

std::vector<uint8_t> AnchorTx(uint64_t height, const AnchorId& id) {
  const auto payload = EncodeAnchorPayload(height, id);
  std::vector<uint8_t> spk = {0x6a, static_cast<uint8_t>(ANCHOR_PAYLOAD_SIZE)};
  spk.insert(spk.end(), payload.begin(), payload.end());
  std::vector<uint8_t> tx = {0x01, 0x00, 0x00, 0x00};
  tx.push_back(0x01);
  tx.insert(tx.end(), 32, 0x00);
  tx.insert(tx.end(), {0xff, 0xff, 0xff, 0xff});
  tx.push_back(0x00);
  tx.insert(tx.end(), {0xff, 0xff, 0xff, 0xff});
  tx.push_back(0x01);
  tx.insert(tx.end(), 8, 0x00);
  tx.push_back(static_cast<uint8_t>(spk.size()));
  tx.insert(tx.end(), spk.begin(), spk.end());
  tx.insert(tx.end(), {0x00, 0x00, 0x00, 0x00});
  return tx;
}

AnchorState::IdAtFn OracleAt(uint64_t at_height, std::optional<AnchorId> id) {
  return [at_height, id](uint64_t H) -> std::optional<AnchorId> { return (H == at_height) ? id : std::nullopt; };
}
}

BOOST_AUTO_TEST_SUITE(anchor_intake)

BOOST_AUTO_TEST_CASE(advances_on_self_confirmed_anchor) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const AnchorId R = AId(0xF00D);
  const auto tx = AnchorTx(100, R);
  const uint256 txid = BtcTxid(tx);
  const BtcHeader hdr = MineSingleTx(txid, pl);

  const auto res = NodeVerifyAnchor(hdr, tx, {}, 0, 6, pl, 0, 1000, 6, OracleAt(100, R));
  BOOST_CHECK(res.status == IntakeStatus::Advanced);
  BOOST_CHECK_EQUAL(res.anchor.height, 100u);
  BOOST_CHECK(res.anchor.id == R);
}

BOOST_AUTO_TEST_CASE(conflict_never_advances) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const AnchorId R = AId(0xF00D);
  const auto tx = AnchorTx(100, R);
  const BtcHeader hdr = MineSingleTx(BtcTxid(tx), pl);

  const auto res = NodeVerifyAnchor(hdr, tx, {}, 0, 6, pl, 0, 1000000, 6, OracleAt(100, AId(0xBEEF)));
  BOOST_CHECK(res.status == IntakeStatus::Conflict);
}

BOOST_AUTO_TEST_CASE(not_yet_validated_when_chain_too_short) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const auto tx = AnchorTx(100, AId(0xF00D));
  const BtcHeader hdr = MineSingleTx(BtcTxid(tx), pl);
  const auto res = NodeVerifyAnchor(hdr, tx, {}, 0, 6, pl, 0, 1000000, 6, OracleAt(100, std::nullopt));
  BOOST_CHECK(res.status == IntakeStatus::NotYetValidated);
}

BOOST_AUTO_TEST_CASE(depth_and_floor_gates) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const AnchorId R = AId(0xF00D);
  const auto tx = AnchorTx(100, R);
  const BtcHeader hdr = MineSingleTx(BtcTxid(tx), pl);

  BOOST_CHECK(NodeVerifyAnchor(hdr, tx, {}, 0, 5, pl, 0, 1000000, 6, OracleAt(100, R)).status ==
              IntakeStatus::NotDeepEnough);
  BOOST_CHECK(NodeVerifyAnchor(hdr, tx, {}, 0, 6, pl, 100, 1000000, 6, OracleAt(100, R)).status ==
              IntakeStatus::AlreadyFinal);
  BOOST_CHECK(NodeVerifyAnchor(hdr, tx, {}, 0, 6, pl, 99, 1000000, 6, OracleAt(100, R)).status ==
              IntakeStatus::Advanced);
}

// spec: rule:btcfinality
BOOST_AUTO_TEST_CASE(specie_depth_gate_through_intake) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const AnchorId R = AId(0xF00D);
  const auto tx = AnchorTx(100, R);
  const BtcHeader hdr = MineSingleTx(BtcTxid(tx), pl);
  const uint64_t k = static_cast<uint64_t>(ANCHOR_SPECIE_FINALIZATION_DEPTH);

  const auto waiting = NodeVerifyAnchor(hdr, tx, {}, 0, 6, pl, 0, 100 + k - 1, 6, OracleAt(100, R));
  BOOST_CHECK(waiting.status == IntakeStatus::AwaitingSpecieDepth);
  BOOST_CHECK_EQUAL(waiting.anchor.height, 100u);
  BOOST_CHECK(NodeVerifyAnchor(hdr, tx, {}, 0, 6, pl, 0, 100 + k, 6, OracleAt(100, R)).status ==
              IntakeStatus::Advanced);
  BOOST_CHECK(NodeVerifyAnchor(hdr, tx, {}, 0, 6, pl, 0, 50, 6, OracleAt(100, R)).status ==
              IntakeStatus::AwaitingSpecieDepth);
}

BOOST_AUTO_TEST_CASE(rejects_bad_pow_and_bad_inclusion_and_no_anchor) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const AnchorId R = AId(0xF00D);
  const auto tx = AnchorTx(100, R);
  const uint256 txid = BtcTxid(tx);
  BtcHeader hdr = MineSingleTx(txid, pl);

  BtcHeader bad = hdr;
  bad.nonce ^= 1;
  BOOST_CHECK(NodeVerifyAnchor(bad, tx, {}, 0, 6, pl, 0, 1000000, 6, OracleAt(100, R)).status == IntakeStatus::BadPoW);
  // The header meets its own easy bits, but the node checks against a stricter pow limit.
  BOOST_CHECK(NodeVerifyAnchor(hdr, tx, {}, 0, 6, PowLimitFor(0x1f00ffff), 0, 1000000, 6, OracleAt(100, R)).status ==
              IntakeStatus::BadPoW);

  const std::vector<uint256> wrong_branch = {Val(0x1234)};
  BOOST_CHECK(NodeVerifyAnchor(hdr, tx, wrong_branch, 0, 6, pl, 0, 1000000, 6, OracleAt(100, R)).status ==
              IntakeStatus::NotIncluded);

  const std::vector<uint8_t> plain = {0xaa, 0xbb, 0xcc, 0xdd};
  const BtcHeader hdr2 = MineSingleTx(BtcTxid(plain), pl);
  BOOST_CHECK(NodeVerifyAnchor(hdr2, plain, {}, 0, 6, pl, 0, 1000000, 6, OracleAt(100, R)).status ==
              IntakeStatus::NoAnchor);
}

BOOST_AUTO_TEST_CASE(txid_and_decode_helpers) {
  const auto tx = AnchorTx(777, AId(0xCAFE));
  BOOST_CHECK_EQUAL(BtcTxid(tx).GetHex(), "91cabb9ff3da586656edca87c4ca665a0042caa03c76f9beeb0ef5443b589ec2");
  const auto a = DecodeAnchorFromBtcTx(tx);
  BOOST_REQUIRE(a.has_value());
  BOOST_CHECK_EQUAL(a->height, 777u);
  BOOST_CHECK(a->id == AId(0xCAFE));
  BOOST_CHECK(!DecodeAnchorFromBtcTx({0x00, 0x11, 0x22}).has_value());
}

BOOST_AUTO_TEST_CASE(strip_witness_recovers_legacy_txid) {
  std::vector<uint8_t> legacy = {0x02, 0x00, 0x00, 0x00, 0x01};
  for (int i = 0; i < 36; ++i)
    legacy.push_back(static_cast<uint8_t>(i + 1));
  legacy.push_back(0x00);
  legacy.insert(legacy.end(), {0xff, 0xff, 0xff, 0xff});
  legacy.push_back(0x01);
  legacy.insert(legacy.end(), {0, 0, 0, 0, 0, 0, 0, 0});
  legacy.insert(legacy.end(), {0x02, 0x6a, 0x00});
  legacy.insert(legacy.end(), {0x00, 0x00, 0x00, 0x00});
  const uint256 txid = BtcTxid(legacy);

  BOOST_CHECK(StripWitness(legacy) == legacy);

  std::vector<uint8_t> segwit(legacy.begin(), legacy.begin() + 4);
  segwit.insert(segwit.end(), {0x00, 0x01});
  segwit.insert(segwit.end(), legacy.begin() + 4, legacy.end() - 4);
  segwit.insert(segwit.end(), {0x01, 0x03, 0xaa, 0xbb, 0xcc});
  segwit.insert(segwit.end(), legacy.end() - 4, legacy.end());

  const auto stripped = StripWitness(segwit);
  BOOST_CHECK(stripped == legacy);
  BOOST_CHECK(BtcTxid(stripped) == txid);
}

BOOST_AUTO_TEST_CASE(multi_anchor_tx_detects_later_conflict_and_ignores_other_network_magic) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const AnchorId ok_id = AId(0x1111);
  const AnchorId bad_id = AId(0x2222);

  // Build a legacy tx carrying two mainnet anchor outputs: output 0 matches height 100, output 1
  // conflicts at height 101.
  const auto p0 = EncodeAnchorPayload(100, ok_id, ANCHOR_MAGIC_MAINNET);
  const auto p1 = EncodeAnchorPayload(101, bad_id, ANCHOR_MAGIC_MAINNET);
  std::vector<uint8_t> tx = {0x02, 0x00, 0x00, 0x00, 0x01};
  tx.insert(tx.end(), 36, 0x01);
  tx.push_back(0x00);
  tx.insert(tx.end(), {0xff, 0xff, 0xff, 0xff});
  tx.push_back(0x02);  // two outputs
  for (const auto* p : {&p0, &p1}) {
    tx.insert(tx.end(), 8, 0x00);
    tx.push_back(static_cast<uint8_t>(2 + p->size()));
    tx.push_back(0x6a);
    tx.push_back(static_cast<uint8_t>(p->size()));
    tx.insert(tx.end(), p->begin(), p->end());
  }
  tx.insert(tx.end(), 4, 0x00);

  const auto decoded = DecodeAnchorsFromBtcTx(tx, ANCHOR_MAGIC_MAINNET);
  BOOST_REQUIRE_EQUAL(decoded.size(), 2u);
  BOOST_CHECK_EQUAL(decoded[0].height, 100u);
  BOOST_CHECK_EQUAL(decoded[1].height, 101u);

  const BtcHeader hdr = MineSingleTx(BtcTxid(tx), pl);
  auto oracle = [&](uint64_t h) -> std::optional<AnchorId> {
    if (h == 100 || h == 101)
      return ok_id;
    return std::nullopt;
  };
  const auto results = NodeVerifyAnchors(hdr, tx, {}, 0, 6, pl, 0, 200, 6, oracle, ANCHOR_MAGIC_MAINNET);
  BOOST_REQUIRE_EQUAL(results.size(), 2u);
  BOOST_CHECK(results[0].status == IntakeStatus::Advanced);
  BOOST_CHECK(results[1].status == IntakeStatus::Conflict);

  const auto summary = NodeVerifyAnchor(hdr, tx, {}, 0, 6, pl, 0, 200, 6, oracle, ANCHOR_MAGIC_MAINNET);
  BOOST_CHECK(summary.status == IntakeStatus::Conflict);
  BOOST_CHECK_EQUAL(summary.anchor.height, 101u);

  // Under testnet magic, mainnet outputs are ignored (NoAnchor, never Conflict).
  const auto foreign = NodeVerifyAnchor(hdr, tx, {}, 0, 6, pl, 0, 200, 6, oracle, ANCHOR_MAGIC_TESTNET);
  BOOST_CHECK(foreign.status == IntakeStatus::NoAnchor);
}

BOOST_AUTO_TEST_CASE(rejects_inputless_and_64_byte_pseudo_txs) {
  const auto payload = EncodeAnchorPayload(50, AId(0x4242), ANCHOR_MAGIC_MAINNET);
  // Input-less (vin_count == 0) pseudo-tx whose exact length is 64 bytes (4 + 1 + 1 + 8 + 1 + 47 + 2 != 64;
  // check both a 66-byte vin_count=0 tx with locktime and a 64-byte truncated pseudo-tx).
  std::vector<uint8_t> no_inputs = {0x01, 0x00, 0x00, 0x00, 0x00, 0x01};
  no_inputs.insert(no_inputs.end(), 8, 0x00);
  no_inputs.push_back(static_cast<uint8_t>(2 + payload.size()));
  no_inputs.push_back(0x6a);
  no_inputs.push_back(static_cast<uint8_t>(payload.size()));
  no_inputs.insert(no_inputs.end(), payload.begin(), payload.end());
  no_inputs.insert(no_inputs.end(), 4, 0x00);
  BOOST_CHECK(DecodeAnchorsFromBtcTx(no_inputs, ANCHOR_MAGIC_MAINNET).empty());

  std::vector<uint8_t> pseudo64(no_inputs.begin(), no_inputs.begin() + 64);
  BOOST_REQUIRE_EQUAL(pseudo64.size(), 64u);
  BOOST_CHECK(DecodeAnchorsFromBtcTx(pseudo64, ANCHOR_MAGIC_MAINNET).empty());
}

BOOST_AUTO_TEST_SUITE_END()
