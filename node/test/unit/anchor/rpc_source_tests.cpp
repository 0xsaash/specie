// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the parsing of Bitcoin RPC getblock output used by the anchor daemon, with no network.
// A hand-built verbosity-2 fixture holds a coinbase and a SegWit anchor transaction. Covers txid byte
// order, Merkle branch construction from the ordered txids, and witness stripping so that the hash of
// the raw transaction equals the txid. The parsed proof is fed to a header-chain tracker and must be
// accepted by anchor verification; blocks with no anchor or a bad header are also handled.
// A hostile getblock result with malformed transaction entries must keep every later transaction at
// its true Merkle position, report each anchor transaction once, and never throw.

#include "anchor/anchor.h"
#include "anchor/anchor_verify.h"
#include "anchor/bitcoin_spv.h"
#include "anchor/rpc_source.h"
#include "anchor/spv_chain.h"

#include <arith_uint256.h>
#include <script/script.h>
#include <uint256.h>
#include <univalue.h>
#include <util/strencodings.h>

#include <boost/test/unit_test.hpp>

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

void PushCompact(std::vector<uint8_t>& b, uint64_t n) {
  b.push_back(static_cast<uint8_t>(n));
}

std::vector<uint8_t> LegacyAnchorTx(uint64_t height, const AnchorId& id) {
  const CScript s = EncodeAnchorScript(height, id);
  const std::vector<uint8_t> script(s.begin(), s.end());
  std::vector<uint8_t> tx = {0x02, 0x00, 0x00, 0x00};
  PushCompact(tx, 1);
  tx.insert(tx.end(), 36, 0x00);
  PushCompact(tx, 0);
  tx.insert(tx.end(), {0xff, 0xff, 0xff, 0xff});
  PushCompact(tx, 1);
  tx.insert(tx.end(), 8, 0x00);
  PushCompact(tx, script.size());
  tx.insert(tx.end(), script.begin(), script.end());
  tx.insert(tx.end(), {0x00, 0x00, 0x00, 0x00});
  return tx;
}

std::vector<uint8_t> SegwitWrap(const std::vector<uint8_t>& legacy) {
  std::vector<uint8_t> w(legacy.begin(), legacy.begin() + 4);
  w.insert(w.end(), {0x00, 0x01});
  w.insert(w.end(), legacy.begin() + 4, legacy.end() - 4);
  w.insert(w.end(), {0x01, 0x03, 0xaa, 0xbb, 0xcc});
  w.insert(w.end(), legacy.end() - 4, legacy.end());
  return w;
}

BtcHeader MineRoot(const uint256& prev, const uint256& root, uint32_t time, const uint256& pl) {
  BtcHeader h;
  h.version = 0x20000000;
  h.hashPrev = prev;
  h.merkleRoot = root;
  h.time = time;
  h.bits = kEasyBits;
  h.nonce = 0;
  while (!CheckHeaderPoW(h, pl))
    ++h.nonce;
  return h;
}
UniValue TxObj(const std::string& txid_display, const std::string& hex, const std::string& spk_hex) {
  UniValue spk(UniValue::VOBJ);
  spk.pushKV("hex", spk_hex);
  UniValue o(UniValue::VOBJ);
  o.pushKV("scriptPubKey", spk);
  UniValue vout(UniValue::VARR);
  vout.push_back(o);
  UniValue tx(UniValue::VOBJ);
  tx.pushKV("txid", txid_display);
  tx.pushKV("hex", hex);
  tx.pushKV("vout", vout);
  return tx;
}
}

BOOST_AUTO_TEST_SUITE(rpc_source)

BOOST_AUTO_TEST_CASE(parses_getblock_and_closes_against_tracker) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const uint64_t H = 42;
  const AnchorId R = AId(0xABCD);

  const auto legacy = LegacyAnchorTx(H, R);
  const auto segwit = SegwitWrap(legacy);
  const uint256 txid_a = BtcTxid(legacy);
  const uint256 txid_c = Val(0xC0FFEE);

  const std::vector<uint256> branch = ComputeMerkleBranch({txid_c, txid_a}, 1);
  const uint256 root = MerkleRootFromBranch(txid_a, branch, 1);
  BOOST_REQUIRE(branch.size() == 1 && branch[0] == txid_c);

  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  const BtcHeader hdr = MineRoot(cp.Hash(), root, 1000600, pl);

  const CScript anchor_script = EncodeAnchorScript(H, R);
  UniValue txs(UniValue::VARR);
  txs.push_back(TxObj(txid_c.GetHex(), "00", "51"));
  txs.push_back(TxObj(txid_a.GetHex(), HexStr(segwit), HexStr(anchor_script)));
  UniValue block(UniValue::VOBJ);
  block.pushKV("tx", txs);

  const auto sb = ParseGetBlockResult(block, BtcHeaderToBytes(hdr), 1);
  BOOST_REQUIRE(sb.has_value());
  BOOST_CHECK(sb->header.merkleRoot == root);
  BOOST_CHECK(sb->block_hash == hdr.Hash());
  BOOST_CHECK_EQUAL(sb->height, 1);
  BOOST_REQUIRE_EQUAL(sb->anchors.size(), 1u);

  const auto& fa = sb->anchors[0];
  BOOST_CHECK_EQUAL(fa.anchor.height, H);
  BOOST_CHECK(fa.anchor.id == R);
  BOOST_CHECK(fa.txid == txid_a);
  BOOST_CHECK_EQUAL(fa.merkle_position, 1u);
  BOOST_REQUIRE_EQUAL(fa.merkle_branch.size(), 1u);
  BOOST_CHECK(fa.merkle_branch[0] == txid_c);
  BOOST_CHECK(fa.raw_tx == legacy);
  BOOST_CHECK(BtcTxid(fa.raw_tx) == txid_a);

  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});
  BOOST_REQUIRE(chain.AddHeader(hdr) == SpvHeaderChain::Accept::Accepted);
  const BtcHeader h2 = MineRoot(hdr.Hash(), Val(0x20), 1001200, pl);
  const BtcHeader h3 = MineRoot(h2.Hash(), Val(0x30), 1001800, pl);
  chain.AddHeader(h2);
  chain.AddHeader(h3);

  const auto v =
      VerifyAnchorAgainstChain(chain, fa.anchor, fa.txid, sb->block_hash, fa.merkle_branch, fa.merkle_position, 3);
  BOOST_REQUIRE(v.has_value());
  BOOST_CHECK_EQUAL(v->anchor.height, H);
  BOOST_CHECK_EQUAL(v->btc_depth, 3);
}

BOOST_AUTO_TEST_CASE(handles_no_anchor_and_bad_header) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader hdr = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(7), 1000000, pl);
  UniValue txs(UniValue::VARR);
  txs.push_back(TxObj(Val(0x1).GetHex(), "00", "51"));
  UniValue block(UniValue::VOBJ);
  block.pushKV("tx", txs);
  const auto sb = ParseGetBlockResult(block, BtcHeaderToBytes(hdr), 5);
  BOOST_REQUIRE(sb.has_value());
  BOOST_CHECK(sb->anchors.empty());
  BOOST_CHECK_EQUAL(sb->height, 5);

  BOOST_CHECK(!ParseGetBlockResult(block, std::vector<uint8_t>(40, 0), 5).has_value());
  BOOST_CHECK(!ParseGetBlockResult(block, std::vector<uint8_t>(81, 0), 5).has_value());

  for (const UniValue& junk : {UniValue(UniValue::VARR), UniValue("x"), UniValue(UniValue::VOBJ)}) {
    const auto j = ParseGetBlockResult(junk, BtcHeaderToBytes(hdr), 6);
    BOOST_REQUIRE(j.has_value());
    BOOST_CHECK(j->anchors.empty());
    BOOST_CHECK(j->block_hash == hdr.Hash());
  }
}

BOOST_AUTO_TEST_CASE(malformed_entries_keep_merkle_positions) {
  const auto legacy_a = LegacyAnchorTx(42, AId(0xA));
  const auto legacy_b = LegacyAnchorTx(43, AId(0xB));
  const uint256 txid_a = BtcTxid(legacy_a);
  const uint256 txid_b = BtcTxid(legacy_b);
  const uint256 txid_c = Val(0xC0FFEE);

  UniValue txs(UniValue::VARR);
  txs.push_back(UniValue(17));
  txs.push_back(TxObj(txid_c.GetHex(), "00", "51"));
  {
    UniValue no_txid(UniValue::VOBJ);
    no_txid.pushKV("vout", UniValue(UniValue::VARR));
    txs.push_back(no_txid);
  }
  {
    // Two anchor outputs in one tx: both are reported with the same txid and Merkle proof.
    UniValue tx = TxObj(txid_a.GetHex(), HexStr(legacy_a), HexStr(EncodeAnchorScript(42, AId(0xA))));
    UniValue vout = tx["vout"];
    UniValue spk(UniValue::VOBJ);
    spk.pushKV("hex", HexStr(EncodeAnchorScript(99, AId(0x9))));
    UniValue o(UniValue::VOBJ);
    o.pushKV("scriptPubKey", spk);
    vout.push_back(o);
    UniValue rebuilt(UniValue::VOBJ);
    rebuilt.pushKV("txid", txid_a.GetHex());
    rebuilt.pushKV("hex", HexStr(legacy_a));
    rebuilt.pushKV("vout", vout);
    txs.push_back(rebuilt);
  }
  {
    UniValue tx(UniValue::VOBJ);
    tx.pushKV("txid", txid_b.GetHex());
    UniValue vout(UniValue::VARR);
    vout.push_back(UniValue(3));
    UniValue bad_spk(UniValue::VOBJ);
    bad_spk.pushKV("scriptPubKey", "6a");
    vout.push_back(bad_spk);
    UniValue spk(UniValue::VOBJ);
    spk.pushKV("hex", HexStr(EncodeAnchorScript(43, AId(0xB))));
    UniValue o(UniValue::VOBJ);
    o.pushKV("scriptPubKey", spk);
    vout.push_back(o);
    tx.pushKV("vout", vout);
    txs.push_back(tx);
  }
  UniValue block(UniValue::VOBJ);
  block.pushKV("tx", txs);

  const uint256 pl = PowLimitFor(kEasyBits);
  const std::vector<uint256> ordered = {uint256{}, txid_c, uint256{}, txid_a, txid_b};
  const uint256 root = MerkleRootFromBranch(txid_a, ComputeMerkleBranch(ordered, 3), 3);
  const BtcHeader hdr = MineRoot(Val(0x55), root, 1000000, pl);

  const auto sb = ParseGetBlockResult(block, BtcHeaderToBytes(hdr), 9);
  BOOST_REQUIRE(sb.has_value());
  BOOST_REQUIRE_EQUAL(sb->anchors.size(), 3u);

  const auto& a = sb->anchors[0];
  BOOST_CHECK_EQUAL(a.anchor.height, 42u);
  BOOST_CHECK(a.txid == txid_a);
  BOOST_CHECK_EQUAL(a.merkle_position, 3u);
  BOOST_CHECK(a.raw_tx == legacy_a);
  BOOST_CHECK(VerifyTxInclusion(a.txid, a.merkle_branch, a.merkle_position, hdr.merkleRoot));

  const auto& a2 = sb->anchors[1];
  BOOST_CHECK_EQUAL(a2.anchor.height, 99u);
  BOOST_CHECK(a2.txid == txid_a);
  BOOST_CHECK_EQUAL(a2.merkle_position, 3u);
  BOOST_CHECK(a2.raw_tx == legacy_a);

  const auto& b = sb->anchors[2];
  BOOST_CHECK_EQUAL(b.anchor.height, 43u);
  BOOST_CHECK(b.txid == txid_b);
  BOOST_CHECK_EQUAL(b.merkle_position, 4u);
  BOOST_CHECK_MESSAGE(b.raw_tx.empty(), "a tx with no hex field carries no raw bytes");

  // Filtering by testnet magic ignores all mainnet SPCA anchors.
  const auto sb_test = ParseGetBlockResult(block, BtcHeaderToBytes(hdr), 9, ANCHOR_MAGIC_TESTNET);
  BOOST_REQUIRE(sb_test.has_value());
  BOOST_CHECK(sb_test->anchors.empty());
  BOOST_CHECK(VerifyTxInclusion(b.txid, b.merkle_branch, b.merkle_position, hdr.merkleRoot));
}

BOOST_AUTO_TEST_SUITE_END()
