// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests EsploraSource, the Esplora REST anchor source, against a mock fetcher with canned
// responses. The fixtures cover tip height, block header, paged transaction lists with a coinbase
// and a SegWit anchor transaction, the Merkle proof and raw hex. Checks that the produced block
// carries the anchor with a proof folding to the header's Merkle root, that large blocks are
// scanned fully without requesting past the end, that impossible, negative or missing transaction
// counts are refused while a count equal to the scan cap is accepted, that a bad header yields no
// block, and that non-hex or uppercase block hashes and txids from a hostile source are rejected
// before they can reach a request URL.

#include "anchor/anchor.h"
#include "anchor/bitcoin_spv.h"
#include "anchor/esplora_source.h"

#include <arith_uint256.h>
#include <script/script.h>
#include <uint256.h>
#include <util/strencodings.h>

#include <boost/test/unit_test.hpp>

#include <map>
#include <string>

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
std::vector<uint8_t> SegwitWrap(const std::vector<uint8_t>& l) {
  std::vector<uint8_t> w(l.begin(), l.begin() + 4);
  w.insert(w.end(), {0x00, 0x01});
  w.insert(w.end(), l.begin() + 4, l.end() - 4);
  w.insert(w.end(), {0x01, 0x03, 0xaa, 0xbb, 0xcc});
  w.insert(w.end(), l.end() - 4, l.end());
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
}

BOOST_AUTO_TEST_SUITE(esplora_source)

BOOST_AUTO_TEST_CASE(fetches_and_parses_anchor_block) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const uint64_t H = 42;
  const AnchorId R = AId(0xABCD);

  const auto legacy = LegacyAnchorTx(H, R);
  const auto segwit = SegwitWrap(legacy);
  const uint256 txid_a = BtcTxid(legacy);
  const uint256 txid_c = Val(0xC0FFEE);
  const std::vector<uint256> branch = ComputeMerkleBranch({txid_c, txid_a}, 1);
  const uint256 root = MerkleRootFromBranch(txid_a, branch, 1);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  const BtcHeader hdr = MineRoot(cp.Hash(), root, 1000600, pl);
  const std::string bhash = hdr.Hash().GetHex();
  const CScript anchor_script = EncodeAnchorScript(H, R);

  std::map<std::string, std::string> rsp = {
      {"/blocks/tip/height", "1\n"},
      {"/block-height/1", bhash + "\n"},
      {"/block/" + bhash, "{\"tx_count\":2}"},
      {"/block/" + bhash + "/header", HexStr(BtcHeaderToBytes(hdr))},
      {"/block/" + bhash + "/txs/0",
       "[{\"txid\":\"" + txid_c.GetHex() +
           "\",\"vout\":[{\"scriptpubkey\":\"51\"}]},"
           "{\"txid\":\"" +
           txid_a.GetHex() + "\",\"vout\":[{\"scriptpubkey\":\"" + HexStr(anchor_script) + "\"}]}]"},
      {"/tx/" + txid_a.GetHex() + "/merkle-proof", "{\"pos\":1,\"merkle\":[\"" + txid_c.GetHex() + "\"]}"},
      {"/tx/" + txid_a.GetHex() + "/hex", HexStr(segwit)},
  };
  auto fetch = [&rsp](const std::string& path) -> std::string {
    auto it = rsp.find(path);
    if (it == rsp.end())
      throw std::runtime_error("unexpected path " + path);
    return it->second;
  };

  EsploraSource src(fetch, 100);
  BOOST_CHECK_EQUAL(src.GetTipHeight(), 1);

  const auto sb = src.GetBlock(1);
  BOOST_REQUIRE(sb.has_value());
  BOOST_CHECK(sb->block_hash == hdr.Hash());
  BOOST_CHECK(sb->header.merkleRoot == root);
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
  BOOST_CHECK(VerifyTxInclusion(fa.txid, fa.merkle_branch, fa.merkle_position, sb->header.merkleRoot));

  EsploraSource at_cap(fetch, 2);
  const auto sb_cap = at_cap.GetBlock(1);
  BOOST_REQUIRE_MESSAGE(sb_cap.has_value(), "a tx_count equal to the scan cap is scanned");
  BOOST_CHECK_EQUAL(sb_cap->anchors.size(), 1u);
  EsploraSource below_cap(fetch, 1);
  BOOST_CHECK_THROW(below_cap.GetBlock(1), std::runtime_error);

  EsploraSource headers_only(fetch, 0);
  const auto sb2 = headers_only.GetBlock(1);
  BOOST_REQUIRE(sb2.has_value());
  BOOST_CHECK(sb2->anchors.empty());
  BOOST_CHECK(sb2->block_hash == hdr.Hash());
}

BOOST_AUTO_TEST_CASE(scans_a_large_block_to_the_end_without_probing_past_it) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const uint64_t H = 4242;
  const AnchorId R = AId(0xBEEF);

  constexpr size_t kNTx = 300;
  constexpr size_t kAnchorAt = 275;
  static_assert(kNTx % 25 == 0 && kAnchorAt > 200);

  const auto legacy = LegacyAnchorTx(H, R);
  const auto segwit = SegwitWrap(legacy);
  const uint256 txid_a = BtcTxid(legacy);

  std::vector<uint256> txids;
  for (size_t i = 0; i < kNTx; ++i)
    txids.push_back(i == kAnchorAt ? txid_a : Val(0x30000 + i));
  const auto branch = ComputeMerkleBranch(txids, kAnchorAt);
  const uint256 root = MerkleRootFromBranch(txid_a, branch, kAnchorAt);

  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  const BtcHeader hdr = MineRoot(cp.Hash(), root, 1000600, pl);
  const std::string bhash = hdr.Hash().GetHex();
  const CScript anchor_script = EncodeAnchorScript(H, R);

  std::map<std::string, std::string> rsp = {
      {"/blocks/tip/height", "1\n"},
      {"/block-height/1", bhash + "\n"},
      {"/block/" + bhash, "{\"tx_count\":" + std::to_string(kNTx) + "}"},
      {"/block/" + bhash + "/header", HexStr(BtcHeaderToBytes(hdr))},
      {"/tx/" + txid_a.GetHex() + "/hex", HexStr(segwit)},
  };
  {
    std::string b = "[";
    for (size_t i = 0; i < branch.size(); ++i)
      b += (i ? ",\"" : "\"") + branch[i].GetHex() + "\"";
    b += "]";
    rsp["/tx/" + txid_a.GetHex() + "/merkle-proof"] =
        "{\"pos\":" + std::to_string(kAnchorAt) + ",\"merkle\":" + b + "}";
  }
  for (size_t off = 0; off < kNTx; off += 25) {
    std::string page = "[";
    for (size_t k = off; k < off + 25; ++k) {
      if (k > off)
        page += ",";
      page += "{\"txid\":\"" + txids[k].GetHex() + "\",\"vout\":[{\"scriptpubkey\":\"" +
              (k == kAnchorAt ? HexStr(anchor_script) : std::string("51")) + "\"}]}";
    }
    rsp["/block/" + bhash + "/txs/" + std::to_string(off)] = page + "]";
  }

  size_t requests = 0;
  auto fetch = [&rsp, &requests](const std::string& path) -> std::string {
    ++requests;
    auto it = rsp.find(path);
    if (it == rsp.end())
      throw std::runtime_error("REQUESTED PAST THE END OF THE BLOCK: " + path);
    return it->second;
  };

  EsploraSource src(fetch);
  const auto sb = src.GetBlock(1);
  BOOST_REQUIRE_MESSAGE(sb.has_value(), "a 300-tx block must fetch cleanly, not throw on an end probe");
  BOOST_REQUIRE_MESSAGE(sb->anchors.size() == 1u,
                        "the anchor at tx " << kAnchorAt
                                            << " must be FOUND — beyond the old 200-tx cap, which reported "
                                               "such a block as carrying no anchors at all");
  const auto& fa = sb->anchors[0];
  BOOST_CHECK_EQUAL(fa.anchor.height, H);
  BOOST_CHECK(fa.anchor.id == R);
  BOOST_CHECK_EQUAL(fa.merkle_position, kAnchorAt);
  BOOST_CHECK_MESSAGE(VerifyTxInclusion(fa.txid, fa.merkle_branch, fa.merkle_position, sb->header.merkleRoot),
                      "and its proof must fold to the header's committed root");
  BOOST_CHECK_MESSAGE(requests == 17, "expected 17 requests for a 300-tx block, got " << requests);
}

BOOST_AUTO_TEST_CASE(refuses_a_block_claiming_an_impossible_tx_count) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  const BtcHeader hdr = MineRoot(cp.Hash(), Val(0x1234), 1000600, pl);
  const std::string bhash = hdr.Hash().GetHex();

  std::map<std::string, std::string> rsp = {
      {"/block-height/1", bhash + "\n"},
      {"/block/" + bhash, "{\"tx_count\":900000000}"},
      {"/block/" + bhash + "/header", HexStr(BtcHeaderToBytes(hdr))},
  };
  auto fetch = [&rsp](const std::string& path) -> std::string {
    auto it = rsp.find(path);
    if (it == rsp.end())
      throw std::runtime_error("unexpected path " + path);
    return it->second;
  };

  EsploraSource src(fetch);
  BOOST_CHECK_THROW(src.GetBlock(1), std::runtime_error);

  rsp["/block/" + bhash] = "{\"tx_count\":-1}";
  BOOST_CHECK_THROW(src.GetBlock(1), std::runtime_error);
  rsp["/block/" + bhash] = "{\"id\":\"" + bhash + "\"}";
  BOOST_CHECK_THROW(src.GetBlock(1), std::runtime_error);
  rsp["/block/" + bhash] = "<html>502 Bad Gateway</html>";
  BOOST_CHECK_THROW(src.GetBlock(1), std::runtime_error);

  rsp["/block/" + bhash + "/header"] = HexStr(BtcHeaderToBytes(hdr)).substr(2);
  BOOST_CHECK_MESSAGE(!src.GetBlock(1).has_value(), "a 79-byte header yields no block");
  rsp["/block/" + bhash + "/header"] = "not hex at all";
  BOOST_CHECK(!src.GetBlock(1).has_value());
}

BOOST_AUTO_TEST_CASE(rejects_non_hex_ids_from_a_hostile_source) {
  const std::string evil_hash = std::string("a'; touch /tmp/pwned; echo '") + std::string(36, 'a');
  BOOST_REQUIRE_EQUAL(evil_hash.size(), 64u);

  bool fetched_block_path = false;
  auto fetch = [&](const std::string& path) -> std::string {
    if (path == "/blocks/tip/height")
      return "1";
    if (path.rfind("/block-height/", 0) == 0)
      return evil_hash;
    if (path.rfind("/block/", 0) == 0) {
      fetched_block_path = true;
      return "";
    }
    throw std::runtime_error("unexpected path " + path);
  };

  EsploraSource src(fetch, 100);
  const auto sb = src.GetBlock(1);
  BOOST_CHECK_MESSAGE(!sb.has_value(), "a non-hex block hash must abort the fetch, not be trusted");
  BOOST_CHECK_MESSAGE(
      !fetched_block_path,
      "the hostile 64-char value was interpolated into a request URL — validation must happen BEFORE the "
      "value is used to build the next request, not after");

  std::string upper = std::string(64, 'A');
  bool fetched_upper = false;
  auto fetch_upper = [&](const std::string& path) -> std::string {
    if (path.rfind("/block-height/", 0) == 0)
      return upper;
    fetched_upper = true;
    return "";
  };
  EsploraSource src_upper(fetch_upper, 100);
  BOOST_CHECK(!src_upper.GetBlock(1).has_value());
  BOOST_CHECK_MESSAGE(!fetched_upper, "an uppercase hash is not the lowercase form esplora serves; rejected");
}

BOOST_AUTO_TEST_CASE(rejects_a_hostile_txid_before_building_its_proof_url) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = MineRoot(uint256::FromHex(std::string(64, '0')).value(), Val(1), 1000000, pl);
  const BtcHeader hdr = MineRoot(cp.Hash(), Val(0x4321), 1000600, pl);
  const std::string bhash = hdr.Hash().GetHex();
  const CScript anchor_script = EncodeAnchorScript(9, AId(0x99));
  const std::string evil_txid = "../../admin" + std::string(53, 'a');
  BOOST_REQUIRE_EQUAL(evil_txid.size(), 64u);
  const std::string upper_txid(64, 'B');

  std::map<std::string, std::string> rsp = {
      {"/block-height/1", bhash},
      {"/block/" + bhash, "{\"tx_count\":2}"},
      {"/block/" + bhash + "/header", HexStr(BtcHeaderToBytes(hdr))},
      {"/block/" + bhash + "/txs/0",
       "[{\"txid\":\"" + evil_txid + "\",\"vout\":[{\"scriptpubkey\":\"" + HexStr(anchor_script) +
           "\"}]},{\"txid\":\"" + upper_txid + "\",\"vout\":[{\"scriptpubkey\":\"" + HexStr(anchor_script) + "\"}]}]"},
  };
  std::vector<std::string> tx_paths;
  auto fetch = [&](const std::string& path) -> std::string {
    if (path.rfind("/tx/", 0) == 0) {
      tx_paths.push_back(path);
      return "{}";
    }
    auto it = rsp.find(path);
    if (it == rsp.end())
      throw std::runtime_error("unexpected path " + path);
    return it->second;
  };

  EsploraSource src(fetch, 100);
  const auto sb = src.GetBlock(1);
  BOOST_REQUIRE(sb.has_value());
  BOOST_CHECK_MESSAGE(sb->anchors.empty(), "an anchor whose txid is not 64 lowercase hex is not reported");
  BOOST_CHECK_MESSAGE(tx_paths.empty(),
                      "no /tx/ request was built from a hostile txid; first: "
                          << (tx_paths.empty() ? std::string() : tx_paths.front()));
}

BOOST_AUTO_TEST_SUITE_END()
