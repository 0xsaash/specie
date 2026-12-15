// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests for the SPV verification layer of Bitcoin anchoring.
// An anchor is trusted only when its tx is Merkle-included in a header the tracker validated itself
// and that header is buried at least D deep on the most-work chain. The positive case folds a real
// 2-leaf Merkle branch against a tracker-validated header. Negative cases: unknown block, tampered
// branch, too shallow, and an anchor on a reorged-out Bitcoin fork. Also covers witness stripping
// (exact legacy bytes) and anchor decoding from the output script: segwit serializations, an anchor
// behind a non-anchor output, the first of two anchor outputs, and truncated transactions.

#include "anchor/anchor_verify.h"
#include "anchor/bitcoin_spv.h"
#include "anchor/spv_chain.h"

#include <arith_uint256.h>
#include <hash.h>
#include <uint256.h>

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

BtcHeader MineRoot(const uint256& prev, const uint256& root, uint32_t time, const uint256& powlimit) {
  BtcHeader h;
  h.version = 0x20000000;
  h.hashPrev = prev;
  h.merkleRoot = root;
  h.time = time;
  h.bits = kEasyBits;
  h.nonce = 0;
  while (!CheckHeaderPoW(h, powlimit))
    ++h.nonce;
  return h;
}
BtcHeader Mine(const uint256& prev, uint32_t time, uint64_t salt, const uint256& powlimit) {
  return MineRoot(prev, Val(salt), time, powlimit);
}

void PushLE(std::vector<uint8_t>& v, uint64_t x, int bytes) {
  for (int i = 0; i < bytes; ++i)
    v.push_back(static_cast<uint8_t>((x >> (8 * i)) & 0xff));
}
void PushCompact(std::vector<uint8_t>& v, uint64_t n) {
  if (n < 0xfd) {
    v.push_back(static_cast<uint8_t>(n));
    return;
  }
  v.push_back(0xfd);
  v.push_back(static_cast<uint8_t>(n & 0xff));
  v.push_back(static_cast<uint8_t>((n >> 8) & 0xff));
}
std::vector<uint8_t> AnchorScript(uint64_t height, uint8_t id_fill) {
  std::vector<uint8_t> s = {0x6a, 0x2d, 'S', 'P', 'C', 'A', ANCHOR_VERSION};
  PushLE(s, height, 8);
  for (int i = 0; i < 32; ++i)
    s.push_back(id_fill);
  return s;
}
std::vector<uint8_t> BuildTx(const std::vector<uint8_t>& script_sig,
                             const std::vector<uint8_t>& script_pubkey,
                             bool segwit) {
  std::vector<uint8_t> tx;
  PushLE(tx, 1, 4);
  if (segwit) {
    tx.push_back(0x00);
    tx.push_back(0x01);
  }
  PushCompact(tx, 1);
  for (int i = 0; i < 36; ++i)
    tx.push_back(0x00);
  PushCompact(tx, script_sig.size());
  tx.insert(tx.end(), script_sig.begin(), script_sig.end());
  PushLE(tx, 0xffffffff, 4);
  PushCompact(tx, 1);
  PushLE(tx, 0, 8);
  PushCompact(tx, script_pubkey.size());
  tx.insert(tx.end(), script_pubkey.begin(), script_pubkey.end());
  if (segwit) {
    PushCompact(tx, 1);
    PushCompact(tx, 4);
    PushLE(tx, 0xdeadbeef, 4);
  }
  PushLE(tx, 0, 4);
  return tx;
}
// One input with an empty scriptSig and the given output scripts, optionally with a witness.
std::vector<uint8_t> BuildTxOuts(const std::vector<std::vector<uint8_t>>& spks, bool segwit) {
  std::vector<uint8_t> tx;
  PushLE(tx, 2, 4);
  if (segwit) {
    tx.push_back(0x00);
    tx.push_back(0x01);
  }
  PushCompact(tx, 1);
  for (int i = 0; i < 36; ++i)
    tx.push_back(0x07);
  PushCompact(tx, 0);
  PushLE(tx, 0xfffffffe, 4);
  PushCompact(tx, spks.size());
  for (const auto& spk : spks) {
    PushLE(tx, 1000, 8);
    PushCompact(tx, spk.size());
    tx.insert(tx.end(), spk.begin(), spk.end());
  }
  if (segwit) {
    PushCompact(tx, 2);
    PushCompact(tx, 3);
    tx.insert(tx.end(), {0x01, 0x02, 0x03});
    PushCompact(tx, 0);
  }
  PushLE(tx, 0x11223344, 4);
  return tx;
}
}

BOOST_AUTO_TEST_SUITE(anchor_verify)

BOOST_AUTO_TEST_CASE(verifies_included_and_buried_anchor) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Mine(uint256::FromHex(std::string(64, '0')).value(), 1000000, 1, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});

  const uint256 txid = Val(0xA11CE);
  const uint256 sibling = Val(0xB0B);
  const std::vector<uint256> branch = {sibling};
  const uint32_t position = 0;
  const uint256 root = MerkleRootFromBranch(txid, branch, position);

  const BtcHeader b1 = MineRoot(cp.Hash(), root, 1000600, pl);
  const BtcHeader b2 = Mine(b1.Hash(), 1001200, 22, pl);
  const BtcHeader b3 = Mine(b2.Hash(), 1001800, 23, pl);
  chain.AddHeader(b1);
  chain.AddHeader(b2);
  chain.AddHeader(b3);
  BOOST_REQUIRE_EQUAL(chain.TipHeight(), 3);
  BOOST_REQUIRE_EQUAL(chain.Depth(b1.Hash()).value(), 3);

  const Anchor anchor{500, AId(0xDEADBEEF)};

  const auto ok = VerifyAnchorAgainstChain(chain, anchor, txid, b1.Hash(), branch, position, 3);
  BOOST_REQUIRE(ok.has_value());
  BOOST_CHECK(ok->anchor.height == 500);
  BOOST_CHECK(ok->btc_txid == txid);
  BOOST_CHECK(ok->btc_block_hash == b1.Hash());
  BOOST_CHECK_EQUAL(ok->btc_depth, 3);

  const ObservedAnchor obs = ToObserved(*ok);
  BOOST_CHECK_EQUAL(obs.confirmations, 3);
  BOOST_CHECK(obs.anchor.id == anchor.id);

  BOOST_CHECK(!VerifyAnchorAgainstChain(chain, anchor, txid, b1.Hash(), branch, position, 4).has_value());
}

BOOST_AUTO_TEST_CASE(rejects_unknown_block_and_bad_proof) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Mine(uint256::FromHex(std::string(64, '0')).value(), 1000000, 1, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});

  const uint256 txid = Val(0xA11CE);
  const std::vector<uint256> branch = {Val(0xB0B)};
  const uint256 root = MerkleRootFromBranch(txid, branch, 0);
  const BtcHeader b1 = MineRoot(cp.Hash(), root, 1000600, pl);
  chain.AddHeader(b1);

  const Anchor anchor{500, AId(0xDEADBEEF)};

  BOOST_CHECK(!VerifyAnchorAgainstChain(chain, anchor, txid, Val(0x9999), branch, 0, 1).has_value());

  auto bad = branch;
  bad[0] = Val(0xBADBAD);
  BOOST_CHECK(!VerifyAnchorAgainstChain(chain, anchor, txid, b1.Hash(), bad, 0, 1).has_value());

  BOOST_CHECK(!VerifyAnchorAgainstChain(chain, anchor, txid, b1.Hash(), branch, 1, 1).has_value());

  BOOST_CHECK(VerifyAnchorAgainstChain(chain, anchor, txid, b1.Hash(), branch, 0, 1).has_value());
}

BOOST_AUTO_TEST_CASE(rejects_anchor_on_reorged_out_fork) {
  const uint256 pl = PowLimitFor(kEasyBits);
  const BtcHeader cp = Mine(uint256::FromHex(std::string(64, '0')).value(), 1000000, 1, pl);
  SpvHeaderChain chain(cp, 0, SpvChainParams{pl, 2016});

  const uint256 txid = Val(0xA11CE);
  const std::vector<uint256> branch = {Val(0xB0B)};
  const uint256 root = MerkleRootFromBranch(txid, branch, 0);
  const BtcHeader a1 = MineRoot(cp.Hash(), root, 1000600, pl);
  const BtcHeader a2 = Mine(a1.Hash(), 1001200, 32, pl);
  chain.AddHeader(a1);
  chain.AddHeader(a2);
  const Anchor anchor{500, AId(0xDEADBEEF)};

  BOOST_REQUIRE(VerifyAnchorAgainstChain(chain, anchor, txid, a1.Hash(), branch, 0, 1).has_value());

  const BtcHeader b1 = Mine(cp.Hash(), 1000601, 41, pl);
  const BtcHeader b2 = Mine(b1.Hash(), 1001201, 42, pl);
  const BtcHeader b3 = Mine(b2.Hash(), 1001801, 43, pl);
  chain.AddHeader(b1);
  chain.AddHeader(b2);
  chain.AddHeader(b3);
  BOOST_REQUIRE(chain.Tip() == b3.Hash());
  BOOST_REQUIRE(!chain.OnActiveChain(a1.Hash()));

  BOOST_CHECK(!VerifyAnchorAgainstChain(chain, anchor, txid, a1.Hash(), branch, 0, 1).has_value());
}

BOOST_AUTO_TEST_CASE(stripwitness_survives_a_wrapping_compactsize_length) {
  std::vector<uint8_t> tx(80, 0x41);
  tx[0] = tx[1] = tx[2] = tx[3] = 0x00;
  tx[4] = 0x00;
  tx[5] = 0x01;
  tx[6] = 0x01;
  tx[43] = 0xff;
  const uint64_t slen = ~0ull - 55;
  for (int i = 0; i < 8; ++i)
    tx[44 + i] = static_cast<uint8_t>((slen >> (8 * i)) & 0xff);

  const auto out = specie::anchor::StripWitness(tx);
  BOOST_CHECK_MESSAGE(
      out == tx,
      "a wrapping CompactSize scriptSig length must leave the tx UNCHANGED (malformed -> unchanged); got "
          << out.size() << " bytes from an 80-byte input, which means the splice ran on a wrapped offset");
}

BOOST_AUTO_TEST_CASE(btctxid_strips_witness_so_segwit_hashes_to_the_merkle_leaf_txid) {
  const auto spk = AnchorScript(500, 0x77);
  const std::vector<uint8_t> empty_ss;
  const auto legacy = BuildTx(empty_ss, spk, false);
  const auto segwit = BuildTx(empty_ss, spk, true);
  BOOST_REQUIRE(segwit != legacy);
  BOOST_CHECK_MESSAGE(
      BtcTxid(segwit) == BtcTxid(legacy),
      "BtcTxid must StripWitness so a segwit serialization hashes to the SAME (non-witness) txid as the "
      "legacy form — else a caller passing witness hex fails VerifyTxInclusion as NotIncluded for a REAL "
      "confirmed anchor");
  BOOST_CHECK_MESSAGE(StripWitness(segwit) == legacy, "stripping yields exactly the legacy bytes");
  BOOST_CHECK(BtcTxid(legacy) == Hash(legacy));
}

BOOST_AUTO_TEST_CASE(decode_anchor_handles_segwit_multiple_outputs_and_truncation) {
  std::vector<uint8_t> p2wpkh = {0x00, 0x14};
  p2wpkh.insert(p2wpkh.end(), 20, 0x33);
  const auto first = AnchorScript(700, 0x44);
  const auto second = AnchorScript(800, 0x55);

  for (const bool segwit : {false, true}) {
    const auto tx = BuildTxOuts({p2wpkh, first, second}, segwit);
    const auto a = DecodeAnchorFromBtcTx(tx);
    BOOST_REQUIRE_MESSAGE(a.has_value(), "anchor after a non-anchor output decodes (segwit=" << segwit << ")");
    BOOST_CHECK_MESSAGE(a->height == 700, "the first anchor output wins (segwit=" << segwit << ")");
    AnchorId want_id;
    want_id.fill(0x44);
    BOOST_CHECK(a->id == want_id);

    for (size_t cut = 1; cut < 45; ++cut) {
      // Cutting into the anchor output's script leaves an incomplete output: nothing decodes.
      const size_t keep = tx.size() - (segwit ? 10 : 4) - second.size() - 9 - cut;
      const std::vector<uint8_t> trunc(tx.begin(), tx.begin() + static_cast<std::ptrdiff_t>(keep));
      BOOST_CHECK_MESSAGE(!DecodeAnchorFromBtcTx(trunc).has_value(),
                          "a tx cut inside the first anchor output must not decode (cut=" << cut << ")");
    }
  }

  const auto legacy = BuildTxOuts({p2wpkh, first}, false);
  const auto segwit = BuildTxOuts({p2wpkh, first}, true);
  BOOST_CHECK(StripWitness(segwit) == legacy);
  BOOST_CHECK(StripWitness(legacy) == legacy);
}

BOOST_AUTO_TEST_CASE(decode_anchor_reads_the_vout_output_not_a_scriptsig_byte_pattern) {
  const auto fake = AnchorScript(999, 0x11);
  const auto real = AnchorScript(500, 0x22);
  const auto tx = BuildTx(fake, real, false);
  const auto a = DecodeAnchorFromBtcTx(tx);
  BOOST_REQUIRE_MESSAGE(a.has_value(), "the real OP_RETURN anchor output must decode");
  BOOST_CHECK_MESSAGE(
      a->height == 500,
      "must decode the anchor from the vout scriptPubKey (height 500), NOT the SPCA pattern in the scriptSig "
      "(height 999) — a raw byte-scan picks the earlier fake");

  std::vector<uint8_t> non_anchor_spk = {0x76, 0xa9, 0x14};
  for (int i = 0; i < 22; ++i)
    non_anchor_spk.push_back(0x00);
  const auto tx2 = BuildTx(fake, non_anchor_spk, false);
  BOOST_CHECK_MESSAGE(
      !DecodeAnchorFromBtcTx(tx2).has_value(),
      "an SPCA pattern in the scriptSig with NO anchor output must decode to nothing (a byte-scan would "
      "wrongly accept it)");
}

BOOST_AUTO_TEST_SUITE_END()
