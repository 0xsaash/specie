// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Pins the execution root producer (specie_exec::execution_digest) to the conformance KATs.
// The execution root is the block's op-digest: a Merkle-Damgard fold d := h2(d, leaf) over the
// op table, starting from ZERO12 (an empty table folds to ZERO12). It binds the proof to the
// block payload; the node recomputes it and rejects a block on mismatch. Words are 12 limbs,
// hex %08x each. Covers op leaves, bridge lock/register/release samples, placement
// sensitivity, interleaved versus trailing bridge-op order, and the height-aware exclusion of
// ramp releases (rule:releaseheight). Negative controls ensure the vectors are not vacuous.

#include <consensus/exec_root.hpp>
#include <ledger/word_codec.h>
#include <tx/transaction.hpp>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <cstdio>
#include <fstream>
#include <algorithm>
#include <sstream>
#include <string>
#include <vector>

using namespace specie_exec;

namespace {
std::string Hex(const W12& w) {
  char b[97];
  for (int i = 0; i < 12; ++i)
    std::snprintf(b + i * 8, 9, "%08x", w[i]);
  return std::string(b, 96);
}
W12 Unhex(const std::string& s) {
  W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = (uint32_t)std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
specie::tx::Word ToTxWord(const W12& w) {
  specie::tx::Word out{};
  specie::ledger::WordToBytes(w.data(), out.data());
  return out;
}
W12 FromTxWord(const specie::tx::Word& w) {
  W12 out{};
  specie::ledger::WordFromBytes(w.data(), out.data());
  return out;
}
}

BOOST_AUTO_TEST_SUITE(execution_kat)

BOOST_AUTO_TEST_CASE(execution_root_matches_conformance_kats) {
  std::ifstream f("conformance/execution_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/execution_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse execution_kats.json");

  const UniValue& jops = j["ops"];
  std::vector<ExecOp> ops;
  for (size_t i = 0; i < jops.size(); ++i) {
    const UniValue& o = jops[i];
    ExecOp e{};
    e.op_type = (uint32_t)o["op_type"].getInt<int>();
    e.tx_index = (uint32_t)o["tx_index"].getInt<int>();
    if (o.exists("index"))
      e.index = (uint32_t)o["index"].getInt<int>();
    e.amount = (uint64_t)o["amount"].getInt<int64_t>();
    e.commitment = Unhex(o["commitment"].get_str());
    ops.push_back(e);
    BOOST_CHECK_MESSAGE(Hex(op_leaf(e)) == o["leaf"].get_str(), "op leaf[" << i << "] == KAT leaf");
  }

  BOOST_CHECK_MESSAGE(j["combiner"].get_str() == "md_fold_from_zero12", "combiner is the MD-fold from ZERO12");
  BOOST_CHECK_MESSAGE(Hex(execution_digest_postramp(ops)) == j["execution_root"].get_str(),
                      "executionRoot (MD-fold) == KAT");

  BOOST_CHECK_MESSAGE(Hex(execution_digest_postramp(std::vector<ExecOp>{})) ==
                          j["empty_block_check"]["executionRoot_empty"].get_str(),
                      "empty op set folds to ZERO12");

  BOOST_CHECK_MESSAGE(Hex(execution_digest_postramp(std::vector<ExecOp>{})) != Hex(h2(W12{}, W12{})),
                      "MD-fold empty root (ZERO12) != Merkle pad leaf h2(0,0) — proves execution_digest is the fold");

  BOOST_REQUIRE_MESSAGE(j.exists("bridge_lock_sample"), "execution_kats.json missing bridge_lock_sample");
  {
    const UniValue& s = j["bridge_lock_sample"];
    BOOST_CHECK_MESSAGE(s["op_type"].getInt<int>() == (int)OP_BRIDGE_LOCK_RESERVE,
                        "bridge_lock_sample op_type == 3 (bridge-lock-reserve)");
    ExecOp e{};
    e.op_type = OP_BRIDGE_LOCK_RESERVE;
    e.tx_index = 1;
    e.commitment = Unhex(s["lock_word"].get_str());
    e.mint_commitment = Unhex(s["mint_commitment"].get_str());
    BOOST_CHECK_MESSAGE(Hex(h2(e.commitment, e.mint_commitment)) == s["pair"].get_str(),
                        "pair == h2(lock_word, mint_commitment)");
    BOOST_CHECK_MESSAGE(Hex(op_leaf(e)) == s["leaf"].get_str(),
                        "op-type-3 execution leaf == h2([3,0^11], pair) == KAT leaf");

    // op 3 carries no placement or amount: nonzero values must not reach the leaf.
    ExecOp e2 = e;
    e2.index = 0x12345;
    e2.amount = 0xABCDEF;
    BOOST_CHECK_MESSAGE(Hex(op_leaf(e2)) == s["leaf"].get_str(), "op-3 leaf ignores index and amount");

    BOOST_CHECK_MESSAGE(Hex(FromTxWord(specie::tx::LockWord(s["a_lock"].getInt<uint64_t>()))) ==
                            s["lock_word"].get_str(),
                        "specie::tx::LockWord(a_lock) == bridge_lock_sample.lock_word");
    specie::tx::SpecieTransaction tx;
    tx.chain_id = ToTxWord(Unhex(s["chain_id"].get_str()));
    tx.mint_selector = s["mint_selector"].getInt<uint32_t>();
    tx.dest = ToTxWord(Unhex(s["dest_word"].get_str()));
    tx.nonce = ToTxWord(Unhex(s["nonce_word"].get_str()));
    BOOST_CHECK_MESSAGE(
        Hex(FromTxWord(tx.derived_mint_commitment())) == s["mint_commitment"].get_str(),
        "derived_mint_commitment(chain_id, mint_selector, dest, nonce) == bridge_lock_sample.mint_commitment");
  }

  BOOST_REQUIRE_MESSAGE(j.exists("execution_root_alt_placement"),
                        "execution_kats.json missing execution_root_alt_placement");
  {
    std::vector<ExecOp> alt = ops;
    for (auto& e : alt)
      e.index += 1;
    BOOST_CHECK_MESSAGE(Hex(execution_digest_postramp(alt)) == j["execution_root_alt_placement"].get_str(),
                        "alt-placement (every slot +1) reproduces execution_root_alt_placement");
    BOOST_CHECK_MESSAGE(j["execution_root_alt_placement"].get_str() != j["execution_root"].get_str(),
                        "placement-sensitive: +1 to every slot changes the executionRoot (non-vacuous)");
  }

  BOOST_REQUIRE_MESSAGE(j.exists("bridge_register_sample"), "execution_kats.json missing bridge_register_sample");
  {
    const UniValue& s = j["bridge_register_sample"];
    BOOST_CHECK_MESSAGE(s["op_type"].getInt<int>() == (int)OP_BRIDGE_REGISTER_INSERT,
                        "bridge_register_sample op_type == 5 (bridge-register-insert)");
    const W12 cid = Unhex(s["chain_id"].get_str());
    BOOST_CHECK_MESSAGE(Hex(h2(cid, cid)) == s["pair"].get_str(),
                        "register pair == h2(chain_id, chain_id) (the register op self-pairs the chain_id)");
    ExecOp e{};
    e.op_type = OP_BRIDGE_REGISTER_INSERT;
    e.tx_index = 1;
    e.commitment = cid;
    e.mint_commitment = cid;
    BOOST_CHECK_MESSAGE(Hex(op_leaf(e)) == s["leaf"].get_str(),
                        "op-type-5 execution leaf == h2(op_word([5, tx_index, 0, 0]), pair) == KAT leaf");

    ExecOp e2 = e;
    e2.index = 0x12345;
    e2.amount = 0xABCDEF;
    BOOST_CHECK_MESSAGE(Hex(op_leaf(e2)) == s["leaf"].get_str(), "op-5 leaf ignores index and amount");
  }
}

BOOST_AUTO_TEST_CASE(multitx_block_pins_the_interleaved_order_against_the_trailing_one) {
  std::ifstream f("conformance/execution_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/execution_kats.json");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE(j.read(ss.str()));
  BOOST_REQUIRE_MESSAGE(j.exists("bridge_lock_multitx_block"),
                        "execution_kats.json has no bridge_lock_multitx_block — regenerate it; without it "
                        "nothing distinguishes the interleaved order from the trailing one");
  const UniValue& m = j["bridge_lock_multitx_block"];

  const UniValue& s_lock = j["bridge_lock_sample"];
  const W12 lock_word = Unhex(s_lock["lock_word"].get_str());
  const W12 mint = Unhex(s_lock["mint_commitment"].get_str());

  const UniValue& jops = m["ops"];
  std::vector<ExecOp> ops;
  for (size_t i = 0; i < jops.size(); ++i) {
    const UniValue& o = jops[i];
    ExecOp e{};
    e.op_type = (uint32_t)o["op_type"].getInt<int>();
    e.tx_index = (uint32_t)o["tx_index"].getInt<int>();
    if (o.exists("index"))
      e.index = (uint32_t)o["index"].getInt<int>();
    if (e.op_type == OP_BRIDGE_LOCK_RESERVE) {
      BOOST_CHECK_MESSAGE(Hex(h2(lock_word, mint)) == o["commitment"].get_str(),
                          "the multitx op-3 `commitment` IS h2(lock_word, mint_commitment) from bridge_lock_sample");
      e.commitment = lock_word;
      e.mint_commitment = mint;
    } else {
      e.commitment = Unhex(o["commitment"].get_str());
    }
    BOOST_CHECK_MESSAGE(Hex(op_leaf(e)) == o["leaf"].get_str(), "multitx op leaf[" << i << "] == KAT leaf");
    ops.push_back(e);
  }

  BOOST_CHECK_MESSAGE(Hex(execution_digest_postramp(ops)) == m["execution_root"].get_str(),
                      "the interleaved op order reproduces the KAT executionRoot");

  std::vector<ExecOp> trailing;
  ExecOp lock{};
  uint32_t n_tx = 0;
  for (const auto& e : ops) {
    if (e.op_type == OP_BRIDGE_LOCK_RESERVE) {
      lock = e;
      continue;
    }
    n_tx = std::max(n_tx, e.tx_index);
    trailing.push_back(e);
  }
  lock.tx_index = n_tx;
  trailing.push_back(lock);
  BOOST_CHECK_MESSAGE(Hex(execution_digest_postramp(trailing)) == m["wrong_trailing_root"].get_str(),
                      "the trailing order reproduces the KAT's wrong_trailing_root — the negative control is live");
  BOOST_CHECK_MESSAGE(m["execution_root"].get_str() != m["wrong_trailing_root"].get_str(),
                      "the two roots MUST differ, else this whole vector proves nothing");
}

// spec: rule:releaseheight
BOOST_AUTO_TEST_CASE(ramp_release_noop_height_aware_exclusion_matches_kat) {
  std::ifstream f("conformance/execution_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/execution_kats.json (run from repo root)");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE(j.read(ss.str()));
  const UniValue& k = j["ramp_release_noop"];
  BOOST_REQUIRE_MESSAGE(k.isObject(), "execution_kats.json has no ramp_release_noop block");

  BOOST_CHECK_MESSAGE((uint64_t)k["agg_lag"].getInt<int>() == AGG_LAG,
                      "the KAT's agg_lag must equal the node's AGG_LAG (single-source ramp gate)");

  const UniValue& jops = k["ops"];
  BOOST_REQUIRE_EQUAL(jops.size(), 2u);
  ExecOp op1{};
  op1.op_type = (uint32_t)jops[0]["op_type"].getInt<int>();
  op1.tx_index = (uint32_t)jops[0]["tx_index"].getInt<int>();
  if (jops[0].exists("index"))
    op1.index = (uint32_t)jops[0]["index"].getInt<int>();
  op1.commitment = Unhex(jops[0]["commitment"].get_str());
  ExecOp op4{};
  op4.op_type = (uint32_t)jops[1]["op_type"].getInt<int>();
  op4.tx_index = (uint32_t)jops[1]["tx_index"].getInt<int>();
  if (jops[1].exists("index"))
    op4.index = (uint32_t)jops[1]["index"].getInt<int>();
  if (jops[1].exists("gross"))
    op4.amount = jops[1]["gross"].getInt<uint64_t>();
  BOOST_REQUIRE_EQUAL(op4.op_type, OP_BRIDGE_RELEASE_INSERT);
  const W12 pair = Unhex(jops[1]["pair"].get_str());

  BOOST_REQUIRE_MESSAGE(j.exists("bridge_release_sample"), "execution_kats.json missing bridge_release_sample");
  const UniValue& rs = j["bridge_release_sample"];
  BOOST_REQUIRE_MESSAGE(rs["index"].getInt<int>() == static_cast<int>(op4.index),
                        "bridge_release_sample is the same release as the ramp op-4 (same placement slot)");
  ExecOp op4c = op4;
  if (rs.exists("gross"))
    op4c.amount = rs["gross"].getInt<uint64_t>();
  op4c.commitment = Unhex(rs["released_coin"].get_str());
  op4c.mint_commitment = Unhex(rs["nf"].get_str());
  BOOST_CHECK_MESSAGE(Hex(h2(op4c.commitment, op4c.mint_commitment)) == jops[1]["pair"].get_str(),
                      "release-sample (C, nf) fold to the ramp op-4 pair — the two vectors describe one release");
  BOOST_CHECK_MESSAGE(Hex(op_leaf(op4c)) == rs["leaf"].get_str(),
                      "the complete op-4 leaf == bridge_release_sample leaf (full release inputs, not just the pair)");

  const std::vector<ExecOp> ops{op1, op4c};
  BOOST_CHECK_MESSAGE(Hex(execution_digest(ops, AGG_LAG)) == k["excluded_root"].get_str(),
                      "height == AGG_LAG: execution_digest drops the op-4, executionRoot == excluded_root");
  BOOST_CHECK_MESSAGE(
      Hex(execution_digest(ops, AGG_LAG + 1)) == k["included_root"].get_str(),
      "height == AGG_LAG+1: execution_digest folds the op-4 internally, executionRoot == included_root");

  const W12 op4_leaf = h2(op_word(op4), pair);
  const W12 included = h2(execution_digest(std::vector<ExecOp>{op1, op4}, AGG_LAG), op4_leaf);
  BOOST_CHECK_MESSAGE(Hex(included) == k["included_root"].get_str(),
                      "supplementary: hand-composed h2(excluded, op4_leaf) recomposition also matches included_root");

  BOOST_CHECK_MESSAGE(
      k["included_root"].get_str() != k["excluded_root"].get_str(),
      "the exclusion is NON-VACUOUS: including vs dropping the release yields different roots. A gate that "
      "ignored height (folded the op-4 at AGG_LAG, or dropped it at AGG_LAG+1) breaks one of the two direct "
      "checks above, since the two roots differ.");
}

BOOST_AUTO_TEST_SUITE_END()
