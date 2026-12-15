// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Node side of the block-to-operation-stream cross-language differential test.
// The prover emits formal/kat/op_stream_kats.json by running its production body parse and operation
// selection over a corpus of block bodies and folding the executionRoot and bridge-op digest. This
// test decodes the same body_hex with the node's DeserializeBlockBody, runs BuildBlockOps,
// SerializeEffects, SerializeEffectIndices, ComputeExecutionRoot and ComputeBridgeOpDigest, and checks
// that every recorded field is reproduced. Digest equality binds op order, tx_index and slot, so a
// selection disagreement between prover and node shows up as a named mismatch.
// Field words are hex with 12 limbs of %08x (96 chars), the conformance form.

#include <chainstate/block_transition.hpp>
#include <chainstate/coinbase_ring.hpp>
#include <consensus/exec_root.hpp>
#include <tx/transaction.hpp>

#include <univalue.h>

#include <boost/test/unit_test.hpp>

#include <cstdint>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using specie::chainstate::TransitionOp;
using specie::chainstate::BuildBlockOps;
using specie::chainstate::SerializeEffects;
using specie::chainstate::SerializeEffectIndices;
using specie::chainstate::ComputeExecutionRoot;
using specie::chainstate::ComputeBridgeOpDigest;
using specie::tx::BlockBody;
using specie::tx::DeserializeBlockBody;
using specie::tx::Word;

namespace {

std::string Hex(const specie_exec::W12& w) {
  char b[97];
  for (int i = 0; i < 12; ++i)
    std::snprintf(b + i * 8, 9, "%08x", w[i]);
  return std::string(b, 96);
}
specie_exec::W12 UnhexW12(const std::string& s) {
  specie_exec::W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = (uint32_t)std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
std::string WordHex(const Word& w) {
  return Hex(specie::chainstate::WordToW12(w.data()));
}
Word WordFromHex(const std::string& s) {
  Word out{};
  specie::chainstate::W12ToWord(UnhexW12(s), out.data());
  return out;
}

std::vector<uint8_t> BytesFromHex(const std::string& s) {
  std::vector<uint8_t> out;
  out.reserve(s.size() / 2);
  for (size_t i = 0; i + 1 < s.size(); i += 2)
    out.push_back((uint8_t)std::strtoul(s.substr(i, 2).c_str(), nullptr, 16));
  return out;
}

UniValue LoadKats() {
  std::ifstream f("formal/kat/op_stream_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(),
                        "cannot open formal/kat/op_stream_kats.json (run from repo root; regenerate "
                        "with the prover's export_op_stream_differential_corpus test)");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse op_stream_kats.json");
  return j;
}

bool DeriveNode(const UniValue& v,
                std::vector<TransitionOp>& ops,
                Word& exec_root,
                Word& bridge_digest,
                std::string& why) {
  const auto body = BytesFromHex(v["body_hex"].get_str());
  BlockBody bb;
  if (!DeserializeBlockBody(body, bb)) {
    why = "DeserializeBlockBody rejected the body";
    return false;
  }

  std::vector<Word> matured_cb;
  const UniValue& mj = v["matured"];
  for (size_t j = 0; j < mj.size(); ++j)
    matured_cb.push_back(WordFromHex(mj[j]["commitment"].get_str()));

  const uint64_t height = (uint64_t)v["height"].getInt<int64_t>();
  if (!BuildBlockOps(matured_cb, bb, height, ops)) {
    why = "BuildBlockOps rejected";
    return false;
  }
  exec_root = ComputeExecutionRoot(ops, height);
  bridge_digest = ComputeBridgeOpDigest(ops, nullptr);
  return true;
}

}

BOOST_AUTO_TEST_SUITE(op_stream_differential)

BOOST_AUTO_TEST_CASE(node_reproduces_prover_op_stream) {
  const UniValue j = LoadKats();
  const UniValue& vecs = j["vectors"];
  BOOST_REQUIRE_MESSAGE(vecs.size() > 0, "empty corpus");
  std::vector<size_t> ops_of_type(6, 0);
  size_t commitments_compared = 0, mints_compared = 0, effects_compared = 0;

  for (size_t vi = 0; vi < vecs.size(); ++vi) {
    const UniValue& v = vecs[vi];
    const std::string name = v["name"].get_str();

    std::vector<TransitionOp> ops;
    Word exec_root{}, bridge_digest{};
    std::string why;
    BOOST_REQUIRE_MESSAGE(DeriveNode(v, ops, exec_root, bridge_digest, why),
                          name << ": node derivation failed (" << why << ")");

    BOOST_CHECK_MESSAGE(WordHex(exec_root) == v["exec_root"].get_str(),
                        name << ": executionRoot diverged node=" << WordHex(exec_root)
                             << " prover=" << v["exec_root"].get_str());
    BOOST_CHECK_MESSAGE(WordHex(bridge_digest) == v["bridge_op_digest"].get_str(),
                        name << ": bridge_op_digest diverged node=" << WordHex(bridge_digest)
                             << " prover=" << v["bridge_op_digest"].get_str());

    const UniValue& pops = v["ops"];
    BOOST_CHECK_MESSAGE(ops.size() == pops.size(),
                        name << ": op count node=" << ops.size() << " prover=" << pops.size());
    const size_t n = std::min(ops.size(), (size_t)pops.size());
    for (size_t k = 0; k < n; ++k) {
      const UniValue& e = pops[k];
      if (ops[k].op_type < ops_of_type.size())
        ++ops_of_type[ops[k].op_type];
      BOOST_CHECK_MESSAGE((int)ops[k].op_type == e["op_type"].getInt<int>(),
                          name << " op#" << k << ": op_type node=" << ops[k].op_type
                               << " prover=" << e["op_type"].getInt<int>());
      BOOST_CHECK_MESSAGE((uint64_t)ops[k].tx_index == (uint64_t)e["tx_index"].getInt<int64_t>(),
                          name << " op#" << k << ": tx_index node=" << ops[k].tx_index
                               << " prover=" << e["tx_index"].getInt<int64_t>());
      BOOST_CHECK_MESSAGE((uint64_t)ops[k].index == (uint64_t)e["slot"].getInt<int64_t>(),
                          name << " op#" << k << ": slot node=" << ops[k].index
                               << " prover=" << e["slot"].getInt<int64_t>());
      const std::string cexp = e["commitment"].get_str();
      commitments_compared += !cexp.empty();
      if (!cexp.empty())
        BOOST_CHECK_MESSAGE(WordHex(ops[k].commitment) == cexp,
                            name << " op#" << k << ": commitment node=" << WordHex(ops[k].commitment)
                                 << " prover=" << cexp);
      const std::string mexp = e["mint"].get_str();
      mints_compared += !mexp.empty();
      if (!mexp.empty())
        BOOST_CHECK_MESSAGE(WordHex(ops[k].mint_commitment) == mexp,
                            name << " op#" << k << ": mint node=" << WordHex(ops[k].mint_commitment)
                                 << " prover=" << mexp);
    }

    std::vector<uint8_t> eff;
    std::vector<uint64_t> eidx;
    SerializeEffects(ops, eff);
    SerializeEffectIndices(ops, eidx);
    BOOST_REQUIRE_MESSAGE(eff.size() >= 4, name << ": effects buffer too short");
    const uint32_t count =
        (uint32_t)eff[0] | ((uint32_t)eff[1] << 8) | ((uint32_t)eff[2] << 16) | ((uint32_t)eff[3] << 24);
    BOOST_REQUIRE_MESSAGE(eff.size() == 4u + count * 49u, name << ": effects buffer size != 4 + count*49");
    BOOST_REQUIRE_MESSAGE(eidx.size() == count, name << ": effect-index count != effect count");
    const UniValue& eexp = v["effects"];
    BOOST_CHECK_MESSAGE(count == eexp.size(), name << ": effect count node=" << count << " prover=" << eexp.size());
    const size_t ne = std::min((size_t)count, (size_t)eexp.size());
    for (size_t k = 0; k < ne; ++k) {
      ++effects_compared;
      const size_t off = 4 + k * 49;
      const int tag = eff[off];
      Word commitment{};
      std::copy(eff.begin() + off + 1, eff.begin() + off + 49, commitment.begin());
      BOOST_CHECK_MESSAGE(tag == eexp[k]["tag"].getInt<int>(),
                          name << " eff#" << k << ": tag node=" << tag << " prover=" << eexp[k]["tag"].getInt<int>());
      BOOST_CHECK_MESSAGE(WordHex(commitment) == eexp[k]["commitment"].get_str(),
                          name << " eff#" << k << ": commitment node=" << WordHex(commitment)
                               << " prover=" << eexp[k]["commitment"].get_str());
      BOOST_CHECK_MESSAGE((uint64_t)eidx[k] == (uint64_t)eexp[k]["index"].getInt<int64_t>(),
                          name << " eff#" << k << ": index node=" << eidx[k]
                               << " prover=" << eexp[k]["index"].getInt<int64_t>());
    }
  }

  // The corpus must exercise every op type, and the per-op comparisons above must not all be skipped.
  for (size_t t = 0; t < ops_of_type.size(); ++t)
    BOOST_CHECK_MESSAGE(ops_of_type[t] > 0, "no vector in the corpus produces op type " << t);
  BOOST_CHECK_MESSAGE(commitments_compared > 0, "no op commitment was compared");
  BOOST_CHECK_MESSAGE(mints_compared > 0, "no release mint commitment was compared");
  BOOST_CHECK_MESSAGE(effects_compared > 0, "no effect was compared");
}

BOOST_AUTO_TEST_CASE(differential_detects_each_mutation) {
  const UniValue j = LoadKats();
  const UniValue& v = j["vectors"][0];
  const std::string name = v["name"].get_str();

  std::vector<TransitionOp> ops;
  Word exec_root{}, bridge_digest{};
  std::string why;
  BOOST_REQUIRE_MESSAGE(DeriveNode(v, ops, exec_root, bridge_digest, why), name << ": honest derivation failed");
  BOOST_REQUIRE_MESSAGE(ops.size() >= 1, name << ": need at least one op to mutate");

  auto flip_last_nibble = [](std::string s) {
    s.back() = (s.back() == '0' ? '1' : '0');
    return s;
  };

  BOOST_CHECK_MESSAGE(WordHex(exec_root) != flip_last_nibble(v["exec_root"].get_str()),
                      "exec_root comparison is vacuous — a one-nibble change still matched");
  BOOST_CHECK_MESSAGE(WordHex(bridge_digest) != flip_last_nibble(v["bridge_op_digest"].get_str()),
                      "bridge_op_digest comparison is vacuous");

  const UniValue& pops = v["ops"];
  BOOST_CHECK_MESSAGE((uint64_t)ops[0].index != (uint64_t)pops[0]["slot"].getInt<int64_t>() + 1,
                      "slot comparison is vacuous");
  BOOST_CHECK_MESSAGE((int)ops[0].op_type != pops[0]["op_type"].getInt<int>() + 7, "op_type comparison is vacuous");
  BOOST_CHECK_MESSAGE((int64_t)ops[0].tx_index != pops[0]["tx_index"].getInt<int64_t>() + 1,
                      "tx_index comparison is vacuous");
  for (size_t k = 0; k < ops.size() && k < pops.size(); ++k) {
    const std::string c = pops[k]["commitment"].get_str();
    if (c.empty())
      continue;
    BOOST_CHECK_MESSAGE(WordHex(ops[k].commitment) != flip_last_nibble(c), "commitment comparison is vacuous");
    break;
  }
  if (ops.size() >= 2) {
    std::vector<TransitionOp> rev(ops.rbegin(), ops.rend());
    const uint64_t height = (uint64_t)v["height"].getInt<int64_t>();
    BOOST_CHECK_MESSAGE(WordHex(ComputeExecutionRoot(rev, height)) != WordHex(exec_root),
                        "executionRoot is order-blind — reversing the ops did not change it");
  }

  {
    std::vector<uint8_t> eff;
    std::vector<uint64_t> eidx;
    SerializeEffects(ops, eff);
    SerializeEffectIndices(ops, eidx);
    const UniValue& eexp = v["effects"];
    if (eff.size() >= 4 + 49 && eexp.size() >= 1) {
      BOOST_CHECK_MESSAGE((int)eff[4] != (eexp[0]["tag"].getInt<int>() ^ 1), "effects tag comparison is vacuous");
      if (!eidx.empty())
        BOOST_CHECK_MESSAGE((uint64_t)eidx[0] != (uint64_t)eexp[0]["index"].getInt<int64_t>() + 1,
                            "effects index comparison is vacuous");
    }
  }
}

BOOST_AUTO_TEST_SUITE_END()
