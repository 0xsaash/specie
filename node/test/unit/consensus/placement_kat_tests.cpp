// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Consumes conformance/placement_kats.json (explicit placement, rule def:placement).
// Drives specie_core::ledger_apply_block_placed over the seeded state and pins:
//   - seed_root: the three reference-policy coins reproduce it;
//   - policy / alternate: the same transactions at policy vs alternate slots give different
//     valid roots, showing placement is slot-sensitive;
//   - a52: one commitment at two slots consumed by a single tx is accepted (leaf identity);
//   - negatives: each vector rejects with exactly its named LedgerReject and leaves the state at
//     seed_root (the partial block is rolled back).
// Op grammar: txs split by ';', ops by ','. M<slot>=<hex> matured insert, D<slot>=<hex> delete
// (input), C<slot>=<hex> create (output). A 48-byte commitment is 12 limbs of 8 big-endian hex chars.

#include <consensus/indexed_ledger.hpp>

#include <univalue.h>
#include <boost/test/unit_test.hpp>

#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

namespace {
using namespace specie_core;

W12 HexW12(const std::string& s) {
  W12 w{};
  for (int i = 0; i < 12; ++i)
    w[i] = (uint32_t)std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
std::string W12Hex(const W12& w) {
  char b[97];
  for (int i = 0; i < 12; ++i)
    std::snprintf(b + i * 8, 9, "%08x", w[i]);
  return std::string(b, 96);
}
std::vector<std::string> Split(const std::string& s, char d) {
  std::vector<std::string> out;
  std::string cur;
  for (char c : s) {
    if (c == d) {
      out.push_back(cur);
      cur.clear();
    } else
      cur += c;
  }
  out.push_back(cur);
  return out;
}
PlacedLedgerBlock ParseBlock(const std::string& ops) {
  PlacedLedgerBlock blk;
  if (ops.empty())
    return blk;
  for (const auto& grp : Split(ops, ';')) {
    PlacedLedgerBlock::Tx tx;
    for (const auto& op : Split(grp, ',')) {
      if (op.empty())
        continue;
      const char kind = op[0];
      const auto eq = op.find('=');
      BOOST_REQUIRE_MESSAGE(eq != std::string::npos && eq > 1, "malformed op '" << op << "'");
      const uint64_t slot = std::strtoull(op.substr(1, eq - 1).c_str(), nullptr, 10);
      const W12 c = HexW12(op.substr(eq + 1));
      if (kind == 'M')
        blk.coinbase_matured.push_back({c, slot});
      else if (kind == 'D')
        tx.inputs.push_back({c, slot});
      else if (kind == 'C')
        tx.outputs.push_back({c, slot});
      else
        BOOST_FAIL("unknown op kind '" << kind << "'");
    }
    if (!tx.inputs.empty() || !tx.outputs.empty())
      blk.txs.push_back(tx);
  }
  return blk;
}
LedgerReject ApplyOps(LedgerState& st, const std::string& ops) {
  const PlacedLedgerBlock b = ParseBlock(ops);
  std::vector<PlacedJournal> j;
  return ledger_apply_block_placed(st, b, j);
}
LedgerReject RejectByName(const std::string& n) {
  static const std::map<std::string, LedgerReject> m{
      {"Ok", LedgerReject::Ok},
      {"CommitmentIsEmpty", LedgerReject::CommitmentIsEmpty},
      {"InputNotInState", LedgerReject::InputNotInState},
      {"CapacityExhausted", LedgerReject::CapacityExhausted},
      {"IndexOutOfRange", LedgerReject::IndexOutOfRange},
      {"InputSlotMismatch", LedgerReject::InputSlotMismatch},
      {"InputSlotConsumed", LedgerReject::InputSlotConsumed},
      {"OutputSlotOccupied", LedgerReject::OutputSlotOccupied},
  };
  auto it = m.find(n);
  BOOST_REQUIRE_MESSAGE(it != m.end(), "unmapped reject name '" << n << "'");
  return it->second;
}
}

BOOST_AUTO_TEST_SUITE(placement_kat)

BOOST_AUTO_TEST_CASE(explicit_placement_matches_conformance) {
  std::ifstream f("conformance/placement_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/placement_kats.json (run from repo root)");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse placement_kats.json");

  const int depth = j["tree_depth"].getInt<int>();
  const std::string seed_ops = j["seed_ops"].get_str();
  const std::string seed_root = j["seed_root"].get_str();

  {
    LedgerState st(depth);
    BOOST_REQUIRE_EQUAL((int)ApplyOps(st, seed_ops), (int)LedgerReject::Ok);
    BOOST_REQUIRE_MESSAGE(W12Hex(st.root()) == seed_root,
                          "seed root: node " << W12Hex(st.root()) << " != KAT " << seed_root);
  }

  auto seeded_then = [&](const std::string& ops) {
    LedgerState st(depth);
    BOOST_REQUIRE_EQUAL((int)ApplyOps(st, seed_ops), (int)LedgerReject::Ok);
    BOOST_REQUIRE_EQUAL((int)ApplyOps(st, ops), (int)LedgerReject::Ok);
    return W12Hex(st.root());
  };
  const std::string pol = seeded_then(j["policy"]["ops"].get_str());
  const std::string alt = seeded_then(j["alternate"]["ops"].get_str());
  BOOST_CHECK_MESSAGE(pol == j["policy"]["root"].get_str(),
                      "policy root: node " << pol << " != KAT " << j["policy"]["root"].get_str());
  BOOST_CHECK_MESSAGE(alt == j["alternate"]["root"].get_str(),
                      "alternate root: node " << alt << " != KAT " << j["alternate"]["root"].get_str());
  BOOST_CHECK_MESSAGE(pol != alt, "policy and alternate roots MUST differ (placement is slot-sensitive)");

  {
    const UniValue& a = j["a52"];
    LedgerState st(depth);
    BOOST_REQUIRE_EQUAL((int)ApplyOps(st, seed_ops), (int)LedgerReject::Ok);
    BOOST_REQUIRE_EQUAL((int)ApplyOps(st, a["setup_ops"].get_str()), (int)LedgerReject::Ok);
    BOOST_CHECK_MESSAGE(W12Hex(st.root()) == a["setup_root"].get_str(), "a52 setup root mismatch");
    BOOST_REQUIRE_EQUAL((int)ApplyOps(st, a["ops"].get_str()), (int)LedgerReject::Ok);
    BOOST_CHECK_MESSAGE(W12Hex(st.root()) == a["root"].get_str(), "a52 root mismatch");
  }

  const UniValue& negs = j["negatives"];
  BOOST_REQUIRE_MESSAGE(negs.isArray() && negs.size() > 0, "no negatives");
  for (size_t i = 0; i < negs.size(); ++i) {
    const UniValue& n = negs[i];
    const std::string name = n["name"].get_str();
    LedgerState st(depth);
    BOOST_REQUIRE_EQUAL((int)ApplyOps(st, seed_ops), (int)LedgerReject::Ok);
    const LedgerReject rc = ApplyOps(st, n["ops"].get_str());
    BOOST_CHECK_MESSAGE(rc == RejectByName(n["reject"].get_str()),
                        "[" << name << "] expected reject " << n["reject"].get_str() << ", got ordinal " << (int)rc);
    BOOST_CHECK_MESSAGE(W12Hex(st.root()) == seed_root,
                        "[" << name << "] a rejected block must leave the state at seed_root (rolled back)");
  }
}

BOOST_AUTO_TEST_CASE(matured_coinbase_placement_negatives_roll_back) {
  std::ifstream f("conformance/placement_kats.json");
  BOOST_REQUIRE_MESSAGE(f.good(), "cannot open conformance/placement_kats.json (run from repo root)");
  std::stringstream ss;
  ss << f.rdbuf();
  UniValue j;
  BOOST_REQUIRE_MESSAGE(j.read(ss.str()), "cannot parse placement_kats.json");
  const int depth = j["tree_depth"].getInt<int>();
  const std::string seed_ops = j["seed_ops"].get_str();
  const std::string seed_root = j["seed_root"].get_str();
  BOOST_REQUIRE_EQUAL(depth, 30);

  // Seed occupies slots 0..2; 2^30 is the first out-of-range slot at depth 30.
  const std::string c =
      "6540fd7c3cc00d63177f390c0a63f655304b158f6d1fd77e69c65f7d30aef78d676971410d473dd97b550ac87ed319a8";
  const std::string c2 =
      "0000000100000002000000030000000400000005000000060000000700000008000000090000000a0000000b0000000c";
  auto seeded_apply = [&](const std::string& ops, std::string& root_out) {
    LedgerState st(depth);
    BOOST_REQUIRE_EQUAL((int)ApplyOps(st, seed_ops), (int)LedgerReject::Ok);
    BOOST_REQUIRE_EQUAL(W12Hex(st.root()), seed_root);
    const LedgerReject rc = ApplyOps(st, ops);
    root_out = W12Hex(st.root());
    return rc;
  };

  std::string root;
  BOOST_CHECK_EQUAL((int)seeded_apply("M3=" + c, root), (int)LedgerReject::Ok);
  BOOST_CHECK_MESSAGE(root != seed_root, "control: a matured insert at a free slot moves the root");

  struct Neg {
    const char* name;
    std::string ops;
    LedgerReject want;
  };
  const Neg negs[] = {
      {"matured_occupied", "M1=" + c, LedgerReject::OutputSlotOccupied},
      {"matured_out_of_range", "M1073741824=" + c, LedgerReject::IndexOutOfRange},
      {"matured_ok_then_occupied", "M3=" + c + ",M2=" + c2, LedgerReject::OutputSlotOccupied},
      {"matured_twice_same_slot", "M3=" + c + ",M3=" + c2, LedgerReject::OutputSlotOccupied},
      {"matured_ok_then_tx_out_of_range", "M3=" + c + ";C1073741824=" + c2, LedgerReject::IndexOutOfRange},
  };
  for (const Neg& n : negs) {
    const LedgerReject rc = seeded_apply(n.ops, root);
    BOOST_CHECK_MESSAGE(rc == n.want, "[" << n.name << "] got ordinal " << (int)rc);
    BOOST_CHECK_MESSAGE(root == seed_root, "[" << n.name << "] rejected block must leave the state at seed_root");
  }
}

BOOST_AUTO_TEST_CASE(spend_at_placed_rejects_empty_commitment) {
  LedgerState st(30);
  W12 live{};
  live[0] = 7;
  // Place a live coin at slot 1, leaving a hole at slot 0 (h = 2, holes = {[0, 1)}).
  PlacedLedgerBlock seed;
  seed.coinbase_matured = {{live, 1}};
  std::vector<PlacedJournal> j;
  BOOST_REQUIRE(ledger_apply_block_placed(st, seed, j) == LedgerReject::Ok);
  const W12 root_before = st.root();

  // Spending W12ZERO at a hole slot (0) or an unallocated slot (5) must return InputSlotMismatch
  // without aborting or corrupting allocator invariants.
  for (uint64_t bad_slot : {uint64_t{0}, uint64_t{5}}) {
    PlacedLedgerBlock bad;
    bad.txs.push_back({{{W12ZERO, bad_slot}}, {}});
    std::vector<PlacedJournal> bj;
    BOOST_CHECK(ledger_apply_block_placed(st, bad, bj) == LedgerReject::InputSlotMismatch);
    BOOST_CHECK(st.root() == root_before);
    BOOST_CHECK(st.alloc.holes_canonical());
  }
}

BOOST_AUTO_TEST_SUITE_END()
