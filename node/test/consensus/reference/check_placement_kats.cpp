// Explicit-placement known-answer test: the C++ reproducer of conformance/placement_kats.json.
// Replays every vector through ledger_apply_block_placed (indexed_ledger.hpp) and compares the
// resulting roots and rejection reasons with the Rust oracle's. Also checks that the C++ reference
// placement policy reproduces the oracle's slot assignment, that the legacy applicator reaches the
// same root, that negative vectors reject without touching state, and that sparse placement keeps
// the producer policy usable (holes, not capacity exhaustion). Usage: check_placement_kats [json].
#include "indexed_ledger.hpp"
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
using namespace specie_core;
static std::string slurp(const char* p) {
  std::ifstream f(p);
  if (!f) {
    std::fprintf(stderr, "FAIL: cannot open %s\n", p);
    std::exit(1);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}
static W12 word_from_hex(const std::string& s) {
  W12 w{};
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
static std::string hexw(const W12& w) {
  char buf[9];
  std::string s;
  for (int i = 0; i < 12; i++) {
    std::snprintf(buf, sizeof buf, "%08x", w[i]);
    s += buf;
  }
  return s;
}
static std::string sfield_from(const std::string& js, const std::string& key, size_t from, size_t* next = nullptr) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t q1 = js.find('"', js.find(':', k) + 1), q2 = js.find('"', q1 + 1);
  if (next)
    *next = q2 + 1;
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static PlacedLedgerBlock parse_ops(const std::string& ops) {
  PlacedLedgerBlock b;
  std::stringstream txs(ops);
  std::string txstr;
  bool first = true;
  while (std::getline(txs, txstr, ';')) {
    PlacedLedgerBlock::Tx tx;
    std::stringstream opss(txstr);
    std::string op;
    while (std::getline(opss, op, ',')) {
      if (op.empty())
        continue;
      char kind = op[0];
      size_t eq = op.find('=');
      uint64_t slot = std::strtoull(op.substr(1, eq - 1).c_str(), nullptr, 10);
      W12 c = word_from_hex(op.substr(eq + 1));
      if (kind == 'M')
        b.coinbase_matured.push_back({c, slot});
      else if (kind == 'D')
        tx.inputs.push_back({c, slot});
      else if (kind == 'C')
        tx.outputs.push_back({c, slot});
      else {
        std::fprintf(stderr, "FAIL: bad op %s\n", op.c_str());
        std::exit(1);
      }
    }
    if (!first || !tx.inputs.empty() || !tx.outputs.empty())
      b.txs.push_back(tx);
    first = false;
  }
  return b;
}
static const char* rname(LedgerReject r) {
  switch (r) {
  case LedgerReject::Ok:
    return "Ok";
  case LedgerReject::CommitmentIsEmpty:
    return "CommitmentIsEmpty";
  case LedgerReject::InputNotInState:
    return "InputNotInState";
  case LedgerReject::CapacityExhausted:
    return "CapacityExhausted";
  case LedgerReject::IndexOutOfRange:
    return "IndexOutOfRange";
  case LedgerReject::InputSlotMismatch:
    return "InputSlotMismatch";
  case LedgerReject::InputSlotConsumed:
    return "InputSlotConsumed";
  case LedgerReject::OutputSlotOccupied:
    return "OutputSlotOccupied";
  }
  return "?";
}
int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/placement_kats.json";
  std::string js = slurp(path);
  int pass = 0, fail = 0;
  auto chk = [&](const std::string& n, bool ok) {
    if (ok) {
      pass++;
      std::printf("  OK   %s\n", n.c_str());
    } else {
      fail++;
      std::printf("  FAIL %s\n", n.c_str());
    }
  };
  std::vector<PlacedJournal> j;
  const std::string seed_ops = sfield_from(js, "seed_ops", 0);
  const std::string seed_root = sfield_from(js, "seed_root", 0);
  auto make_seed = [&](LedgerState& st) {
    std::vector<PlacedJournal> sj;
    if (ledger_apply_block_placed(st, parse_ops(seed_ops), sj) != LedgerReject::Ok) {
      std::fprintf(stderr, "FAIL: seed\n");
      std::exit(1);
    }
  };
  {
    LedgerState seed;
    make_seed(seed);
    chk("seed_root", hexw(seed.root()) == seed_root);
  }
  {
    size_t p = js.find("\"policy\"");
    PlacedLedgerBlock pb = parse_ops(sfield_from(js, "ops", p));
    LedgerState st;
    make_seed(st);
    chk("policy: placed apply Ok", ledger_apply_block_placed(st, pb, j) == LedgerReject::Ok);
    chk("policy: root", hexw(st.root()) == sfield_from(js, "root", p));
    LedgerBlock lb;
    for (auto& [c, i] : pb.coinbase_matured)
      lb.coinbase_matured.push_back(c);
    for (auto& tx : pb.txs) {
      LedgerBlock::Tx t;
      for (auto& [c, i] : tx.inputs)
        t.inputs.push_back(c);
      for (auto& [c, i] : tx.outputs)
        t.outputs.push_back(c);
      lb.txs.push_back(t);
    }
    LedgerState st2;
    make_seed(st2);
    st2.alloc.h = 3;
    PlacedLedgerBlock mine;
    chk("policy: C++ assign_placement Ok", ledger_assign_placement(st2, lb, mine) == LedgerReject::Ok);
    bool same = mine.coinbase_matured == pb.coinbase_matured && mine.txs.size() == pb.txs.size();
    for (size_t k = 0; same && k < mine.txs.size(); k++)
      same = mine.txs[k].inputs == pb.txs[k].inputs && mine.txs[k].outputs == pb.txs[k].outputs;
    chk("policy: C++ reference policy reproduces the Rust placement slot-for-slot", same);
    std::vector<LedgerJournal> lj;
    chk("policy: legacy ledger_apply_block Ok", ledger_apply_block(st2, lb, lj) == LedgerReject::Ok);
    chk("policy: legacy root == placed root", hexw(st2.root()) == sfield_from(js, "root", p));
  }
  {
    size_t p = js.find("\"alternate\"");
    LedgerState st;
    make_seed(st);
    chk("alternate: placed apply Ok",
        ledger_apply_block_placed(st, parse_ops(sfield_from(js, "ops", p)), j) == LedgerReject::Ok);
    chk("alternate: root", hexw(st.root()) == sfield_from(js, "root", p));
    chk("alternate: root != policy root", sfield_from(js, "root", p) != sfield_from(js, "root", js.find("\"policy\"")));
  }
  {
    size_t p = js.find("\"a52\"");
    LedgerState st;
    make_seed(st);
    chk("a52: setup Ok",
        ledger_apply_block_placed(st, parse_ops(sfield_from(js, "setup_ops", p)), j) == LedgerReject::Ok);
    chk("a52: setup_root", hexw(st.root()) == sfield_from(js, "setup_root", p));
    size_t q = js.find("\"ops\"", js.find("\"setup_root\"", p));
    chk("a52: equal commitments at distinct slots both consumed (leaf identity) Ok",
        ledger_apply_block_placed(st, parse_ops(sfield_from(js, "ops", q)), j) == LedgerReject::Ok);
    chk("a52: root", hexw(st.root()) == sfield_from(js, "root", q));
  }
  {
    size_t p = js.find("\"negatives\"");
    size_t cur = p;
    int n = 0;
    while (true) {
      size_t k = js.find("\"name\"", cur);
      if (k == std::string::npos)
        break;
      size_t nx;
      std::string name = sfield_from(js, "name", k, &nx);
      std::string ops = sfield_from(js, "ops", nx, &nx);
      std::string want = sfield_from(js, "reject", nx, &nx);
      LedgerState st;
      make_seed(st);
      LedgerReject r = ledger_apply_block_placed(st, parse_ops(ops), j);
      chk("negative " + name + ": rejects " + want, std::string(rname(r)) == want);
      chk("negative " + name + ": state untouched", hexw(st.root()) == seed_root);
      cur = nx;
      n++;
    }
    chk("negatives: exactly 11 vectors ran", n == 11);
  }
  {
    LedgerState st;
    W12 c1 = word_from_hex(
        "1f3779b01f3779b11f3779b21f3779b31f3779b41f3779b51f3779b61f3779b71f3779b81f3779b91f3779ba1f3779bb");
    W12 c2 = c1;
    c2[0] ^= 1;
    W12 c3 = c1;
    c3[0] ^= 2;
    W12 c4 = c1;
    c4[0] ^= 3;
    const uint64_t top = LEDGER_CAPACITY - 1;
    PlacedLedgerBlock pb;
    {
      PlacedLedgerBlock::Tx t;
      t.outputs.push_back({c1, top});
      pb.txs.push_back(t);
    }
    std::vector<PlacedJournal> j;
    chk("sparse: a coin at the last index applies", ledger_apply_block_placed(st, pb, j) == LedgerReject::Ok);
    chk("sparse: high-water == CAPACITY, one hole [0, top)",
        st.alloc.h == LEDGER_CAPACITY && st.alloc.holes.size() == 1 && st.alloc.holes.begin()->first == 0 &&
            st.alloc.holes.begin()->second == top);
    LedgerBlock lb;
    {
      LedgerBlock::Tx t;
      t.outputs = {c2, c3};
      lb.txs.push_back(t);
    }
    PlacedLedgerBlock mine;
    chk("sparse: the policy still places (not CapacityExhausted)",
        ledger_assign_placement(st, lb, mine) == LedgerReject::Ok);
    chk("sparse: lowest empty slots first (0, 1)",
        mine.txs.size() == 1 && mine.txs[0].outputs.size() == 2 && mine.txs[0].outputs[0].second == 0 &&
            mine.txs[0].outputs[1].second == 1);
    std::vector<PlacedJournal> j2;
    chk("sparse: applies at 0,1; the hole shrank from the bottom",
        ledger_apply_block_placed(st, mine, j2) == LedgerReject::Ok && st.alloc.holes.begin()->first == 2);
    PlacedLedgerBlock sp;
    {
      PlacedLedgerBlock::Tx t;
      t.inputs.push_back({c1, top});
      t.outputs.push_back({c4, 2});
      sp.txs.push_back(t);
    }
    std::vector<PlacedJournal> j3;
    chk("sparse: spend of the top coin applies", ledger_apply_block_placed(st, sp, j3) == LedgerReject::Ok);
    {
      LedgerBlock lb4;
      LedgerBlock::Tx t;
      t.outputs = {c3};
      lb4.txs.push_back(t);
      PlacedLedgerBlock m4;
      chk("sparse: the policy takes the lowest hole slot (3) before the freed top slot",
          ledger_assign_placement(st, lb4, m4) == LedgerReject::Ok && m4.txs[0].outputs[0].second == 3);
    }
    ledger_revert_placed(st, j3);
    chk("sparse: revert rebuilds the bookkeeping (top occupied again, slot 2 the minimum)",
        st.tree.get(top) == c1 && st.alloc.free.empty() && st.alloc.pending.empty() &&
            st.alloc.holes.begin()->first == 2);
  }
  std::printf("==== check_placement_kats: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
