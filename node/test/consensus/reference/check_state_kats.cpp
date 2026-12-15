// Conformance check for the state model (width-24) against conformance/state_kats.json.
// Recomputes the roots through the independent C++ ledger (indexed_ledger.hpp), so any divergence
// from the Rust state semantics fails. Commitment values are read from the KAT; roots are derived.
// Covers the create/spend root round-trip and a block apply (matured coinbase, then tx outputs).
// Usage: check_state_kats [path to state_kats.json]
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
static std::string sfield(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t q1 = js.find('"', js.find(':', k) + 1), q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint64_t nfield(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t c = js.find(':', k) + 1;
  while (c < js.size() && (js[c] == ' ' || js[c] == '\t'))
    c++;
  return std::strtoull(js.c_str() + c, nullptr, 10);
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

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/state_kats.json";
  std::string js = slurp(path);
  int pass = 0, fail = 0;
  auto chk = [&](const char* n, bool ok) {
    if (ok) {
      pass++;
      std::printf("  OK   %s\n", n);
    } else {
      fail++;
      std::printf("  FAIL %s\n", n);
    }
  };

  chk("tree_depth == LEDGER_DEPTH", (int)nfield(js, "tree_depth") == LEDGER_DEPTH);
  const std::string r0 = sfield(js, "r0"), r1 = sfield(js, "r1"), r2 = sfield(js, "r2");
  chk("r_genesis == root_trip.r0", sfield(js, "r_genesis") == r0);

  {
    LedgerState st;
    LedgerJournal j;
    chk("empty ledger root == r0", hexw(st.root()) == r0);
    W12 cm = word_from_hex(sfield(js, "create_commitment"));
    chk("create() == Ok", st.create(cm, j) == LedgerReject::Ok);
    chk("root after create == r1", hexw(st.root()) == r1);
    LedgerJournal j2;
    chk("spend() == Ok", st.spend(cm, j2) == LedgerReject::Ok);
    chk("root after spend == r2", hexw(st.root()) == r2);
    chk("r2 == r0 (connect/disconnect is a round-trip)", r2 == r0);
  }

  {
    LedgerState sb;
    LedgerBlock blk;
    blk.coinbase_matured.push_back(word_from_hex(sfield(js, "matured_coinbase_commitment")));
    LedgerBlock::Tx tx;
    tx.outputs.push_back(word_from_hex(sfield(js, "tx_output_commitment")));
    blk.txs.push_back(tx);
    std::vector<LedgerJournal> journal;
    chk("ledger_apply_block == Ok", ledger_apply_block(sb, blk, journal) == LedgerReject::Ok);
    chk("root after apply_block == apply_root", hexw(sb.root()) == sfield(js, "apply_root"));
  }

  std::printf("==== check_state_kats: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
