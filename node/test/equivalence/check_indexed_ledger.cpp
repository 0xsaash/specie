// Cross-implementation gate for the indexed ledger state machine (C++ side).
//
// Replays a block stream produced by the Rust oracle through the C++ ledger (allocator, index map,
// apply_block, revert) and checks root, allocator height, free set and reject code against the
// oracle after every block, including invalid blocks that both sides must reject identically
// and revert round-trips. The corpus file is indexed_ledger_corpus.txt, written by the
// gen_indexed_ledger_corpus binary; an optional argument gives its path.
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <vector>
#include "indexed_ledger.hpp"
using namespace specie_core;

static W12 parse(const std::string& h) {
  W12 w;
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)strtoul(h.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
static std::string hex(const W12& w) {
  char b[16];
  std::string s;
  for (int i = 0; i < 12; i++) {
    snprintf(b, sizeof b, "%08X", w[i]);
    s += b;
  }
  return s;
}
static const char* rname(LedgerReject r) {
  switch (r) {
  case LedgerReject::Ok:
    return "ok";
  case LedgerReject::CommitmentIsEmpty:
    return "empty";
  case LedgerReject::InputNotInState:
    return "absent";
  case LedgerReject::CapacityExhausted:
    return "exhausted";
  }
  return "?";
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "indexed_ledger_corpus.txt";
  std::ifstream f(path);
  if (!f) {
    printf("cannot open %s (cargo run --release --bin gen_indexed_ledger_corpus)\n", path);
    return 2;
  }
  int depth = LEDGER_DEPTH;
  LedgerState* st = nullptr;
  std::vector<LedgerJournal> last_journal;
  LedgerBlock cur;
  bool in_block = false;
  int pending_tx_out = 0;
  bool reading_inputs = false;
  int pass = 0, fail = 0, blocks = 0, rejects = 0, reverts = 0;

  std::string line;
  while (std::getline(f, line)) {
    std::istringstream ss(line);
    std::string tag;
    ss >> tag;
    if (tag == "depth") {
      ss >> depth;
      delete st;
      st = new LedgerState(depth);
    } else if (tag == "B") {
      cur = LedgerBlock{};
      in_block = true;
      int nmat, ntx;
      ss >> nmat >> ntx;
      (void)nmat;
      (void)ntx;
    } else if (tag == "M") {
      std::string h;
      ss >> h;
      cur.coinbase_matured.push_back(parse(h));
    } else if (tag == "T") {
      int nin, nout;
      ss >> nin >> nout;
      cur.txs.push_back({});
      (void)nin;
      (void)nout;
    } else if (tag == "I") {
      std::string h;
      ss >> h;
      cur.txs.back().inputs.push_back(parse(h));
    } else if (tag == "O") {
      std::string h;
      ss >> h;
      cur.txs.back().outputs.push_back(parse(h));
    } else if (tag == "E") {
      std::string want;
      ss >> want;
      LedgerReject r = ledger_apply_block(*st, cur, last_journal);
      blocks++;
      if (want != "ok")
        rejects++;
      if (std::string(rname(r)) == want) {
        pass++;
      } else {
        fail++;
        printf("  FAIL block %d: reject C++=%s Rust=%s\n", blocks, rname(r), want.c_str());
      }
      in_block = false;
    } else if (tag == "S") {
      std::string rh;
      uint64_t H;
      std::string freecsv;
      ss >> rh >> H >> freecsv;
      W12 want_root = parse(rh);
      std::set<uint64_t> want_free;
      if (freecsv != "--") {
        std::stringstream fs(freecsv);
        std::string tok;
        while (std::getline(fs, tok, ','))
          if (!tok.empty())
            want_free.insert(strtoull(tok.c_str(), nullptr, 10));
      }
      bool ok = (st->root() == want_root) && (st->tree.root() == st->tree.root_full()) && (st->alloc.h == H) &&
                (st->alloc.free == want_free);
      if (ok) {
        pass++;
      } else {
        fail++;
        printf(
            "  FAIL state after block %d:\n    root  C++=%s Rust=%s\n    H     C++=%llu Rust=%llu\n    free  sizes C++=%zu Rust=%zu\n    incr==full: %d\n",
            blocks,
            hex(st->root()).c_str(),
            hex(want_root).c_str(),
            (unsigned long long)st->alloc.h,
            (unsigned long long)H,
            st->alloc.free.size(),
            want_free.size(),
            st->tree.root() == st->tree.root_full());
      }
    } else if (tag == "R") {
      ledger_revert(*st, last_journal);
      reverts++;
    }
    (void)pending_tx_out;
    (void)reading_inputs;
  }
  delete st;
  printf(
      "==== C++ indexed-LEDGER vs Rust oracle (positional gate, full state machine): %d blocks (%d rejects, %d reverts) | %d checks passed, %d failed ====\n",
      blocks,
      rejects,
      reverts,
      pass,
      fail);
  return fail == 0 ? 0 : 1;
}
