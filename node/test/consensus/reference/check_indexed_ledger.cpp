// Replays a reference block stream through the C++ indexed ledger and compares the results.
// For every block it checks the reject code, the root, the allocator height and the free set against
// the Rust oracle. Invalid blocks must be rejected with the same code, and reverts must restore state.
// The corpus is indexed_ledger_corpus.txt, written by the gen_indexed_ledger_corpus tool. Unknown
// tags, malformed lines, declared counts that differ from the parsed ones, and a corpus below the
// block, reject, revert or state-check floor exit 2.
// Usage: check_indexed_ledger [corpus.txt]
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
#include "indexed_ledger.hpp"
using namespace specie_core;

static int line_no = 0;
static std::string cur_line;
[[noreturn]] static void die(const std::string& why) {
  printf("FAIL: corpus line %d: %s: '%.100s'\n", line_no, why.c_str(), cur_line.c_str());
  exit(2);
}
static W12 parse(const std::string& h) {
  if (h.size() != 96)
    die("word hex is not 96 characters");
  W12 w;
  for (int i = 0; i < 12; i++) {
    const std::string limb = h.substr(i * 8, 8);
    char* end = nullptr;
    w[i] = (uint32_t)strtoul(limb.c_str(), &end, 16);
    if (end != limb.c_str() + 8)
      die("word hex has a non-hex character");
  }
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
  case LedgerReject::IndexOutOfRange:
    return "range";
  case LedgerReject::InputSlotMismatch:
    return "slot_mismatch";
  case LedgerReject::InputSlotConsumed:
    return "slot_consumed";
  case LedgerReject::OutputSlotOccupied:
    return "slot_occupied";
  }
  return "?";
}

static const int MIN_BLOCKS = 1000, MIN_REJECTS = 100, MIN_REVERTS = 100, MIN_STATE_CHECKS = 1000;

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
  size_t want_mat = 0, want_tx = 0;
  std::vector<std::pair<size_t, size_t>> want_io;
  int pass = 0, fail = 0, blocks = 0, rejects = 0, reverts = 0, state_checks = 0;

  std::string line;
  while (std::getline(f, line)) {
    line_no++;
    cur_line = line;
    std::istringstream ss(line);
    std::string tag;
    ss >> tag;
    auto done = [&]() {
      std::string extra;
      if (ss.fail() || (ss >> extra))
        die("wrong number of fields for '" + tag + "'");
    };
    auto need_block = [&]() {
      if (!in_block)
        die("'" + tag + "' outside a B..E block");
    };
    if (tag != "depth" && !st)
      die("'" + tag + "' before the depth line");
    if (tag == "depth") {
      if (st)
        die("second depth line");
      ss >> depth;
      done();
      st = new LedgerState(depth);
    } else if (tag == "B") {
      if (in_block)
        die("B before the previous block's E");
      cur = LedgerBlock{};
      want_io.clear();
      ss >> want_mat >> want_tx;
      done();
      in_block = true;
    } else if (tag == "M") {
      need_block();
      if (!cur.txs.empty())
        die("M after a T");
      std::string h;
      ss >> h;
      done();
      cur.coinbase_matured.push_back(parse(h));
    } else if (tag == "T") {
      need_block();
      size_t nin = 0, nout = 0;
      ss >> nin >> nout;
      done();
      cur.txs.push_back({});
      want_io.push_back({nin, nout});
    } else if (tag == "I" || tag == "O") {
      need_block();
      if (cur.txs.empty())
        die("'" + tag + "' before any T");
      std::string h;
      ss >> h;
      done();
      (tag == "I" ? cur.txs.back().inputs : cur.txs.back().outputs).push_back(parse(h));
    } else if (tag == "E") {
      need_block();
      std::string want;
      ss >> want;
      done();
      if (cur.coinbase_matured.size() != want_mat || cur.txs.size() != want_tx)
        die("B declared " + std::to_string(want_mat) + " M / " + std::to_string(want_tx) + " T, parsed " +
            std::to_string(cur.coinbase_matured.size()) + " / " + std::to_string(cur.txs.size()));
      for (size_t t = 0; t < cur.txs.size(); t++)
        if (cur.txs[t].inputs.size() != want_io[t].first || cur.txs[t].outputs.size() != want_io[t].second)
          die("T " + std::to_string(t) + " declared " + std::to_string(want_io[t].first) + " I / " +
              std::to_string(want_io[t].second) + " O, parsed " + std::to_string(cur.txs[t].inputs.size()) + " / " +
              std::to_string(cur.txs[t].outputs.size()));
      in_block = false;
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
    } else if (tag == "S") {
      if (in_block)
        die("S inside a block");
      std::string rh;
      uint64_t H;
      std::string freecsv;
      ss >> rh >> H >> freecsv;
      done();
      W12 want_root = parse(rh);
      std::set<uint64_t> want_free;
      if (freecsv != "--") {
        std::stringstream fs(freecsv);
        std::string tok;
        while (std::getline(fs, tok, ','))
          if (!tok.empty())
            want_free.insert(strtoull(tok.c_str(), nullptr, 10));
      }
      state_checks++;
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
      if (in_block)
        die("R inside a block");
      done();
      ledger_revert(*st, last_journal);
      reverts++;
    } else {
      die("unrecognised tag");
    }
  }
  delete st;
  if (in_block) {
    printf("FAIL: corpus ends inside a block\n");
    return 2;
  }
  printf(
      "==== C++ indexed-LEDGER vs Rust oracle (positional gate, full state machine): %d blocks (%d rejects, %d reverts) | %d state checks | %d checks passed, %d failed ====\n",
      blocks,
      rejects,
      reverts,
      state_checks,
      pass,
      fail);
  if (blocks < MIN_BLOCKS || rejects < MIN_REJECTS || reverts < MIN_REVERTS || state_checks < MIN_STATE_CHECKS) {
    printf("FAIL: corpus below floor: need >= %d blocks, %d rejects, %d reverts, %d state checks\n",
           MIN_BLOCKS,
           MIN_REJECTS,
           MIN_REVERTS,
           MIN_STATE_CHECKS);
    return 2;
  }
  return fail == 0 ? 0 : 1;
}
