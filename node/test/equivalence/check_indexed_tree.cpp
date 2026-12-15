// Cross-implementation gate for the indexed Merkle tree (C++ side).
//
// Replays the index-keyed insert/remove stream from indexed_tree_corpus.txt, which the Rust oracle
// writes with the gen_indexed_corpus binary. After each checkpoint the incremental root must match
// both the oracle root and the C++ full rebuild, and every membership proof in the corpus must
// recompute to the current root. Exits non-zero on any mismatch.
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include "indexed_tree.hpp"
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

int main() {
  std::ifstream f("indexed_tree_corpus.txt");
  if (!f) {
    printf("cannot open indexed_tree_corpus.txt (run: cargo run --release --bin gen_indexed_corpus)\n");
    return 2;
  }
  std::string line;
  int depth = LEDGER_DEPTH;
  IndexedTree* t = nullptr;
  int pass = 0, fail = 0, ops = 0, roots = 0, mems = 0;
  while (std::getline(f, line)) {
    std::istringstream ss(line);
    std::string tag;
    ss >> tag;
    if (tag == "depth") {
      ss >> depth;
      delete t;
      t = new IndexedTree(depth);
    } else if (tag == "op") {
      std::string op;
      uint64_t idx;
      ss >> op >> idx;
      if (op == "insert") {
        std::string h;
        ss >> h;
        t->insert_at(idx, parse(h));
      } else {
        t->remove_at(idx);
      }
      ops++;
    } else if (tag == "root") {
      std::string h;
      ss >> h;
      W12 want = parse(h), got = t->root();
      roots++;
      if (got == want && got == t->root_full()) {
        pass++;
      } else {
        fail++;
        printf("  FAIL root @op %d\n    C++ inc : %s\n    C++ full: %s\n    Rust    : %s\n",
               ops,
               hex(got).c_str(),
               hex(t->root_full()).c_str(),
               hex(want).c_str());
      }
    } else if (tag == "mem") {
      uint64_t idx;
      std::string leafh, bitstr;
      ss >> idx >> leafh >> bitstr;
      W12 leaf = parse(leafh);
      std::vector<bool> bits;
      for (char ch : bitstr)
        bits.push_back(ch == '1');
      std::vector<W12> path;
      std::string ph;
      while (ss >> ph)
        path.push_back(parse(ph));
      W12 r = recompute(leaf, bits, path);
      mems++;
      if (r == t->root()) {
        pass++;
      } else {
        fail++;
        printf("  FAIL membership @index %llu\n", (unsigned long long)idx);
      }
    }
  }
  delete t;
  printf(
      "==== C++ indexed-tree vs Rust oracle (positional gate): %d roots, %d mem-proofs, %d ops | %d passed, %d failed ====\n",
      roots,
      mems,
      ops,
      pass,
      fail);
  return fail == 0 ? 0 : 1;
}
