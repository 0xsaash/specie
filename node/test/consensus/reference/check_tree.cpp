// State-tree cross-implementation check (C++ side).
// Reads tree_corpus.txt, an operation stream produced by the Rust-native state tree. It replays each
// insert and remove on the C++ StateTree and requires every recorded root to match byte for byte.
// It also recomputes the root from each membership and non-membership proof in the corpus and
// requires it to equal the current root. Exit code is 0 only if every check passes; an unknown or
// malformed line, or a corpus without a root, a membership proof, a non-membership proof and at
// least one insert and one delete, exits 2.
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include "state_tree.hpp"
using namespace specie_core;

static int line_no = 0;
[[noreturn]] static void die(const std::string& why, const std::string& line) {
  printf("FAIL: tree_corpus.txt line %d: %s: '%.100s'\n", line_no, why.c_str(), line.c_str());
  exit(2);
}
static W12 parse(const std::string& h, const std::string& line) {
  if (h.size() != 96)
    die("word hex is not 96 characters", line);
  W12 w;
  for (int i = 0; i < 12; i++) {
    const std::string limb = h.substr(i * 8, 8);
    char* end = nullptr;
    w[i] = (uint32_t)strtoul(limb.c_str(), &end, 16);
    if (end != limb.c_str() + 8)
      die("word hex has a non-hex character", line);
  }
  return w;
}
static std::string hex(const W12& w) {
  char b[80];
  std::string s;
  for (int i = 0; i < 12; i++) {
    snprintf(b, sizeof b, "%08X", w[i]);
    s += b;
  }
  return s;
}

int main() {
  std::ifstream f("tree_corpus.txt");
  if (!f) {
    printf("cannot open tree_corpus.txt\n");
    return 2;
  }
  std::string line;
  int depth = 0;
  StateTree* t = nullptr;
  W12 corpus_root{};
  int pass = 0, fail = 0, inserts = 0, deletes = 0, roots = 0, mems = 0, nons = 0;
  bool have_root = false;
  while (std::getline(f, line)) {
    line_no++;
    std::istringstream ss(line);
    std::string tag;
    ss >> tag;
    auto done = [&]() {
      std::string extra;
      if (ss.fail() || (ss >> extra))
        die("wrong number of fields", line);
    };
    if (tag != "depth" && !t)
      die("line before the depth line", line);
    if (tag == "depth") {
      if (t)
        die("second depth line", line);
      ss >> depth;
      done();
      t = new StateTree(depth);
    } else if (tag == "op") {
      std::string op, h;
      ss >> op >> h;
      done();
      W12 c = parse(h, line);
      if (op == "insert") {
        t->insert(c);
        inserts++;
      } else if (op == "delete") {
        t->remove(c);
        deletes++;
      } else {
        die("unknown op", line);
      }
    } else if (tag == "root") {
      std::string h;
      ss >> h;
      done();
      corpus_root = parse(h, line);
      have_root = true;
      roots++;
      W12 r = t->root();
      bool ok = (r == corpus_root);
      if (ok) {
        pass++;
        printf("  OK   root matches Rust-native (%s...)\n", hex(r).substr(0, 12).c_str());
      } else {
        fail++;
        printf("  FAIL root\n    C++ : %s\n    Rust: %s\n", hex(r).c_str(), hex(corpus_root).c_str());
      }
    } else if (tag == "mem" || tag == "non") {
      if (!have_root)
        die("proof before any root line", line);
      std::string keyh, bitstr;
      ss >> keyh >> bitstr;
      if (ss.fail() || bitstr.find_first_not_of("01") != std::string::npos)
        die("malformed proof", line);
      W12 key = parse(keyh, line);
      std::vector<bool> bits;
      for (char ch : bitstr)
        bits.push_back(ch == '1');
      std::vector<W12> path;
      std::string ph;
      while (ss >> ph)
        path.push_back(parse(ph, line));
      if (path.size() != bits.size())
        die("proof path length differs from its bit count", line);
      (tag == "mem" ? mems : nons)++;
      W12 leaf = (tag == "mem") ? key : W12ZERO;
      W12 r = recompute(leaf, bits, path);
      bool ok = (r == corpus_root);
      if (ok) {
        pass++;
        printf("  OK   %s proof verifies vs root\n", tag == "mem" ? "membership" : "non-membership");
      } else {
        fail++;
        printf("  FAIL %s proof\n", tag.c_str());
      }
    } else {
      die("unrecognised tag", line);
    }
  }
  if (roots < 1 || mems < 1 || nons < 1 || inserts < 1 || deletes < 1) {
    printf("FAIL: tree_corpus.txt has %d root(s), %d membership, %d non-membership proof(s), %d insert(s), %d "
           "delete(s); each must be at least 1\n",
           roots,
           mems,
           nons,
           inserts,
           deletes);
    return 2;
  }
  printf("==== C++ state-tree vs Rust-native: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
