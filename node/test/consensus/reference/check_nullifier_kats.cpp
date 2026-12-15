// Conformance KAT for the nullifier indexed Merkle tree (spec def:nullifierset).
// Reproduces conformance/nullifier_kats.json with the NullifierTree component: genesis root,
// sentinel leaf, and the roots and low-leaf paths after inserting nullifiers 1, 6, 5, 4 (tail
// append, interior splice, new maximum). It also checks replay rejection, chain separation, and
// that revert_to restores the exact prior root after a reorg (rule:reorg). Two forked probes
// confirm that a missing sentinel or a missing journalled low leaf aborts instead of corrupting
// the tree.
//
//   c++ -std=c++17 -O2 check_nullifier_kats.cpp -o /tmp/check_v3_nullifier_kats
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <fstream>
#include <sstream>
#include <csignal>
#include <sys/wait.h>
#include <unistd.h>
#include "nullifier_tree.hpp"
using specie_core::W12;
using specie_core::NullifierTree;

static std::string hexw(const W12& w) {
  char buf[9];
  std::string s;
  for (uint32_t limb : w) {
    std::snprintf(buf, sizeof buf, "%08x", limb);
    s += buf;
  }
  return s;
}
static std::string slurp(const char* path) {
  std::ifstream f(path);
  if (!f) {
    std::fprintf(stderr, "FAIL: cannot open %s\n", path);
    std::exit(1);
  }
  std::stringstream ss;
  ss << f.rdbuf();
  return ss.str();
}
static std::string field(const std::string& js, const std::string& key) {
  size_t k = js.find("\"" + key + "\"");
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s not found\n", key.c_str());
    std::exit(1);
  }
  size_t q1 = js.find('"', js.find(':', k) + 1);
  size_t q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static std::string nth_post_root(const std::string& js, int n) {
  size_t pos = 0;
  for (int i = 0; i <= n; i++) {
    pos = js.find("\"post_root\"", i == 0 ? 0 : pos + 1);
    if (pos == std::string::npos) {
      std::fprintf(stderr, "FAIL: post_root #%d missing\n", n);
      std::exit(1);
    }
  }
  size_t q1 = js.find('"', js.find(':', pos) + 1);
  size_t q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static void req(bool ok, const char* what) {
  if (!ok) {
    std::fprintf(stderr, "FAIL: %s\n", what);
    std::exit(1);
  }
}
static W12 parse_w12(const std::string& hex) {
  req(hex.size() == 96, "w12 hex must be 96 chars");
  W12 w{};
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)std::strtoul(hex.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/nullifier_kats.json";
  std::string js = slurp(path);

  NullifierTree t;
  req(hexw(t.root()) == field(js, "genesis_root"), "genesis_root");
  req(hexw(t.root()) != field(js, "r_genesis"), "genesis_root must != r_genesis");
  req(hexw(NullifierTree::leaf_hash(t.leaves[0])) == field(js, "sentinel_leaf"), "sentinel_leaf");

  const W12 chain_id = parse_w12(field(js, "chain_id"));
  const W12 chain_id_b = parse_w12(field(js, "chain_id_b"));
  const uint32_t seq[4] = {1, 6, 5, 4};
  for (int i = 0; i < 4; i++) {
    W12 nf = NullifierTree::limb0(seq[i]);
    W12 v = NullifierTree::nf_key(chain_id, nf);
    W12 pre = t.root();
    uint64_t low = t.low_leaf(v);
    W12 lh = NullifierTree::leaf_hash(t.leaves[low]);
    req(hexw(NullifierTree::root_from_path(low, lh, t.path(low))) == hexw(pre), "low-leaf path recomputes pre_root");
    uint64_t ni = t.insert(chain_id, nf);
    req(ni != UINT64_MAX, "insert must succeed");
    req(hexw(t.root()) == nth_post_root(js, i), "post_root");
  }

  W12 before = t.root();
  req(t.insert(chain_id, NullifierTree::limb0(1)) == UINT64_MAX, "replay must reject");
  req(hexw(t.root()) == hexw(before), "replay must not change root");

  req(t.insert(chain_id_b, NullifierTree::limb0(1)) != UINT64_MAX, "chain-separated nf must be a distinct key");
  {
    size_t obj = js.find("\"chain_separation\"");
    size_t pr = js.find("\"post_root\"", obj);
    size_t q1 = js.find('"', js.find(':', pr) + 1), q2 = js.find('"', q1 + 1);
    req(hexw(t.root()) == js.substr(q1 + 1, q2 - q1 - 1), "chain_separation post_root matches JSON");
  }

  // spec: rule:reorg
  std::string tip = hexw(t.root());
  uint64_t tip_H = t.H;
  size_t cp = t.checkpoint();
  for (uint32_t k : {7u, 8u, 9u})
    req(t.insert(chain_id, NullifierTree::limb0(k)) != UINT64_MAX, "reorg block insert");
  req(hexw(t.root()) != tip, "reorg block must change the root");
  t.revert_to(cp);
  req(hexw(t.root()) == tip, "disconnect must restore the exact prior root");
  req(t.H == tip_H, "disconnect must rewind H");

  {
    pid_t pid = fork();
    req(pid >= 0, "fork for the sentinel-less guard probe");
    if (pid == 0) {
      std::signal(SIGABRT, SIG_DFL);
      NullifierTree t;
      t.leaves.clear();
      (void)t.insert(NullifierTree::limb0(1), NullifierTree::limb0(7));
      _exit(0);
    }
    int st = 0;
    req(waitpid(pid, &st, 0) == pid, "guard probe reaped");
    req(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, "sentinel-less insert fail-closes (no silent map-insert)");
  }

  {
    pid_t pid = fork();
    req(pid >= 0, "fork for the absent-low-leaf undo probe");
    if (pid == 0) {
      std::signal(SIGABRT, SIG_DFL);
      NullifierTree u;
      uint64_t j = u.insert(NullifierTree::limb0(1), NullifierTree::limb0(7));
      if (j == UINT64_MAX || u.journal.size() != 1)
        _exit(3);
      uint64_t low = u.journal.back().low_index;
      if (u.leaves.erase(low) != 1)
        _exit(4);
      (void)u.revert_last();
      _exit(0);
    }
    int st = 0;
    req(waitpid(pid, &st, 0) == pid, "undo probe reaped");
    req(!(WIFEXITED(st) && (WEXITSTATUS(st) == 3 || WEXITSTATUS(st) == 4)), "undo probe SETUP succeeded");
    req(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, "revert_last fail-closes on an absent journalled low leaf");
  }

  std::printf(
      "check_nullifier_kats: OK (genesis + sentinel + 4 inserts + replay reject + chain-separation + reorg round-trip, sentinel-less + absent-low-leaf-undo fail-close, vs JSON)\n");
  return 0;
}
