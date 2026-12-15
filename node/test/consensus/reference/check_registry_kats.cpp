// Conformance check for the bridge registry (def:registry).
// Reproduces conformance/registry_kats.json over the RegistryTree component and checks every root:
// genesis, three registrations (first, tail, interior splice), a duplicate reject, an in-place lock,
// a monotone anchor advance and its non-monotone reject, the chain_id fold, and a reorg round-trip.
// It also forks child processes to confirm that degenerate trees, balance overflow, non-canonical
// limbs and broken undo contracts abort fail-closed instead of corrupting the root.
// The splice and in-place update are the divergence-prone parts, so this is a second implementation.
//
//   c++ -std=c++17 -O2 check_registry_kats.cpp -o check_registry_kats && ./check_registry_kats
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <fstream>
#include <sstream>
#include <csignal>
#include <functional>
#include <sys/wait.h>
#include <unistd.h>
#include "registry_tree.hpp"
using specie_core::W12;
using specie_core::RegistryTree;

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
static std::string field_after(const std::string& js, const std::string& anchor, const std::string& key) {
  size_t a = js.find("\"" + anchor + "\"");
  if (a == std::string::npos) {
    std::fprintf(stderr, "FAIL: anchor %s not found\n", anchor.c_str());
    std::exit(1);
  }
  size_t k = js.find("\"" + key + "\"", a);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: %s after %s not found\n", key.c_str(), anchor.c_str());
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
static void expect_sigabrt(const std::function<void()>& body, const char* what) {
  pid_t pid = fork();
  req(pid >= 0, "fork for death probe");
  if (pid == 0) {
    std::signal(SIGABRT, SIG_DFL);
    body();
    _exit(0);
  }
  int st = 0;
  req(waitpid(pid, &st, 0) == pid, "death probe reaped");
  req(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, what);
}
static void expect_sigabrt_after_setup(const std::function<bool()>& body, const char* what) {
  pid_t pid = fork();
  req(pid >= 0, "fork for death probe");
  if (pid == 0) {
    std::signal(SIGABRT, SIG_DFL);
    if (!body())
      _exit(3);
    _exit(0);
  }
  int st = 0;
  req(waitpid(pid, &st, 0) == pid, "death probe reaped");
  req(!(WIFEXITED(st) && WEXITSTATUS(st) == 3), "death probe SETUP succeeded");
  req(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, what);
}
static W12 wof(uint32_t x) {
  return RegistryTree::limb0(x);
}
static W12 noncanon() {
  return RegistryTree::limb0(specie_core::KB::P);
}
static W12 unhexw(const std::string& s) {
  W12 w{};
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
static std::vector<W12> word_array_after(const std::string& js, const std::string& anchor, const std::string& key) {
  size_t a = js.find("\"" + anchor + "\"");
  if (a == std::string::npos) {
    std::fprintf(stderr, "FAIL: anchor %s not found\n", anchor.c_str());
    std::exit(1);
  }
  size_t k = js.find("\"" + key + "\"", a);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: %s after %s not found\n", key.c_str(), anchor.c_str());
    std::exit(1);
  }
  size_t lb = js.find('[', k), rb = js.find(']', lb);
  if (lb == std::string::npos || rb == std::string::npos) {
    std::fprintf(stderr, "FAIL: %s not an array\n", key.c_str());
    std::exit(1);
  }
  std::vector<W12> out;
  for (size_t p = js.find('"', lb); p != std::string::npos && p < rb; p = js.find('"', p + 1)) {
    size_t q2 = js.find('"', p + 1);
    out.push_back(unhexw(js.substr(p + 1, q2 - p - 1)));
    p = q2;
  }
  return out;
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/registry_kats.json";
  std::string js = slurp(path);

  RegistryTree t;
  req(hexw(t.root()) == field(js, "genesis_root"), "genesis_root");
  req(hexw(t.root()) != field(js, "r_genesis"), "genesis_root must != r_genesis");
  req(hexw(RegistryTree::leaf_hash(t.leaves[0])) == field(js, "sentinel_leaf"), "sentinel_leaf");

  std::vector<W12> pw = word_array_after(js, "chain_id_derivation", "param_words");
  req(hexw(RegistryTree::chain_id_fold(pw)) == field_after(js, "chain_id_derivation", "chain_id"), "chain_id fold");

  const uint32_t cid[3] = {10, 30, 20};
  const uint32_t ag[3] = {0xA0, 0xB0, 0xC0};
  for (int i = 0; i < 3; i++) {
    W12 c = wof(cid[i]);
    W12 pre = t.root();
    uint64_t low = t.low_leaf(c);
    W12 lh = RegistryTree::leaf_hash(t.leaves[low]);
    req(hexw(RegistryTree::root_from_path(low, lh, t.path(low))) == hexw(pre), "low-leaf path recomputes pre_root");
    uint64_t ni = t.register_chain(c, wof(ag[i]));
    req(ni != UINT64_MAX, "registration must succeed");
    req(hexw(t.root()) == nth_post_root(js, i), "registration post_root");
  }
  W12 before_dup = t.root();
  req(t.register_chain(wof(10), wof(0xFF)) == UINT64_MAX, "duplicate registration must reject");
  req(hexw(t.root()) == hexw(before_dup), "duplicate must not change root");

  req(t.credit(wof(20), 5000) == RegistryTree::Err::Ok, "lock credit");
  req(t.balance(wof(20)) == 5000, "balance after lock");
  req(hexw(t.root()) == nth_post_root(js, 3), "lock post_root");

  req(t.advance(wof(30), wof(0xD0), 7) == RegistryTree::Err::Ok, "monotone advance");
  req(hexw(t.root()) == nth_post_root(js, 4), "advance post_root");
  req(t.advance(wof(30), wof(0xD1), 7) == RegistryTree::Err::NonMonotone, "non-monotone advance must reject");

  std::string tip = hexw(t.root());
  req(tip == field(js, "tip"), "root_trip tip vs JSON");
  uint64_t tip_H = t.H;
  size_t cp = t.checkpoint();
  req(t.register_chain(wof(25), wof(0xE0)) != UINT64_MAX, "trip register");
  req(t.credit(wof(10), 999) == RegistryTree::Err::Ok, "trip credit");
  req(t.advance(wof(20), wof(0xE1), 3) == RegistryTree::Err::Ok, "trip advance");
  req(hexw(t.root()) != tip, "trip block must change the root");
  t.revert_to(cp);
  req(hexw(t.root()) == tip, "disconnect must restore the exact prior registryRoot");
  req(t.H == tip_H, "disconnect must rewind H");

  req(t.credit(wof(99), 1) == RegistryTree::Err::NotRegistered, "lock on unregistered chain rejects");

  {
    std::string r0 = hexw(t.root());
    size_t j0 = t.journal.size();
    uint64_t bal = t.balance(wof(20));
    req(bal == 5000, "debit setup balance");
    req(t.debit(wof(20), bal + 1) == RegistryTree::Err::Underflow, "debit of balance+1 returns Underflow");
    req(hexw(t.root()) == r0 && t.balance(wof(20)) == bal && t.journal.size() == j0,
        "rejected debit leaves root, balance and journal unchanged");
    req(t.debit(wof(99), 1) == RegistryTree::Err::NotRegistered, "debit on unregistered chain returns NotRegistered");
    req(hexw(t.root()) == r0 && t.journal.size() == j0, "rejected debit on unregistered chain leaves root unchanged");
    req(t.advance(wof(30), wof(0xD2), 6) == RegistryTree::Err::NonMonotone, "advance to mono-1 returns NonMonotone");
    req(t.advance(wof(30), wof(0xD3), 7) == RegistryTree::Err::NonMonotone,
        "advance to equal mono returns NonMonotone");
    req(hexw(t.root()) == r0 && t.journal.size() == j0, "rejected advance leaves root and journal unchanged");
    req(t.debit(wof(20), bal) == RegistryTree::Err::Ok && t.balance(wof(20)) == 0, "debit of exact balance succeeds");
    t.revert_to(j0);
    req(hexw(t.root()) == r0, "revert of debit restores root");
  }

  {
    auto root_with = [](uint32_t mono, uint64_t balance) {
      RegistryTree r;
      r.register_chain(wof(5), wof(0x50));
      if (balance)
        r.credit(wof(5), balance);
      r.leaves[r.index_of(wof(5))].mono = mono;
      return hexw(r.root());
    };
    req(root_with(1, 0) != root_with(1 + (1u << 16), 0), "mono bits >= 2^16 change the root");
    req(root_with(0, 7) != root_with(0, 7 + (1ull << 32)), "balance bits 32..47 change the root");
    req(root_with(0, 7) != root_with(0, 7 + (1ull << 48)), "balance bits 48..63 change the root");
    req(root_with(0, 1ull << 32) != root_with(0, 1ull << 48), "balance limbs 2 and 3 are distinct positions");
    req(root_with(1u << 16, 0) != root_with(0, 1), "mono high limb and balance low limb are distinct positions");

    RegistryTree r;
    r.register_chain(wof(5), wof(0x50));
    r.credit(wof(5), 3);
    std::string pre = hexw(r.root());
    const uint64_t big = 0xFEDCBA9876543210ull;
    req(r.credit(wof(5), big) == RegistryTree::Err::Ok, "credit large balance");
    req(hexw(r.root()) != pre, "large credit changes root");
    req(r.debit(wof(5), big) == RegistryTree::Err::Ok, "debit large balance");
    req(r.balance(wof(5)) == 3 && hexw(r.root()) == pre,
        "credit then debit of a large balance returns the exact prior root");
  }

  {
    pid_t pid = fork();
    req(pid >= 0, "fork for the sentinel-less guard probe");
    if (pid == 0) {
      std::signal(SIGABRT, SIG_DFL);
      RegistryTree t;
      t.leaves.clear();
      (void)t.register_chain(RegistryTree::limb0(1), RegistryTree::limb0(2));
      _exit(0);
    }
    int st = 0;
    req(waitpid(pid, &st, 0) == pid, "guard probe reaped");
    req(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, "sentinel-less register fail-closes (no silent map-insert)");
  }

  {
    {
      RegistryTree t;
      t.register_chain(wof(1), wof(2));
      req(t.credit(wof(1), UINT64_MAX) == RegistryTree::Err::Ok, "credit to exactly UINT64_MAX is OK");
    }
    pid_t pid = fork();
    req(pid >= 0, "fork for credit-overflow probe");
    if (pid == 0) {
      std::signal(SIGABRT, SIG_DFL);
      RegistryTree t;
      t.register_chain(wof(1), wof(2));
      (void)t.credit(wof(1), UINT64_MAX - 5);
      (void)t.credit(wof(1), 10);
      _exit(0);
    }
    int st = 0;
    req(waitpid(pid, &st, 0) == pid, "credit-overflow probe reaped");
    req(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, "credit fail-closes on u64 balance overflow (no wrap)");
  }

  {
    W12 maxc = RegistryTree::limb0(specie_core::KB::P - 1u);
    RegistryTree t;
    req(t.register_chain(maxc, maxc) != UINT64_MAX, "p-1 register_chain accepted (guard not off-by-one)");
    req(t.credit(maxc, 5) == RegistryTree::Err::Ok, "p-1 credit accepted");
    req(t.debit(maxc, 5) == RegistryTree::Err::Ok, "p-1 debit accepted");
    req(t.advance(maxc, maxc, 1) == RegistryTree::Err::Ok, "p-1 advance accepted");
  }
  expect_sigabrt(
      [] {
        RegistryTree t;
        (void)t.register_chain(noncanon(), wof(2));
      },
      "register_chain rejects non-canonical chain_id (SIGABRT)");
  expect_sigabrt(
      [] {
        RegistryTree t;
        (void)t.register_chain(wof(1), noncanon());
      },
      "register_chain rejects non-canonical anchor_genesis (SIGABRT)");
  expect_sigabrt(
      [] {
        RegistryTree t;
        t.register_chain(wof(1), wof(2));
        (void)t.credit(noncanon(), 5);
      },
      "credit rejects non-canonical chain_id (SIGABRT)");
  expect_sigabrt(
      [] {
        RegistryTree t;
        t.register_chain(wof(1), wof(2));
        (void)t.debit(noncanon(), 5);
      },
      "debit rejects non-canonical chain_id (SIGABRT)");
  expect_sigabrt(
      [] {
        RegistryTree t;
        t.register_chain(wof(1), wof(2));
        (void)t.advance(noncanon(), wof(9), 1);
      },
      "advance rejects non-canonical chain_id (SIGABRT)");
  expect_sigabrt(
      [] {
        RegistryTree t;
        t.register_chain(wof(1), wof(2));
        (void)t.advance(wof(1), noncanon(), 1);
      },
      "advance rejects non-canonical new_anchor_state (SIGABRT)");

  {
    RegistryTree t;
    req(t.register_chain(wof(7), wof(0x70)) != UINT64_MAX, "undo-guard positive: register");
    std::string pre = hexw(t.root());
    size_t cp = t.checkpoint();
    req(t.credit(wof(7), 1234) == RegistryTree::Err::Ok, "undo-guard positive: credit (push_update)");
    req(t.register_chain(wof(9), wof(0x90)) != UINT64_MAX, "undo-guard positive: second register");
    req(hexw(t.root()) != pre, "undo-guard positive: the block must move the root");
    t.revert_to(cp);
    req(hexw(t.root()) == pre, "undo-guard positive: LIFO undo restores the exact prior root");
    req(t.leaves.size() == 2 && t.journal.size() == cp, "undo-guard positive: no leaf invented by the undo");
  }
  expect_sigabrt_after_setup(
      [] {
        RegistryTree t;
        if (t.register_chain(wof(1), wof(2)) == UINT64_MAX || t.journal.size() != 1)
          return false;
        uint64_t low = t.journal.back().low_index;
        if (t.leaves.erase(low) != 1)
          return false;
        (void)t.revert_last();
        return true;
      },
      "revert_last (Register) fail-closes on an absent journalled low leaf");
  expect_sigabrt_after_setup(
      [] {
        RegistryTree t;
        if (t.register_chain(wof(1), wof(2)) == UINT64_MAX)
          return false;
        if (t.credit(wof(1), 5) != RegistryTree::Err::Ok || t.journal.size() != 2)
          return false;
        if (t.journal.back().kind != RegistryTree::UKind::Update)
          return false;
        uint64_t upd = t.journal.back().upd_index;
        if (t.leaves.erase(upd) != 1)
          return false;
        (void)t.revert_last();
        return true;
      },
      "revert_last (Update) fail-closes on an absent journalled updated leaf");
  expect_sigabrt_after_setup(
      [] {
        RegistryTree t;
        if (t.register_chain(wof(1), wof(2)) == UINT64_MAX)
          return false;
        if (t.leaves.count(999) != 0)
          return false;
        t.push_update(999);
        return true;
      },
      "push_update fail-closes on an absent leaf index");

  std::printf(
      "check_registry_kats: OK (genesis + sentinel + chain_id fold + 3 registrations incl. interior splice + duplicate reject + in-place lock + monotone advance + non-monotone reject + reorg round-trip, debit Underflow/NotRegistered + advance NonMonotone root-unchanged, upper aux limbs distinguish roots + large credit/debit round-trip, sentinel-less fail-close, credit-overflow fail-close, canonical-limb guards [register/credit/debit/advance, +p-1 positive control], undo-path guards [revert_last Register/Update + push_update, +honest-undo positive control], vs JSON)\n");
  return 0;
}
