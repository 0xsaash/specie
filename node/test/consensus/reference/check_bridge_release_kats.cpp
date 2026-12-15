// Known-answer test for the bridge-in release core (spec rule:bridgein, rule:transition).
//
// C++ reproducer of conformance/bridge_release_kats.json over the bridge_release.hpp composition of
// the chain registry and the nullifier tree. It registers and funds two chains, replays the release
// block, and reproduces both post-roots (registry and nullifier) and the balances. It also checks
// the atomic reject paths (duplicate nf in a block, reserve underflow), per-chain nf keying, the
// accounting boundary cases, the release no-op at ramp heights (rule:releaseheight), overflow
// and non-canonical limb guards. Mirrors prover/validity/src/bridge_release.rs.
//
//   c++ -std=c++17 -O2 check_bridge_release_kats.cpp -o /tmp/check_v3_bridge_release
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
#include "bridge_release.hpp"
using namespace specie_core;

static std::string hexw(const W12& w) {
  char buf[9];
  std::string s;
  for (uint32_t limb : w) {
    std::snprintf(buf, sizeof buf, "%08x", limb);
    s += buf;
  }
  return s;
}
static W12 word_from_hex(const std::string& s) {
  W12 w{};
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)std::strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}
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
static std::string sfield(const std::string& js, const std::string& key, size_t from = 0) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t q1 = js.find('"', js.find(':', k) + 1);
  size_t q2 = js.find('"', q1 + 1);
  return js.substr(q1 + 1, q2 - q1 - 1);
}
static uint64_t nfield(const std::string& js, const std::string& key, size_t from) {
  size_t k = js.find("\"" + key + "\"", from);
  if (k == std::string::npos) {
    std::fprintf(stderr, "FAIL: field %s\n", key.c_str());
    std::exit(1);
  }
  size_t c = js.find(':', k) + 1;
  return std::strtoull(js.c_str() + c, nullptr, 10);
}
static void req(bool ok, const char* what) {
  if (!ok) {
    std::fprintf(stderr, "FAIL: %s\n", what);
    std::exit(1);
  }
}
static W12 wof(uint32_t x) {
  return RegistryTree::limb0(x);
}
static const char* err_name(ReleaseError e) {
  switch (e) {
  case ReleaseError::Ok:
    return "Ok";
  case ReleaseError::NotRegistered:
    return "NotRegistered";
  case ReleaseError::InactivePool:
    return "InactivePool";
  case ReleaseError::ReserveUnderflow:
    return "ReserveUnderflow";
  case ReleaseError::ReplayedNullifier:
    return "ReplayedNullifier";
  }
  return "?";
}

static void fund(RegistryTree& reg, W12& cid_a, W12& cid_b) {
  cid_a = RegistryTree::chain_id_fold({wof(0xA1), wof(0xA2)});
  cid_b = RegistryTree::chain_id_fold({wof(0xB1), wof(0xB2)});
  reg.register_chain(cid_a, W12ZERO);
  reg.register_chain(cid_b, W12ZERO);
  reg.credit(cid_a, 300000);
  reg.credit(cid_b, 250000);
}

int main(int argc, char** argv) {
  const char* path = argc > 1 ? argv[1] : "../../conformance/bridge_release_kats.json";
  std::string js = slurp(path);

  RegistryTree registry;
  W12 cid_a, cid_b;
  fund(registry, cid_a, cid_b);
  NullifierTree nullifier;
  req(hexw(registry.root()) == sfield(js, "pre_registry_root"), "pre_registry_root");
  req(hexw(nullifier.root()) == sfield(js, "pre_nullifier_root"), "pre_nullifier_root");

  std::vector<Release> block;
  size_t pos = js.find("\"block\"");
  for (int i = 0; i < 3; i++) {
    W12 cid = word_from_hex(sfield(js, "chain_id", pos));
    uint64_t amt = nfield(js, "amount", pos);
    W12 nf = word_from_hex(sfield(js, "nf", pos));
    block.push_back(Release{cid, amt, nf});
    pos = js.find("\"nf\"", pos) + 1;
  }

  req(apply_releases(registry, nullifier, block, AGG_LAG + 1) == ReleaseError::Ok, "valid block applies");
  req(hexw(registry.root()) == sfield(js, "post_registry_root"), "post_registry_root");
  req(hexw(nullifier.root()) == sfield(js, "post_nullifier_root"), "post_nullifier_root");
  {
    size_t p = js.find("\"balance_after\"");
    W12 c0 = word_from_hex(sfield(js, "chain_id", p));
    req(registry.balance(c0) == nfield(js, "balance", p), "balance_after[0]");
    size_t p2 = js.find("\"chain_id\"", js.find("\"balance\"", p));
    W12 c1 = word_from_hex(sfield(js, "chain_id", p2));
    req(registry.balance(c1) == nfield(js, "balance", p2), "balance_after[1]");
  }

  {
    RegistryTree r2;
    W12 a, b;
    fund(r2, a, b);
    NullifierTree n2;
    std::string r0 = hexw(r2.root()), n0 = hexw(n2.root());
    W12 nfx = NullifierTree::limb0(11);
    std::vector<Release> dup = {{a, 30000, nfx}, {a, 30000, nfx}};
    req(apply_releases(r2, n2, dup, AGG_LAG + 1) == ReleaseError::ReplayedNullifier,
        "intra-block same-chain dup rejects");
    req(hexw(r2.root()) == r0 && hexw(n2.root()) == n0, "dup reject is atomic");
  }
  {
    RegistryTree r2b;
    W12 a, b;
    fund(r2b, a, b);
    NullifierTree n2b;
    W12 nfx = NullifierTree::limb0(11);
    std::vector<Release> cross = {{a, 30000, nfx}, {b, 30000, nfx}};
    req(apply_releases(r2b, n2b, cross, AGG_LAG + 1) == ReleaseError::Ok, "cross-chain same-nf is NOT a dup");
  }
  {
    RegistryTree r3;
    W12 a, b;
    fund(r3, a, b);
    NullifierTree n3;
    std::string r0 = hexw(r3.root()), n0 = hexw(n3.root());
    std::vector<Release> over = {{b, 130000, NullifierTree::limb0(1)}, {b, 130000, NullifierTree::limb0(2)}};
    req(apply_releases(r3, n3, over, AGG_LAG + 1) == ReleaseError::ReserveUnderflow, "underflow rejects");
    req(hexw(r3.root()) == r0 && hexw(n3.root()) == n0, "underflow reject is atomic");
  }
  {
    RegistryTree r4;
    W12 a, b;
    fund(r4, a, b);
    W12 low = RegistryTree::chain_id_fold({wof(0xC1)});
    r4.register_chain(low, W12ZERO);
    r4.credit(low, 209999);
    NullifierTree n4;
    std::vector<Release> thin = {{low, 100, NullifierTree::limb0(11)}};
    req(apply_releases(r4, n4, thin, AGG_LAG + 1) == ReleaseError::Ok, "a pool below the retired bond releases");
  }
  {
    RegistryTree r5;
    W12 a, b;
    fund(r5, a, b);
    W12 tiny = RegistryTree::chain_id_fold({wof(0xC2)});
    r5.register_chain(tiny, W12ZERO);
    r5.credit(tiny, 100);
    NullifierTree n5;
    req(apply_releases(r5, n5, {{tiny, 100, NullifierTree::limb0(12)}}, AGG_LAG + 1) == ReleaseError::Ok,
        "reserve == gross releases (equality accepted)");
    RegistryTree r6;
    fund(r6, a, b);
    r6.register_chain(tiny, W12ZERO);
    r6.credit(tiny, 99);
    NullifierTree n6;
    req(apply_releases(r6, n6, {{tiny, 100, NullifierTree::limb0(13)}}, AGG_LAG + 1) == ReleaseError::ReserveUnderflow,
        "one unit under the gross still rejects — the cover is the only balance rule left");
  }

  {
    RegistryTree r;
    W12 a, b;
    fund(r, a, b);
    NullifierTree n;
    std::string r0 = hexw(r.root()), n0 = hexw(n.root());
    W12 unreg = RegistryTree::chain_id_fold({wof(0xD1)});
    std::vector<Release> blk = {{a, 1000, NullifierTree::limb0(21)}, {unreg, 1, NullifierTree::limb0(22)}};
    req(apply_releases(r, n, blk, AGG_LAG + 1) == ReleaseError::NotRegistered,
        "release on an unregistered chain returns NotRegistered");
    req(hexw(r.root()) == r0 && hexw(n.root()) == n0, "NotRegistered reject leaves both roots unchanged");
    req(r.balance(a) == 300000, "NotRegistered reject leaves the registered chain's balance unchanged");
  }
  {
    RegistryTree r;
    W12 a, b;
    fund(r, a, b);
    NullifierTree n;
    std::string r0 = hexw(r.root()), n0 = hexw(n.root());
    std::vector<Release> blk = {{a, 100000, NullifierTree::limb0(31)},
                                {b, 200000, NullifierTree::limb0(32)},
                                {b, 50001, NullifierTree::limb0(33)}};
    req(apply_releases(r, n, blk, AGG_LAG + 1) == ReleaseError::ReserveUnderflow,
        "two-chain block with one chain under-reserved returns ReserveUnderflow");
    req(hexw(r.root()) == r0 && hexw(n.root()) == n0, "two-chain underflow reject leaves both roots unchanged");
    req(r.balance(a) == 300000 && r.balance(b) == 250000, "two-chain underflow reject leaves both balances unchanged");
    std::vector<Release> ok = {{a, 100000, NullifierTree::limb0(31)},
                               {b, 200000, NullifierTree::limb0(32)},
                               {b, 50000, NullifierTree::limb0(33)}};
    req(apply_releases(r, n, ok, AGG_LAG + 1) == ReleaseError::Ok, "two-chain block within both reserves applies");
    req(r.balance(a) == 200000 && r.balance(b) == 0, "two-chain block debits both chains exactly");
  }
  {
    RegistryTree r;
    W12 a, b;
    fund(r, a, b);
    W12 c = RegistryTree::chain_id_fold({wof(0xE1)});
    r.register_chain(c, W12ZERO);
    r.credit(c, 40);
    NullifierTree n;
    req(r.credit(c, 60000) == RegistryTree::Err::Ok, "same-block lock credits the chain");
    req(apply_releases(r, n, {{c, 60000, NullifierTree::limb0(41)}}, AGG_LAG + 1) == ReleaseError::Ok,
        "same-block lock funds a release larger than the prior balance");
    req(r.balance(c) == 40, "balance after same-block lock and release is prior + lock - gross");
    RegistryTree r2;
    fund(r2, a, b);
    r2.register_chain(c, W12ZERO);
    r2.credit(c, 40);
    NullifierTree n2;
    req(r2.credit(c, 60000) == RegistryTree::Err::Ok, "same-block lock credits the chain");
    req(apply_releases(r2, n2, {{c, 60041, NullifierTree::limb0(41)}}, AGG_LAG + 1) == ReleaseError::ReserveUnderflow,
        "release above prior + same-block lock returns ReserveUnderflow");
    req(r2.balance(c) == 60040, "rejected release leaves prior + lock balance");
  }

  {
    size_t bpos = js.find("\"boundary_cases\"");
    req(bpos != std::string::npos, "boundary_cases present");
    size_t cpos = bpos;
    int n_cases = 0;
    for (;;) {
      size_t np = js.find("\"name\"", cpos);
      if (np == std::string::npos)
        break;
      std::string name = sfield(js, "name", np);
      W12 cid = word_from_hex(sfield(js, "chain_id", np));
      uint64_t balance = nfield(js, "balance", np);
      uint64_t n_rel = nfield(js, "n_releases", np);
      std::vector<Release> rels;
      size_t rp = js.find("\"releases\"", np);
      for (uint64_t i = 0; i < n_rel; i++) {
        uint64_t amt = nfield(js, "amount", rp);
        W12 nf = word_from_hex(sfield(js, "nf", rp));
        rels.push_back(Release{cid, amt, nf});
        rp = js.find("\"nf\"", rp) + 1;
      }
      std::string expect = sfield(js, "expect", np);
      uint64_t bal_after = nfield(js, "balance_after", np);
      RegistryTree reg;
      NullifierTree nul;
      reg.register_chain(cid, W12ZERO);
      reg.credit(cid, balance);
      ReleaseError e = apply_releases(reg, nul, rels, AGG_LAG + 1);
      req(std::string(err_name(e)) == expect, (name + ": verdict").c_str());
      req(reg.balance(cid) == bal_after, (name + ": balance_after").c_str());
      n_cases++;
      cpos = np + 1;
    }
    req(n_cases == 8, "all 8 boundary cases ran");
    std::printf("  boundary battery: %d cases, verdict + balance_after reproduced\n", n_cases);
  }

  // spec: rule:releaseheight
  {
    for (uint64_t h = 1; h <= AGG_LAG; h++) {
      RegistryTree rr;
      W12 a, b;
      fund(rr, a, b);
      NullifierTree nn;
      std::string reg0 = hexw(rr.root()), nul0 = hexw(nn.root());
      std::vector<Release> blk = {Release{a, 25000, NullifierTree::limb0(0x51)}};
      ReleaseError e = apply_releases(rr, nn, blk, h);
      char nm[128];
      std::snprintf(nm, sizeof nm, "ramp height %llu: release is a NO-OP (Ok)", (unsigned long long)h);
      req(e == ReleaseError::Ok, nm);
      std::snprintf(nm, sizeof nm, "ramp height %llu: registry root UNCHANGED (no debit)", (unsigned long long)h);
      req(hexw(rr.root()) == reg0, nm);
      std::snprintf(nm, sizeof nm, "ramp height %llu: nullifier root UNCHANGED (no insert)", (unsigned long long)h);
      req(hexw(nn.root()) == nul0, nm);
    }
    {
      RegistryTree rr;
      W12 a, b;
      fund(rr, a, b);
      NullifierTree nn;
      std::string reg0 = hexw(rr.root()), nul0 = hexw(nn.root());
      std::vector<Release> blk = {Release{a, 25000, NullifierTree::limb0(0x51)}};
      req(apply_releases(rr, nn, blk, AGG_LAG + 1) == ReleaseError::Ok, "control height 7: release applies (Ok)");
      req(hexw(rr.root()) != reg0, "control height 7: registry root CHANGED (reserve debited)");
      req(hexw(nn.root()) != nul0, "control height 7: nullifier root CHANGED (nf inserted)");
    }
    std::printf("  ramp no-op: heights 1..%llu -> roots unchanged; height %llu -> roots change\n",
                (unsigned long long)AGG_LAG,
                (unsigned long long)(AGG_LAG + 1));
  }

  {
    std::fflush(stdout);
    pid_t pid = fork();
    req(pid >= 0, "fork for per-chain-overflow probe");
    if (pid == 0) {
      std::signal(SIGABRT, SIG_DFL);
      RegistryTree r;
      NullifierTree n;
      W12 cid = RegistryTree::limb0(1);
      std::vector<Release> over = {{cid, UINT64_MAX - 5, NullifierTree::limb0(1)}, {cid, 10, NullifierTree::limb0(2)}};
      (void)apply_releases(r, n, over, AGG_LAG + 1);
      _exit(0);
    }
    int st = 0;
    req(waitpid(pid, &st, 0) == pid, "per-chain-overflow probe reaped");
    req(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, "per-chain sum fail-closes on u64 overflow (no wrap)");
  }

  {
    W12 nc = RegistryTree::limb0(KB::P);
    {
      std::fflush(stdout);
      pid_t pid = fork();
      req(pid >= 0, "fork for non-canonical chain_id probe");
      if (pid == 0) {
        std::signal(SIGABRT, SIG_DFL);
        RegistryTree reg;
        NullifierTree nul;
        std::vector<Release> b = {Release{nc, 100, NullifierTree::limb0(1)}};
        (void)apply_releases(reg, nul, b, AGG_LAG + 1);
        _exit(0);
      }
      int st = 0;
      req(waitpid(pid, &st, 0) == pid, "chain_id probe reaped");
      req(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, "apply_releases rejects non-canonical chain_id (SIGABRT)");
    }
    {
      std::fflush(stdout);
      pid_t pid = fork();
      req(pid >= 0, "fork for non-canonical nf probe");
      if (pid == 0) {
        std::signal(SIGABRT, SIG_DFL);
        RegistryTree reg;
        NullifierTree nul;
        std::vector<Release> b = {Release{wof(1), 100, nc}};
        (void)apply_releases(reg, nul, b, AGG_LAG + 1);
        _exit(0);
      }
      int st = 0;
      req(waitpid(pid, &st, 0) == pid, "nf probe reaped");
      req(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, "apply_releases rejects non-canonical nf (SIGABRT)");
    }
  }

  std::printf(
      "check_bridge_release_kats: OK (registry+nullifier release block + post-roots + atomic dup/underflow/not-registered/two-chain rejects + same-block lock funds release + Tier-2 boundary battery + ramp no-op, per-chain-overflow fail-close, non-canonical chain_id/nf fail-close, vs JSON)\n");
  return 0;
}
