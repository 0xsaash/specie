// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Integration test: a transaction confirmed only in an orphaned block returns to the mempool.
// Two node processes build competing chains from genesis. Both mine coinbases to the same fixture
// owner, so both mint the same first coin. Node B mines 11 blocks and listens. Node A mines 9, then
// confirms a spend of that coin in its own block 10 before it starts P2P. A dials B and reorgs to
// B's heavier chain; the orphaned block's transaction must be re-accepted into A's mempool because
// the coin is still live on B's branch.
// Asserts: A's first status (before any peer traffic) is tip=10 mempool=0, so the tx really was
// confirmed on A's branch; A ends at exactly tip=11 (best header 11) with exactly one pooled tx;
// B stays at tip=11. A mines nothing after block 10, so height 11 on A can only be B's chain.

#include <tx/transaction.hpp>
#include "util/mempool_fixture.hpp"

#include <sys/wait.h>
#include <unistd.h>
#include <csignal>

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <string>
#include <thread>
#include <vector>

#ifndef RUNNER_PATH
#define RUNNER_PATH "specie_node_run"
#endif

static pid_t spawn(const std::vector<std::string>& args) {
  pid_t pid = fork();
  if (pid == 0) {
    std::vector<char*> argv;
    for (const auto& a : args)
      argv.push_back(const_cast<char*>(a.c_str()));
    argv.push_back(nullptr);
    execv(argv[0], argv.data());
    _exit(127);
  }
  return pid;
}

// The node rewrites the status file every 200 ms (truncate, then write), so a read can land on an
// empty file; retry briefly before reporting the field as missing.
static int read_field(const std::string& status_file, const char* key) {
  std::string line;
  for (int attempt = 0; attempt < 20; ++attempt) {
    std::ifstream f(status_file);
    line.clear();
    std::getline(f, line);
    if (line.find("floor=") != std::string::npos)
      break;
    std::this_thread::sleep_for(std::chrono::milliseconds(2));
  }
  auto p = line.find(key);
  return p == std::string::npos ? -1 : std::atoi(line.c_str() + p + std::strlen(key));
}

static std::string ToHex(const std::vector<uint8_t>& b) {
  static const char* h = "0123456789abcdef";
  std::string s;
  s.reserve(b.size() * 2);
  for (uint8_t c : b) {
    s.push_back(h[c >> 4]);
    s.push_back(h[c & 0xf]);
  }
  return s;
}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  namespace fs = std::filesystem;
  using namespace specie::tx;
  using namespace specie::testfix;
  const std::string runner = RUNNER_PATH;
  const std::string PORT = std::to_string(20000 + static_cast<int>(::getpid() % 20000));

  Word owner{};
  std::vector<std::vector<uint8_t>> sigs;
  {
    std::ifstream f("node/test/fixtures/mempool_keys.bin", std::ios::binary);
    if (!f) {
      std::printf("FAIL: cannot open node/test/fixtures/mempool_keys.bin\n");
      return 1;
    }
    f.read(reinterpret_cast<char*>(owner.data()), 48);
    for (;;) {
      uint8_t lb[4];
      f.read(reinterpret_cast<char*>(lb), 4);
      if (!f)
        break;
      uint32_t n = lb[0] | (lb[1] << 8) | (lb[2] << 16) | (uint32_t(lb[3]) << 24);
      std::vector<uint8_t> s(n);
      f.read(reinterpret_cast<char*>(s.data()), n);
      if (!f)
        break;
      sigs.push_back(std::move(s));
    }
  }
  if (sigs.empty()) {
    std::printf("FAIL: fixture has no signatures\n");
    return 1;
  }
  MechanicsTxs m = BuildMechanicsTxs(owner);
  m.t1.inputs[0].sig = sigs[0];
  const std::string tx_hex = ToHex(Serialize(m.t1));
  const std::string owner_hex = ToHex(std::vector<uint8_t>(owner.begin(), owner.end()));

  const auto dirA = (fs::temp_directory_path() / "specie_2preorg_A").string();
  const auto dirB = (fs::temp_directory_path() / "specie_2preorg_B").string();
  const auto stA = (fs::temp_directory_path() / "specie_2preorg_A.status").string();
  const auto stB = (fs::temp_directory_path() / "specie_2preorg_B.status").string();
  fs::remove_all(dirA);
  fs::remove_all(dirB);
  fs::remove(stA);
  fs::remove(stB);
  fs::create_directories(dirA);
  fs::create_directories(dirB);

  pid_t b = spawn({runner, dirB, PORT, "-", "11", "60", stB, owner_hex});
  bool b_ready = false;
  for (int i = 0; i < 240; ++i) {
    if (read_field(stB, "tip=") >= 11) {
      b_ready = true;
      break;
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(250));
  }
  if (!b_ready) {
    std::printf("FAIL: node B never reached tip=11\n");
    kill(b, SIGKILL);
    int st;
    waitpid(b, &st, 0);
    return 1;
  }

  setenv("SPECIE_SUBMIT_BEFORE_P2P", "1", 1);
  pid_t a = spawn({runner, dirA, "0", "127.0.0.1:" + PORT, "9", "60", stA, owner_hex, tx_hex});
  unsetenv("SPECIE_SUBMIT_BEFORE_P2P");

  // A writes its first status line right after P2P starts, before any block can arrive, and keeps
  // it for 200 ms; polling every 10 ms reads that first line reliably.
  bool ok = false;
  int atip = -1, amp = -1;
  int first_tip = -1, first_mp = -1;
  bool saw_branch_a = false;
  const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(120);
  for (int i = 0; std::chrono::steady_clock::now() < deadline; ++i) {
    atip = read_field(stA, "tip=");
    amp = read_field(stA, "mempool=");
    if (first_tip < 0 && atip >= 0 && amp >= 0) {
      first_tip = atip;
      first_mp = amp;
    }
    if (atip == 10 && amp == 0)
      saw_branch_a = true;
    if (i % 300 == 0)
      std::printf("  poll %d: A tip=%d mempool=%d  (B tip=%d)\n", i, atip, amp, read_field(stB, "tip="));
    if (atip == 11 && amp == 1) {
      ok = true;
      break;
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(10));
  }
  const int btip = read_field(stB, "tip=");
  const int bhdr = read_field(stB, "hdr=");
  const int ahdr = read_field(stA, "hdr=");

  kill(a, SIGKILL);
  kill(b, SIGKILL);
  int st;
  waitpid(a, &st, 0);
  waitpid(b, &st, 0);

  fs::remove_all(dirA);
  fs::remove_all(dirB);
  fs::remove(stA);
  fs::remove(stB);

  int fails = 0;
  auto check = [&](bool c, const char* what) {
    std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", what);
    if (!c)
      ++fails;
  };
  std::printf("  A first status tip=%d mempool=%d; final A tip=%d hdr=%d mempool=%d; B tip=%d hdr=%d\n",
              first_tip,
              first_mp,
              atip,
              ahdr,
              amp,
              btip,
              bhdr);
  check(first_tip == 10 && first_mp == 0 && saw_branch_a,
        "A confirmed the tx in its own block 10 before peer traffic (first status tip=10 mempool=0)");
  check(ok, "A reached exactly tip=11 with exactly one pooled tx (the orphaned tx was re-added)");
  check(ahdr == 11, "A's best header is B's tip height");
  check(btip == 11 && bhdr == 11, "B stayed on its own chain at tip=11");

  std::printf(fails ? "peer_2proc_txreorg_test FAILED: %d check(s)\n"
                    : "peer_2proc_txreorg_test OK: A reorged onto B's chain and re-pooled the orphaned tx\n",
              fails);
  return fails ? 1 : 0;
}
