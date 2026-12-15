// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Integration test: a node reorgs to a heavier branch received over P2P.
// Two node processes build competing chains. Node B mines 4 coinbase blocks and listens; node A
// mines 2 with a different owner and dials B. The chains diverge at genesis, so A must disconnect
// its own 2 blocks and connect B's 4, ending with its active tip equal to B's at height 4.
// Guards fork-block effects derivation: coinbase emission and salt derive from the block's own
// parent height, not the active tip; deriving from the tip fails with a state mismatch on reorg.
// Owners are canonical words (each limb below the field modulus), as the coinbase codec requires.
// Checks: A's first status (written before any peer traffic) is tip=2, so A really held a competing
// chain; A ends at exactly tip=4 with best header 4; B stays at tip=4 with best header 4. A mines
// nothing after its 2 blocks, so A at height 4 can only hold B's chain.

#include <sys/wait.h>
#include <unistd.h>
#include <csignal>

#include <chrono>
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

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  namespace fs = std::filesystem;
  const std::string runner = RUNNER_PATH;
  const std::string PORT = "31797";
  const int A_BLOCKS = 2, B_BLOCKS = 4, TARGET = 4;
  const std::string OWNER_A(96, '1');
  const std::string OWNER_B(96, '2');

  const auto dirA = (fs::temp_directory_path() / "specie_reorg_A").string();
  const auto dirB = (fs::temp_directory_path() / "specie_reorg_B").string();
  const auto stA = (fs::temp_directory_path() / "specie_reorg_A.status").string();
  const auto stB = (fs::temp_directory_path() / "specie_reorg_B.status").string();
  fs::remove_all(dirA);
  fs::remove_all(dirB);
  fs::remove(stA);
  fs::remove(stB);
  fs::create_directories(dirA);
  fs::create_directories(dirB);

  pid_t b = spawn({runner, dirB, PORT, "-", std::to_string(B_BLOCKS), "20", stB, OWNER_B});
  for (int i = 0; i < 40 && read_field(stB, "tip=") < B_BLOCKS; ++i)
    std::this_thread::sleep_for(std::chrono::milliseconds(250));
  const int b_ready_tip = read_field(stB, "tip=");
  std::printf("  B mined to tip=%d, now starting A\n", b_ready_tip);
  if (b_ready_tip != B_BLOCKS) {
    std::printf("FAIL: node B never came up at tip=%d\n", B_BLOCKS);
    kill(b, SIGKILL);
    int st;
    waitpid(b, &st, 0);
    return 1;
  }

  pid_t a = spawn({runner, dirA, "0", "127.0.0.1:" + PORT, std::to_string(A_BLOCKS), "20", stA, OWNER_A});

  // A's first status line is written right after P2P starts and kept for 200 ms; a 10 ms poll reads it.
  bool reached = false;
  int tip = -1, first_tip = -1;
  const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(30);
  for (int i = 0; std::chrono::steady_clock::now() < deadline; ++i) {
    tip = read_field(stA, "tip=");
    if (first_tip < 0 && tip >= 0)
      first_tip = tip;
    if (i % 100 == 0)
      std::printf("  poll %d: A tip=%d  (B tip=%d)\n", i, tip, read_field(stB, "tip="));
    if (tip >= TARGET) {
      reached = true;
      break;
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(10));
  }
  std::this_thread::sleep_for(std::chrono::milliseconds(450));
  tip = read_field(stA, "tip=");
  const int ahdr = read_field(stA, "hdr=");
  const int btip = read_field(stB, "tip=");
  const int bhdr = read_field(stB, "hdr=");
  std::printf("  A first tip=%d final tip=%d hdr=%d; B tip=%d hdr=%d\n", first_tip, tip, ahdr, btip, bhdr);
  const bool ok =
      reached && first_tip == A_BLOCKS && tip == TARGET && ahdr == TARGET && btip == B_BLOCKS && bhdr == B_BLOCKS;

  kill(a, SIGKILL);
  kill(b, SIGKILL);
  int st;
  waitpid(a, &st, 0);
  waitpid(b, &st, 0);
  fs::remove_all(dirA);
  fs::remove_all(dirB);
  fs::remove(stA);
  fs::remove(stB);

  std::printf(ok ? "peer_reorg_test OK: A reorged from its own h=%d chain to B's heavier h=%d chain over P2P (tip=%d)\n"
                 : "FAIL: A reached tip=%d (want exactly %d, see the line above) — competing-fork block effects "
                   "mis-derived?\n",
              ok ? A_BLOCKS : tip,
              TARGET,
              tip);
  return ok ? 0 : 1;
}
