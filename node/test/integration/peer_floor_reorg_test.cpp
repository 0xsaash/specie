// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Integration test: a hidden heavier chain cannot rewrite history a Bitcoin anchor attested.
// Models an adversary who mines a heavier chain in secret and reveals it to force a deep reorg.
// Once an anchor attests the honest chain at height H, the finality floor refuses any reorg that
// disconnects a block at or below H, regardless of work. This test drives that rule over a real
// socket with real PoW, which the in-process simulator does not cover.
// Two runs differ in one bit. ATTACK: honest A (tip 8, floor 6) meets B (tip 12) and must hold at 8
// while still having seen B's headers (best header >= 12). CONTROL: same but no floor, and A must
// reorg to 12, which shows the floor is the only thing stopping the reorg.
// Both runs also require B to come up at tip 12 and stay there, and A's first status (written before
// any peer traffic) to be tip 8, so A really held its own chain when it met B.
// Aggregate-proof enforcement is off here, so the floor rule is tested in isolation.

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

namespace {

pid_t spawn(const std::vector<std::string>& args, const char* floor_env) {
  pid_t pid = fork();
  if (pid == 0) {
    if (floor_env)
      setenv("SPECIE_SET_FLOOR", floor_env, 1);
    else
      unsetenv("SPECIE_SET_FLOOR");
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
int read_field(const std::string& status_file, const char* key) {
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

namespace fs = std::filesystem;

struct Result {
  int tip{-1};
  int hdr{-1};
  int floor{-1};
  int first_tip{-1};
  int b_ready_tip{-1};
  int b_tip{-1};
  int b_hdr{-1};
};

Result run(const char* tag,
           const std::string& port,
           const char* floor_env,
           int a_blocks,
           int b_blocks,
           int settle_seconds) {
  const std::string OWNER_A(96, '1');
  const std::string OWNER_B(96, '2');
  const auto dirA = (fs::temp_directory_path() / ("specie_floor_A_" + std::string(tag))).string();
  const auto dirB = (fs::temp_directory_path() / ("specie_floor_B_" + std::string(tag))).string();
  const auto stA = (fs::temp_directory_path() / ("specie_floor_A_" + std::string(tag) + ".status")).string();
  const auto stB = (fs::temp_directory_path() / ("specie_floor_B_" + std::string(tag) + ".status")).string();
  fs::remove_all(dirA);
  fs::remove_all(dirB);
  fs::remove(stA);
  fs::remove(stB);
  fs::create_directories(dirA);
  fs::create_directories(dirB);

  const int run_secs = settle_seconds + 8;

  pid_t b =
      spawn({RUNNER_PATH, dirB, port, "-", std::to_string(b_blocks), std::to_string(run_secs), stB, OWNER_B}, nullptr);
  for (int i = 0; i < 80 && read_field(stB, "tip=") < b_blocks; ++i)
    std::this_thread::sleep_for(std::chrono::milliseconds(250));
  Result r;
  r.b_ready_tip = read_field(stB, "tip=");
  std::printf("  [%s] attacker B mined to tip=%d; starting honest A (blocks=%d, floor=%s)\n",
              tag,
              r.b_ready_tip,
              a_blocks,
              floor_env ? floor_env : "none");

  pid_t a = spawn(
      {RUNNER_PATH, dirA, "0", "127.0.0.1:" + port, std::to_string(a_blocks), std::to_string(run_secs), stA, OWNER_A},
      floor_env);

  // A's first status line is written right after P2P starts and kept for 200 ms; a 10 ms poll reads it.
  for (int i = 0; i < 1000 && r.first_tip < 0; ++i) {
    r.first_tip = read_field(stA, "tip=");
    if (r.first_tip < 0)
      std::this_thread::sleep_for(std::chrono::milliseconds(10));
  }

  for (int i = 0; i < settle_seconds * 4; ++i) {
    r.tip = read_field(stA, "tip=");
    r.hdr = read_field(stA, "hdr=");
    r.floor = read_field(stA, "floor=");
    if (i % 8 == 0)
      std::printf("    [%s] t=%.1fs  A tip=%d hdr=%d floor=%d  (B tip=%d)\n",
                  tag,
                  i * 0.25,
                  r.tip,
                  r.hdr,
                  r.floor,
                  read_field(stB, "tip="));
    std::this_thread::sleep_for(std::chrono::milliseconds(250));
  }
  r.b_tip = read_field(stB, "tip=");
  r.b_hdr = read_field(stB, "hdr=");

  kill(a, SIGKILL);
  kill(b, SIGKILL);
  int st;
  waitpid(a, &st, 0);
  waitpid(b, &st, 0);
  fs::remove_all(dirA);
  fs::remove_all(dirB);
  fs::remove(stA);
  fs::remove(stB);
  return r;
}

}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  std::printf("peer_floor_reorg_test: a heavier hidden chain vs the Bitcoin-anchored finality floor\n");

  constexpr int A_BLOCKS = 8, B_BLOCKS = 12, FLOOR_H = 6, SETTLE = 20;
  int fails = 0;

  const Result ctl = run("control", "31811", nullptr, A_BLOCKS, B_BLOCKS, SETTLE);
  const bool ctl_b_ok = (ctl.b_ready_tip == B_BLOCKS && ctl.b_tip == B_BLOCKS && ctl.b_hdr == B_BLOCKS);
  const bool ctl_ok =
      (ctl.tip == B_BLOCKS && ctl.hdr == B_BLOCKS && ctl.first_tip == A_BLOCKS && ctl.floor == 0 && ctl_b_ok);
  std::printf("  CONTROL: A first tip=%d final tip=%d hdr=%d floor=%d; B ready=%d final tip=%d hdr=%d  -> %s "
              "(want A %d then %d, B %d throughout)\n",
              ctl.first_tip,
              ctl.tip,
              ctl.hdr,
              ctl.floor,
              ctl.b_ready_tip,
              ctl.b_tip,
              ctl.b_hdr,
              ctl_ok ? "PASS" : "FAIL",
              A_BLOCKS,
              B_BLOCKS,
              B_BLOCKS);
  if (!ctl_ok) {
    std::printf("  the reorg machinery did not switch to the heavier chain even with NO floor — the "
                "attack assertion below would be vacuous, so this is a hard stop.\n");
    ++fails;
  }

  const Result atk = run("attack", "31813", std::to_string(FLOOR_H).c_str(), A_BLOCKS, B_BLOCKS, SETTLE);

  const bool held = (atk.tip == A_BLOCKS && atk.first_tip == A_BLOCKS);
  const bool saw_it = (atk.hdr == B_BLOCKS);
  const bool floor_ok = (atk.floor == FLOOR_H);
  const bool atk_b_ok = (atk.b_ready_tip == B_BLOCKS && atk.b_tip == B_BLOCKS && atk.b_hdr == B_BLOCKS);
  const bool atk_ok = held && saw_it && floor_ok && atk_b_ok;
  std::printf("  ATTACK:  A first tip=%d final tip=%d hdr=%d floor=%d; B ready=%d final tip=%d hdr=%d  -> %s\n"
              "           held@%d=%s  saw-heavier(hdr==%d)=%s  floor==%d=%s  B-at-%d=%s\n",
              atk.first_tip,
              atk.tip,
              atk.hdr,
              atk.floor,
              atk.b_ready_tip,
              atk.b_tip,
              atk.b_hdr,
              atk_ok ? "PASS" : "FAIL",
              A_BLOCKS,
              held ? "y" : "n",
              B_BLOCKS,
              saw_it ? "y" : "n",
              FLOOR_H,
              floor_ok ? "y" : "n",
              B_BLOCKS,
              atk_b_ok ? "y" : "n");
  if (!atk_ok)
    ++fails;

  std::printf("  DISCRIMINATION: heavier chain %s without the floor and %s with it — the floor is the only "
              "variable.\n",
              ctl.tip == B_BLOCKS ? "WON" : "did-not-win",
              atk.tip == A_BLOCKS ? "was REFUSED" : "was-not-refused");

  std::printf(fails ? "FAILED: %d check(s)\n"
                    : "peer_floor_reorg_test OK: the anchored floor refused a "
                      "heavier hidden chain over real P2P, and a floor-free node adopted the identical chain\n",
              fails);
  return fails ? 1 : 0;
}
