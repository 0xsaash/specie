// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Integration test: header sync between two node processes over a real P2P connection.
// Node A mines 5 regtest blocks and listens; a fresh node B dials A and must sync A's header chain
// to height 5, which exercises the version handshake and headers sync end to end.
// B mines nothing, so B at height 5 can only hold A's chain. The test requires B's tip and best header
// to be exactly 5, and A to still be at tip 5 with best header 5 (A did not move).
// Two processes are required: the net message-processing mutex is process-global, so two nodes in
// one process would starve each other's message thread.
// Each node writes "tip=<h> hdr=<best_header_h>" to a status file, and the test watches B's.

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
  const std::string PORT = std::to_string(20000 + static_cast<int>(::getpid() % 20000));
  const int TARGET = 5;

  const auto dirA = (fs::temp_directory_path() / "specie_2p_A").string();
  const auto dirB = (fs::temp_directory_path() / "specie_2p_B").string();
  const auto stA = (fs::temp_directory_path() / "specie_2p_A.status").string();
  const auto stB = (fs::temp_directory_path() / "specie_2p_B.status").string();
  fs::remove_all(dirA);
  fs::remove_all(dirB);
  fs::remove(stA);
  fs::remove(stB);
  fs::create_directories(dirA);
  fs::create_directories(dirB);

  pid_t a = spawn({runner, dirA, PORT, "-", std::to_string(TARGET), "45", stA});
  bool a_ready = false;
  for (int i = 0; i < 240; ++i) {
    if (read_field(stA, "tip=") >= TARGET) {
      a_ready = true;
      break;
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(250));
  }
  if (!a_ready) {
    std::printf("FAIL: node A never reached tip=%d (mine+listen) within 60s — A did not come up\n", TARGET);
    kill(a, SIGKILL);
    int st;
    waitpid(a, &st, 0);
    return 1;
  }
  pid_t b = spawn({runner, dirB, "0", "127.0.0.1:" + PORT, "0", "45", stB});

  bool synced = false;
  int tip = -1, hdr = -1;
  for (int i = 0; i < 120; ++i) {
    tip = read_field(stB, "tip=");
    hdr = read_field(stB, "hdr=");
    if (i % 8 == 0)
      std::printf("  t=%.1fs  B tip=%d hdr=%d  (A tip=%d)\n", i * 0.25, tip, hdr, read_field(stA, "tip="));
    if (tip >= TARGET) {
      synced = true;
      break;
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(250));
  }
  // Let one more status interval pass so the final reading is not a mid-sync snapshot.
  std::this_thread::sleep_for(std::chrono::milliseconds(450));
  tip = read_field(stB, "tip=");
  hdr = read_field(stB, "hdr=");
  const int atip = read_field(stA, "tip=");
  const int ahdr = read_field(stA, "hdr=");
  const bool ok = synced && tip == TARGET && hdr == TARGET && atip == TARGET && ahdr == TARGET;

  kill(a, SIGKILL);
  kill(b, SIGKILL);
  int st;
  waitpid(a, &st, 0);
  waitpid(b, &st, 0);
  fs::remove_all(dirA);
  fs::remove_all(dirB);
  fs::remove(stA);
  fs::remove(stB);

  std::printf(ok ? "peer_2proc_sync_test OK: B downloaded + CONNECTED A's blocks over P2P (B tip=%d hdr=%d, "
                   "A tip=%d hdr=%d)\n"
                 : "FAIL: B tip=%d hdr=%d, A tip=%d hdr=%d (want all exactly %d)\n",
              tip,
              hdr,
              atip,
              ahdr,
              TARGET);
  return ok ? 0 : 1;
}
