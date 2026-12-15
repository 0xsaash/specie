// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test: walletd takes an exclusive lock on its datadir.
// Two walletd processes on one datadir would load the same tree cursor and binding map and sign
// different digests under one one-time key, which discloses the key and forfeits the address.
// The lock is an flock on the directory inode, held per open file description, so a second acquire
// from a distinct fd is refused even inside one process. This checks refusal, that recreating
// <datadir>/.lock does not defeat it, re-acquisition after release, and fail-closed on bad paths.

#include "wallet_rpc.hpp"

#include <unistd.h>

#include <cstdio>
#include <filesystem>
#include <fstream>
#include <string>

namespace fs = std::filesystem;
static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

int main() {
  const fs::path dir = fs::temp_directory_path() / ("specie-datadir-lock-" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir);
  const std::string d = dir.string();

  std::string e1;
  const int fd1 = specie::walletd::lock_datadir(d, e1);
  Check(fd1 >= 0, "first process acquires the datadir lock");

  std::string e2;
  const int fd2 = specie::walletd::lock_datadir(d, e2);
  Check(fd2 < 0, "a SECOND process on the SAME datadir is REFUSED (would reuse one-time keys -> theft)");
  Check(!e2.empty() && e2.find("already in use") != std::string::npos,
        "the refusal explains the shared-datadir hazard");

  {
    std::error_code ec;
    fs::remove(dir / ".lock", ec);
    std::ofstream(dir / ".lock").put('\n');
  }
  std::string e2b;
  const int fd2b = specie::walletd::lock_datadir(d, e2b);
  Check(
      fd2b < 0,
      "rm + recreate <datadir>/.lock under the holder does NOT hand the datadir to a second process (lock is on the directory inode)");
  if (fd2b >= 0)
    ::close(fd2b);

  if (fd1 >= 0)
    ::close(fd1);
  std::string e3;
  const int fd3 = specie::walletd::lock_datadir(d, e3);
  Check(fd3 >= 0, "after the holder exits, the datadir is lockable again (re-acquirable)");
  if (fd3 >= 0)
    ::close(fd3);

  std::string e4;
  const int fd4 = specie::walletd::lock_datadir((dir / "does" / "not" / "exist").string(), e4);
  Check(fd4 < 0 && !e4.empty(), "an unopenable datadir lock path fails closed (-1)");

  {
    std::ofstream(dir / "afile").put('x');
  }
  std::string e5;
  const int fd5 = specie::walletd::lock_datadir((dir / "afile").string(), e5);
  Check(fd5 < 0 && !e5.empty(), "a datadir path that is not a directory fails closed (-1)");

  fs::remove_all(dir);
  std::printf(g_fail ? "\nFAILED (%d failure(s))\n" : "\nOK — datadir exclusion holds\n", g_fail);
  return g_fail ? 1 : 0;
}
