// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests atomic file writes: round-trip, and symlink safety.
// atomic_write must not follow a symlink planted at `<path>.tmp`; without no-follow and exclusive
// creation (and removal of a stale temp), the write would land on the link target. The test plants
// such a symlink and asserts the target is untouched.

#include "specie/wallet/atomic_file.h"

#include <unistd.h>

#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using namespace specie::wallet;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

int main() {
  const fs::path dir = fs::temp_directory_path() / ("specie-atomic-" + std::to_string(::getpid()));
  fs::remove_all(dir);
  fs::create_directories(dir);
  const std::string path = (dir / "state").string();

  {
    const std::vector<uint8_t> data = {1, 2, 3, 4, 5};
    atomic_write(path, data);
    std::vector<uint8_t> back;
    Check(read_file(path, back) && back == data, "atomic_write / read_file round-trip");
  }

  {
    const std::string tmp = path + ".tmp";
    const std::string sentinel = (dir / "sentinel").string();
    {
      std::ofstream f(sentinel);
      f << "PRECIOUS";
    }
    ::unlink(tmp.c_str());
    Check(::symlink(sentinel.c_str(), tmp.c_str()) == 0, "planted a symlink at <path>.tmp -> sentinel");

    const std::vector<uint8_t> data = {9, 9, 9, 9};
    atomic_write(path, data);

    std::ifstream sf(sentinel);
    const std::string s((std::istreambuf_iterator<char>(sf)), std::istreambuf_iterator<char>());
    Check(s == "PRECIOUS",
          "the symlink target is UNTOUCHED — atomic_write did not follow the .tmp symlink "
          "(was: O_CREAT|O_TRUNC followed it and clobbered the target)");

    std::vector<uint8_t> back;
    Check(read_file(path, back) && back == data, "the real path still received the new data");
  }

  {
    set_crash_hook([](const char* point) {
      if (std::string_view(point) == "pre_rename")
        throw std::runtime_error("injected write failure");
    });
    bool failed = false;
    try {
      atomic_write(path, {1});
    } catch (const std::runtime_error&) {
      failed = true;
    }
    clear_crash_hook();
    std::vector<uint8_t> prior;
    bool temp_left = false;
    for (const auto& file : fs::directory_iterator(dir))
      temp_left |= file.path().filename().string().starts_with("state.tmp.");
    Check(failed && !temp_left && read_file(path, prior) && prior == std::vector<uint8_t>(4, 9),
          "a failed replacement keeps the old contents and removes its temporary file");
  }

  {
    const std::string secret = (dir / "elsewhere").string();
    {
      std::ofstream f(secret);
      f << "NOT-WALLET-STATE";
    }
    const std::string link = (dir / "keychain_link").string();
    ::unlink(link.c_str());
    Check(::symlink(secret.c_str(), link.c_str()) == 0, "planted a symlink -> a non-wallet file");
    std::vector<uint8_t> out{1, 2, 3};
    Check(!read_file(link, out), "read_file REFUSES a symlinked path (O_NOFOLLOW -> false, not the target's bytes)");
  }

  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
