// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test: load_recovered() reloads the recovery-warning marker at wallet start-up.
// A wallet restored from a phrase keeps warning about pre-restore coins across restarts, so the
// marker height must survive a reload (a live recovery script only covers one session, where the
// marker is in memory). The test checks that a valid height is reloaded, including 0, and that
// every degenerate input (absent, malformed, empty, or no path) yields -1, meaning no marker and
// no spurious warning, without crashing.

#include "wallet_rpc.hpp"

#include <cstdio>
#include <filesystem>
#include <fstream>

namespace fs = std::filesystem;
static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}
static void put(const fs::path& p, const std::string& s) {
  std::ofstream f(p);
  f << s;
}

int main() {
  const fs::path dir = fs::temp_directory_path() / "specie-recovery-marker";
  fs::remove_all(dir);
  fs::create_directories(dir / "keys");
  const std::string path = (dir / "recovered.marker").string();

  specie::walletd::WalletContext w;
  w.recovered_path = path;

  specie::walletd::load_recovered(w);
  Check(w.recovered_height == -1, "absent marker file -> -1 (no warning)");

  put(path, "130");
  specie::walletd::load_recovered(w);
  Check(w.recovered_height == -1, "an unframed height cannot arm the recovery warning");
  auto km = specie::wallet::KeyManager::open((dir / "keys").string(), specie::wallet::Bip39Seed{}, 0);
  specie::walletd::WalletContext writer;
  writer.km = &km;
  writer.recovered_path = path;
  writer.recovered_height = 130;
  specie::walletd::persist_recovered(writer);
  specie::walletd::load_recovered(w);
  Check(w.recovered_height == 130, "valid marker '130' reloads as 130 (survives restart)");

  writer.recovered_height = 0;
  specie::walletd::persist_recovered(writer);
  specie::walletd::load_recovered(w);
  Check(w.recovered_height == 0, "marker '0' (restored at genesis tip) reloads as 0, still armed");

  put(path, "not-a-number");
  specie::walletd::load_recovered(w);
  Check(w.recovered_height == -1, "malformed marker -> -1 (fail safe: no spurious warning, no crash)");

  put(path, "");
  specie::walletd::load_recovered(w);
  Check(w.recovered_height == -1, "empty marker -> -1");

  specie::walletd::WalletContext w2;
  specie::walletd::load_recovered(w2);
  Check(w2.recovered_height == -1, "no marker path (session-only) -> -1, no crash");

  fs::remove_all(dir);
  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
