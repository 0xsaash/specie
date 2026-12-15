// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Tests the pure decision behind maybe_arm_lost_freeze.
// When the durable one-time-key freeze (keys/highwater and bindings.dat) is lost but the chain
// shows the wallet already signed, walletunlock must arm the recovery cool-down instead of
// proceeding with an empty freeze. An empty freeze would let a dropped spend's one-time leaf
// re-sign under a new digest, disclosing the key.
// It also covers the unknown-provenance case, the node-I/O abort flag lifecycle, and atomic_write
// under concurrent writers. The logic is boolean and size checks, so no key generation is needed.

#include "wallet_rpc.hpp"
#include "real_chain_client.hpp"

#include <thread>
#include <atomic>
#include <filesystem>
#include <vector>
#include "specie/wallet/atomic_file.h"
#include <unistd.h>
#include <cstdio>
#include <stdexcept>

using specie::walletd::should_arm_lost_freeze;

static int g_fail = 0;
static void Check(bool c, const char* w) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", w);
  if (!c)
    ++g_fail;
}

int main() {
  Check(should_arm_lost_freeze(-1, false, 0, false, 1),
        "lost freeze (no bindings, no highwater) + a confirmed prior spend -> ARM Tier-2");
  Check(should_arm_lost_freeze(-1, false, 0, false, 9), "several prior spends -> ARM");

  using specie::walletd::should_arm_unknown_provenance;
  Check(should_arm_unknown_provenance(true, -1), "provenance unknown + not yet armed -> ARM (fail closed)");
  Check(!should_arm_unknown_provenance(true, 130), "provenance unknown but already armed -> no double-arm");
  Check(!should_arm_unknown_provenance(false, -1), "provenance KNOWN (attested fresh) -> never arms on its own");
  Check(!should_arm_unknown_provenance(false, 130), "known + armed -> no-op");

  Check(!should_arm_lost_freeze(-1, false, 0, false, 0),
        "FRESH wallet (0 confirmed spends) -> do NOT arm (why 'seed.fp present' is the WRONG signal: seed.fp "
        "is written at first unlock, so a funded-never-spent wallet would be broken)");
  Check(!should_arm_lost_freeze(500, false, 0, false, 3),
        "already restored/armed (recovered_height >= 0) -> do NOT re-arm (idempotent)");
  Check(!should_arm_lost_freeze(-1, true, 0, false, 3),
        "Tier-1 vault synced -> the vault carries the in-flight bindings, do NOT arm");
  Check(!should_arm_lost_freeze(-1, false, 4, false, 3),
        "bindings survive (count > 0) -> they cover the leaf floor, do NOT arm");
  Check(!should_arm_lost_freeze(-1, false, 0, true, 3), "keys/highwater still present -> normal wallet, do NOT arm");

  std::printf("\nnode-I/O abort flag lifecycle\n");
  {
    using specie::walletd::NodeIoAbortScope;
    using specie::walletd::node_io_abort_requested;
    Check(!node_io_abort_requested(), "flag starts clear");
    {
      NodeIoAbortScope s;
      Check(node_io_abort_requested(), "constructing the scope raises the abort");
      s.disarm();
      Check(!node_io_abort_requested(), "disarm() clears it (the lock is held — no handler inherits it)");
    }
    Check(!node_io_abort_requested(), "still clear after the scope ends");
    bool threw = false;
    try {
      NodeIoAbortScope s;
      throw std::runtime_error("mutex acquisition failed");
    } catch (const std::exception&) {
      threw = true;
    }
    Check(threw && !node_io_abort_requested(),
          "an exception between raise and disarm does NOT leave the flag set (RAII clears it)");
    specie::walletd::request_node_io_shutdown();
    specie::walletd::clear_node_io_abort();
    Check(node_io_abort_requested(), "shutdown's raise is STICKY — a walletlock's clear does not undo it");
  }

  std::printf("\nconcurrent atomic_write\n");
  {
    namespace fs = std::filesystem;
    const fs::path d = fs::temp_directory_path() / ("specie-aw-" + std::to_string(::getpid()));
    fs::remove_all(d);
    fs::create_directories(d);
    const std::string p = (d / "shared.bin").string();
    const std::vector<uint8_t> A(4096, 0xAA), Bv(4096, 0xBB);
    std::atomic<int> errors{0};
    auto writer = [&](const std::vector<uint8_t>& v) {
      for (int i = 0; i < 200; ++i) {
        try {
          specie::wallet::atomic_write(p, v);
        } catch (...) {
          ++errors;
        }
      }
    };
    std::thread ta(writer, std::cref(A)), tb(writer, std::cref(Bv));
    ta.join();
    tb.join();
    std::vector<uint8_t> got;
    specie::wallet::read_file(p, got);
    Check(errors == 0, "400 concurrent writes, no write failed");
    Check(got == A || got == Bv, "the final file is one COMPLETE payload (never torn/empty)");
    Check(!fs::exists(p + ".tmp"), "no shared <path>.tmp exists (temps are per-writer)");
    fs::remove_all(d);
  }

  std::printf("\n%s: %d failure(s)\n", g_fail ? "FAILED" : "OK", g_fail);
  return g_fail ? 1 : 0;
}
