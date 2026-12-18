// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// prove_restart_real_fold_test: a real specie-proverd `-prove` node restarted past the AGG_LAG
// ramp resumes and keeps mining instead of deadlocking.
//
// Block-connect is the only event that drives the producer, so a restarted `-prove` miner would
// never start its producer thread and MineTo would wait forever on a cursor stuck at 0.
// KickProducerToTip bootstraps the producer from the durable aggregate coverage on restart. The
// test mines past the ramp, restarts on the same datadir, and mines one more block.
//
// Skips green without a daemon (set SPECIE_PROVERD; set SPECIE_FOLD_CACHE_DIR so the re-bake is a
// fast load-hit). Not in the default ctest lane because a real VK bake takes time.
#include <chainstate/chainparams.hpp>
#include <chainstate/wallet_abi.h>
#include <chainstate/pow.hpp>
#include <chainstate/block.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/fold/prover_client.hpp>
#include <node/node_context.hpp>
#include <node/node_fold_client.hpp>

#include <array>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <memory>

namespace sfs = std::filesystem;
using specie::tx::Word;

namespace {

int g_fail = 0;
void Check(bool c, const char* what) {
  std::printf("  [%s] %s\n", c ? "PASS" : "FAIL", what);
  std::fflush(stdout);
  if (!c)
    ++g_fail;
}

bool WireProve(specie::node::NodeContext& node, const Word& owner, uint32_t fri) {
  auto client = specie::consensus::fold::MakeProverDaemonClient(node.SigningNetworkId(), fri, node.RingDepth());
  if (!client || !client->ok())
    return false;
  node.SetOwnedAggregateVerifier(specie::consensus::fold::MakeVerifierClient(client));
  node.BuildProducerEnv();
  node.SetFoldClient(std::make_unique<specie::node::NodeFoldClient>(client));
  node.SetProve(true);
  node.SetAggproofEnforce(true);
  node.SetMiningOwner(owner);
  node.KickProducerToTip();
  return true;
}

}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  // The node ignores SIGPIPE at init; this test bypasses init, so a prover-socket EPIPE would kill it.
  std::signal(SIGPIPE, SIG_IGN);
  std::printf("prove_restart_real_fold: a -prove node restarted PAST the ramp resumes + mines (no deadlock)\n");

  constexpr uint32_t kFri = 0;  // Both daemon connections must match the pinned regtest key.
  std::array<uint8_t, 48> seed{};
  for (size_t i = 0; i < seed.size(); ++i)
    seed[i] = static_cast<uint8_t>(0x21 + i);
  Word owner{};
  Check(specie_sig_keygen(seed.data(), owner.data()) == 1, "keygen: an owner to mine to");

  const sfs::path dir = sfs::temp_directory_path() / "specie-prove-restart-real-fold";
  sfs::remove_all(dir);

  int h1 = 0;
  {
    auto node = specie::node::NodeContext::Create("regtest", dir);
    if (!node->Startup()) {
      std::printf("FAILED: phase-1 startup\n");
      return 1;
    }
    if (!WireProve(*node, owner, kFri)) {
      const char* req = std::getenv("SPECIE_REQUIRE_PROVERD");
      if (req && req[0] == '1') {
        std::printf("FAILED: SPECIE_REQUIRE_PROVERD=1 set, but no specie-proverd is reachable\n");
        return 1;
      }
      std::printf("SKIP: no specie-proverd reachable (set SPECIE_PROVERD=/path/to/specie-proverd and, to make "
                  "the restart bake a fast load-hit, SPECIE_FOLD_CACHE_DIR). This restart check needs a real "
                  "daemon.\n");
      return 77;
    }
    std::printf("  real specie-proverd up (fri=%u, ring_depth=%u)\n", kFri, node->RingDepth());
    Check(node->MineTo(static_cast<int>(specie::consensus::AGG_LAG) + 3), "phase-1: mine PAST the AGG_LAG ramp");
    node->WaitForProducerIdle();
    h1 = node->Height();
    Check(h1 >= static_cast<int>(specie::consensus::AGG_LAG) + 3, "phase-1: tip is past the ramp");
    std::printf("  phase-1 tip = %d (AGG_LAG = %d)\n", h1, static_cast<int>(specie::consensus::AGG_LAG));
  }

  auto node = specie::node::NodeContext::Create("regtest", dir);
  Check(node->Startup(), "restart: startup on the same datadir");
  Check(node->Height() == h1, "restart: reloaded the chain to the same tip (past the ramp)");
  if (!WireProve(*node, owner, kFri)) {
    std::printf("FAILED: daemon gone on restart\n");
    return 1;
  }

  Check(node->MineTo(h1 + 1), "restart PAST the ramp: mine one more block (producer bootstrapped, no deadlock)");
  Check(node->Height() == h1 + 1, "restart: advanced past the restart height");

  std::printf(g_fail ? "prove_restart_real_fold FAILED (%d)\n" : "prove_restart_real_fold OK\n", g_fail);
  return g_fail ? 1 : 0;
}
